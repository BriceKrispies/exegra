// Model libraries (src/core/libraries.js, WG-6420, docs/model-libraries.md): a specification imports a library,
// whose entities join its model under the library's namespace, and the library's machines compose with the
// importer's in one engine input. Fixtures in tests/fixtures/libraries: the libraries under libraries/, the accepted
// importer accepted.jsonc and one refused importer per rule in refused/<code>.jsonc. The shipped libraries
// (libraries/sqlite, libraries/postgres) are checked through their check specifications, and their fidelity
// against the traces recorded on the real engines (libraries/<id>/fidelity) is replayed.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { setLibraryReader, analyzeImports, importedLibraries } from '../../src/core/libraries.js';
import { Project } from '../../src/core/project.js';
import { engineInput, runScenario } from '../../src/core/engine.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { parseRecordedTrace } from '../../src/core/recorded-trace.js';
import { replayRecordedTrace } from '../../src/core/replay.js';
import { runCommand } from '../../cli/commands.js';
import { readLibraryFile } from '../../tools/workspace.js';
import { isBuiltinType } from '../../src/core/builtin-types.js';
import { readinessGaps } from '../../src/core/readiness.js';
import { parse as parseJsonc } from 'jsonc-parser';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const REPO = path.resolve(HERE, '..', '..');
const FIXTURES = path.join(HERE, '..', 'fixtures', 'libraries');
const LIBRARIES = path.join(REPO, 'libraries');
const read = (/** @type {string} */ f) => fs.readFileSync(f, 'utf8');

/** A reader over the fixture libraries, shown as libraries/<id>/library.jsonc, with released.json when present. @param {string} id */
const fixtureReader = (id) => {
  const file = path.join(FIXTURES, 'libraries', id, 'library.jsonc');
  if (!fs.existsSync(file)) return null;
  const released = path.join(FIXTURES, 'libraries', id, 'released.json');
  return { file: `libraries/${id}/library.jsonc`, text: read(file), ...(fs.existsSync(released) ? { released: { file: `libraries/${id}/released.json`, text: read(released) } } : {}) };
};

/** The project of a fixture specification, with the fixture libraries. @param {string} file */
function fixtureProject(file) {
  setLibraryReader(fixtureReader);
  return new Project({ name: 'fixture', specText: read(file) });
}

// @evidence model-library-imports-compose
test('an imported library joins the model and its machine runs beside the machines of the importer in one engine input', () => {
  const project = fixtureProject(path.join(FIXTURES, 'accepted.jsonc'));
  const errors = project.diagnostics.filter((d) => d.severity === 'error');
  assert.deepEqual(errors, [], JSON.stringify(errors, null, 1));
  const model = /** @type {any} */ (project.model);
  // Located in their own file, under the library's namespace.
  const store = model.entities.get('counter__store');
  assert.equal(store.loc.file, 'libraries/counter/library.jsonc');
  assert.equal(model.entities.get('app-client').loc.file, undefined);
  // The importer's component "value" shares its name with the library machine's own variable "value", which the
  // library's expressions read: that is not a reference outside the library.
  assert.equal(model.entities.get('value').kind, 'component');
  assert.deepEqual(project.librarySummary.map((l) => [l.library, l.version]), [['counter', '1.2.0']]);
  // The element binding places the library's component under the importer's element.
  assert.equal(model.entities.get('counter__counter').data.parent, 'app-store');
  // The event binding: the library's machine consumes the importer's event; the library's own declaration is gone.
  assert.equal(model.entities.has('counter__increment'), false);
  assert.ok(store.data.transitions.every((/** @type {any} */ t) => t.on === 'app-bump'));
  // Composition is listing machines in one input.
  const input = engineInput(model, 'app-run');
  assert.deepEqual(input.behaviors.map((/** @type {any} */ b) => b.id), ['app-client', 'counter__store']);
  const trace = runScenario(model, 'app-run');
  assert.equal(trace.outcome, 'quiescent');
  assert.equal(trace.final.machines['app-client'].vars.seen, 2);
  assert.equal(trace.final.machines['counter__store'].vars.value, 2);
});

// @evidence model-library-imports-compose
test('a specification without imports is analysed exactly as before', () => {
  const text = read(path.join(REPO, 'tests', 'fixtures', 'race', 'spec.jsonc'));
  assert.deepEqual(importedLibraries(text), []);
  const a = analyzeImports(text);
  assert.equal(a.libraries, undefined);
});

// @evidence model-library-imports-validated
test('each refused import is refused with its own rule', () => {
  const dir = path.join(FIXTURES, 'refused');
  const files = fs.readdirSync(dir).filter((f) => f.endsWith('.jsonc'));
  assert.ok(files.length >= 15);
  for (const f of files) {
    const code = f.replace(/\.jsonc$/, '').replace(/~.*$/, '');
    const project = fixtureProject(path.join(dir, f));
    const codes = project.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
    assert.ok(codes.includes(code), `${f}: expected ${code}, got ${JSON.stringify(codes)}`);
  }
});

// @evidence model-library-instances
test('two aliased instances of one library hold their own namespaces and bindings and compose in one scenario', () => {
  const project = fixtureProject(path.join(FIXTURES, 'instances.jsonc'));
  const errors = project.diagnostics.filter((d) => d.severity === 'error');
  assert.deepEqual(errors, [], JSON.stringify(errors, null, 1));
  const model = /** @type {any} */ (project.model);
  assert.deepEqual(project.librarySummary.map((l) => [l.library, l.namespace, l.alias]), [['counter', 'primary', 'primary'], ['counter', 'replica', 'replica']]);
  assert.equal(model.entities.has('counter__store'), false);
  assert.equal(model.entities.get('primary__counter').data.parent, 'primary-store');
  assert.equal(model.entities.get('replica__counter').data.parent, 'replica-store');
  assert.ok(model.entities.get('primary__store').data.transitions.every((/** @type {any} */ t) => t.on === 'app-bump-primary'));
  assert.ok(model.entities.get('replica__store').data.transitions.every((/** @type {any} */ t) => t.on === 'app-bump-replica'));
  // The library's own claim is instanced too, reading its own instance.
  assert.equal(model.entities.get('replica__never-negative').data.evaluate.expr, 'replica__store.value >= 0');
  const trace = runScenario(model, 'app-run');
  assert.equal(trace.final.machines['primary__store'].vars.value, 2);
  assert.equal(trace.final.machines['replica__store'].vars.value, 1);
  // A claim over both instances, with a fault of one instance as its negative.
  assert.equal(evaluateClaim(model, 'app-primary-ahead').status, 'verified');
});

// @evidence model-library-imports-validated
test('an importer that declares fault models reports no fault model gap for the claims of an imported library but still for its own', () => {
  const text = read(path.join(FIXTURES, 'accepted.jsonc')).replace(/"claims": \[/, `"environments": [ { "id": "env", "name": "Cloud" } ],
  "failureModes": [ { "id": "fm-crash", "name": "Host crash", "kind": "crash", "target": "app", "scope": "host" } ],
  "faultModels": [ { "id": "fmod", "name": "Cloud faults", "environment": "env", "modes": ["fm-crash"], "bounds": [ { "scope": "host", "maxConcurrent": 1 } ] } ],
  "claims": [`);
  setLibraryReader(fixtureReader);
  const project = new Project({ name: 'fixture', specText: text });
  const model = /** @type {any} */ (project.model);
  assert.equal(model.entities.get('counter__never-negative').data.faultModel, undefined);
  const gaps = project.diagnostics.filter((d) => d.code === 'gap.no-fault-model').map((d) => d.entityId);
  assert.deepEqual(gaps, ['app-sees-two']);
});

// @evidence model-library-imports-validated
test('a transaction cannot edit an entity an imported library declares', () => {
  const project = fixtureProject(path.join(FIXTURES, 'accepted.jsonc'));
  const r = project.apply({ type: 'SetProperty', id: 'counter__store', property: 'name', value: 'Renamed' });
  assert.equal(r.ok, false);
  assert.equal(r.code, 'import.library-entity');
  // Editing the importer still works, and the result is analysed with the library.
  const ok = project.apply({ type: 'SetProperty', id: 'app-client', property: 'name', value: 'Client of the counter' });
  assert.equal(ok.ok, true, JSON.stringify(ok));
  assert.ok(project.model?.entities.has('counter__store'));
});

// @evidence model-library-imports-compose
test('the CLI resolves imports from the libraries directory of the repository', async () => {
  for (const lib of ['sqlite', 'postgres']) {
    assert.ok(readLibraryFile(lib), lib);
    const r = await runCommand('validate', ['--specs', LIBRARIES, '--project', lib]);
    assert.equal(r.ok, true, JSON.stringify(r.diagnostics ?? r.error));
    assert.deepEqual(/** @type {any} */ (r.result).libraries.map((/** @type {any} */ l) => [l.library, l.file]), [[lib, `libraries/${lib}/library.jsonc`]]);
  }
});

// @evidence model-library-versions
test('the shipped libraries record their released versions and the current version keeps what they declared', () => {
  for (const lib of ['sqlite', 'postgres']) {
    const f = /** @type {any} */ (readLibraryFile(lib));
    assert.ok(f.released, `${lib} has libraries/${lib}/released.json`);
    const version = JSON.parse(f.released.text).versions;
    assert.ok(Object.keys(version).length >= 1);
    setLibraryReader(readLibraryFile);
    const project = new Project({ name: lib, specText: read(path.join(LIBRARIES, lib, 'spec.jsonc')) });
    assert.deepEqual(project.diagnostics.filter((d) => d.code === 'library.breaking-change'), []);
  }
});

// @evidence model-library-versions
test('the shipped libraries type their event payloads with built-in types so an importer has no readiness gap', () => {
  for (const lib of ['sqlite', 'postgres']) {
    const text = /** @type {any} */ (readLibraryFile(lib)).text;
    const fields = (parseJsonc(text).events ?? []).flatMap((/** @type {any} */ e) => (e.payload ?? []).map((/** @type {any} */ f) => [e.id, f.name, f.type]));
    assert.ok(fields.length > 20, lib);
    assert.deepEqual(fields.filter(([, , type]) => !isBuiltinType(type)), [], lib);
    setLibraryReader(readLibraryFile);
    const project = new Project({ name: lib, specText: read(path.join(LIBRARIES, lib, 'spec.jsonc')) });
    const gaps = readinessGaps(/** @type {any} */ (project.model)).filter((g) => g.code === 'ready.event-payload-type-undeclared');
    assert.deepEqual(gaps, [], lib);
  }
});

// @evidence model-library-fidelity-replayed
test('every trace recorded on the real engines replays through the library and each wrong variant its claim names diverges', () => {
  setLibraryReader(readLibraryFile);
  for (const lib of ['sqlite', 'postgres']) {
    const project = new Project({ name: lib, specText: read(path.join(LIBRARIES, lib, 'spec.jsonc')) });
    const model = /** @type {any} */ (project.model);
    const meta = JSON.parse(read(path.join(LIBRARIES, lib, 'fidelity', 'recorded.json')));
    const claims = model.byKind.claim.filter((/** @type {any} */ c) => c.data.evaluate.method === 'replays');
    // Every recorded trace is the trace of a replays claim, and every such claim names a wrong variant.
    const named = claims.map((/** @type {any} */ c) => path.basename(c.data.evaluate.trace.file, '.jsonl'));
    assert.deepEqual([...named].sort(), Object.keys(meta.traces).sort(), lib);
    assert.ok(named.length >= 9, lib);
    for (const c of claims) {
      const ev = c.data.evaluate;
      const rows = parseRecordedTrace(read(path.join(LIBRARIES, lib, ev.trace.file))).rows;
      const r = replayRecordedTrace(model, { behaviors: ev.behaviors }, rows, { untimed: true });
      assert.equal(r.first, null, `${c.id}: ${JSON.stringify(r.first)}`);
      const variants = ev.negatives.filter((/** @type {any} */ n) => Array.isArray(n.faults));
      assert.ok(variants.length >= 1 && variants.length === ev.negatives.length, `${c.id}: every negative is a wrong variant`);
      for (const n of variants) {
        const w = replayRecordedTrace(model, { behaviors: ev.behaviors }, rows, { untimed: true, faults: n.faults });
        assert.ok(w.first, `${c.id}: ${n.faults.join(' + ')} should diverge`);
      }
    }
  }
});

// @evidence model-library-claims-verified model-library-fidelity-replayed
test('every claim of the shipped libraries and of their fidelity checks is verified', async () => {
  for (const lib of ['sqlite', 'postgres']) {
    const r = await runCommand('claims', ['--specs', LIBRARIES, '--project', lib]);
    assert.equal(r.ok, true, JSON.stringify(r.error));
    const results = /** @type {any[]} */ (r.result);
    assert.ok(results.length >= 25, `${lib}: ${results.length} claims`);
    const notVerified = results.filter((c) => c.status !== 'verified').map((c) => `${c.claimId}: ${c.status} ${c.explanation}`);
    assert.deepEqual(notVerified, []);
    for (const c of results.filter((x) => x.method !== 'replays')) assert.ok((c.negatives ?? []).length >= 1 && c.negatives.every((/** @type {any} */ n) => n.violated), c.claimId);
  }
});
