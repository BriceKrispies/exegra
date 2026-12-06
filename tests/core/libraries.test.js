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
import { parseRecordedTrace } from '../../src/core/recorded-trace.js';
import { replayRecordedTrace } from '../../src/core/replay.js';
import { runCommand } from '../../cli/commands.js';
import { readLibraryFile } from '../../tools/workspace.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const REPO = path.resolve(HERE, '..', '..');
const FIXTURES = path.join(HERE, '..', 'fixtures', 'libraries');
const LIBRARIES = path.join(REPO, 'libraries');
const read = (/** @type {string} */ f) => fs.readFileSync(f, 'utf8');

/** A reader over the fixture libraries, shown as libraries/<id>/library.jsonc. @param {string} id */
const fixtureReader = (id) => {
  const file = path.join(FIXTURES, 'libraries', id, 'library.jsonc');
  return fs.existsSync(file) ? { file: `libraries/${id}/library.jsonc`, text: read(file) } : null;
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
  assert.ok(files.length >= 10);
  for (const f of files) {
    const code = f.replace(/\.jsonc$/, '').replace(/-id$/, '');
    const project = fixtureProject(path.join(dir, f));
    const codes = project.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
    assert.ok(codes.includes(code), `${f}: expected ${code}, got ${JSON.stringify(codes)}`);
  }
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

/** The traces each library's engine machines must replay, and the wrong variants each must be refuted by. */
const FIDELITY = {
  sqlite: { wrong: { 'sqlite-check-wrong-checkpoint-ignores-readers': ['sqlite-snapshot-checkpoint'] } },
  postgres: { wrong: { 'postgres-check-wrong-readers-jump-queue': ['postgres-ddl-gets-lock'] } },
};

// @evidence model-library-fidelity-replayed
test('every trace recorded on the real engines replays through the library and each wrong variant is refuted', () => {
  setLibraryReader(readLibraryFile);
  for (const [lib, { wrong }] of Object.entries(FIDELITY)) {
    const project = new Project({ name: lib, specText: read(path.join(LIBRARIES, lib, 'spec.jsonc')) });
    const model = /** @type {any} */ (project.model);
    const meta = JSON.parse(read(path.join(LIBRARIES, lib, 'fidelity', 'recorded.json')));
    const names = Object.keys(meta.traces);
    assert.ok(names.length >= 6, lib);
    /** @param {string} name */
    const rows = (name) => parseRecordedTrace(read(path.join(LIBRARIES, lib, 'fidelity', `${name}.jsonl`))).rows;
    for (const name of names) {
      const r = replayRecordedTrace(model, { behaviors: meta.traces[name].behaviors }, rows(name), { untimed: true });
      assert.equal(r.first, null, `${name}: ${JSON.stringify(r.first)}`);
    }
    for (const [variant, traces] of Object.entries(wrong)) {
      for (const name of traces) {
        const r = replayRecordedTrace(model, { behaviors: [variant] }, rows(name), { untimed: true });
        assert.ok(r.first, `${variant} should diverge on ${name}`);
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
    assert.ok(results.length >= 15, `${lib}: ${results.length} claims`);
    const notVerified = results.filter((c) => c.status !== 'verified').map((c) => `${c.claimId}: ${c.status} ${c.explanation}`);
    assert.deepEqual(notVerified, []);
    for (const c of results.filter((x) => x.method !== 'replays')) assert.ok((c.negatives ?? []).length >= 1 && c.negatives.every((/** @type {any} */ n) => n.violated), c.claimId);
  }
});
