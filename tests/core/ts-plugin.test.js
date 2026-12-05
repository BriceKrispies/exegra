import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { validateProfile, validateModule, validateSpelling } from '../../src/core/spec-ir.js';
import { canonicalJson, codeLines, irSizeReport, liftFiles, lowerSpec, readStored, specModules } from '../../src/plugins/typescript/index.js';
import { decodeIr, isCompactIr } from '../../src/core/ir-compact.js';
import { HOST, PACKAGES, packOf } from '../../src/plugins/typescript/bindings.js';
import { readProfileDir } from '../../src/plugins/typescript/profile-dir.js';
import { mineFiles } from '../../src/plugins/typescript/mine-files.js';
import { outcomesOf } from '../../src/plugins/typescript/swap.js';

// The TypeScript plugin (docs/plugins/typescript.md) on an invented lending library: tests/fixtures/ts-library.

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const LIB = path.join(ROOT, 'tests', 'fixtures', 'ts-library');
const PROFILE = path.join(LIB, 'profile');
const FILES = fs.readFileSync(path.join(LIB, 'files.txt'), 'utf8').split(/\r?\n/).filter(Boolean);
const tmp = (name) => fs.mkdtempSync(path.join(os.tmpdir(), `exegra-ts-${name}-`));

/** Lift the sample into a fresh spec directory. */
function lift(opts = {}) {
  const out = tmp('spec');
  const r = liftFiles({ root: LIB, files: FILES, profileDir: PROFILE, out, ...opts });
  return { out, r };
}
const read = (dir, rel) => fs.readFileSync(path.join(dir, rel), 'utf8');
const opsOf = (m) => {
  const ops = new Set();
  const walk = (x) => {
    if (Array.isArray(x)) x.forEach(walk);
    else if (x && typeof x === 'object') { if (typeof x.op === 'string') ops.add(x.op); Object.values(x).forEach(walk); }
  };
  walk(m.decls);
  return ops;
};

const base = lift();
const stored = Object.fromEntries(FILES.map((f) => [f, readStored(read(base.out, `${f}.ir.json`))]));

// @evidence ts-plugin-round-trip
test('the sample project lifts and lowers back byte for byte from the IR and sidecars alone', () => {
  assert.deepEqual(specModules(base.out), [...FILES].sort());
  assert.deepEqual(base.r.files.filter((f) => !f.lossless), [], 'every module raises losslessly');
  const low = tmp('low');
  lowerSpec({ spec: base.out, profileDir: PROFILE, out: low });
  for (const f of FILES) assert.equal(read(low, f), read(LIB, f), `${f} round-trips`);
});

// @evidence ts-plugin-round-trip
test('the sample covers the constructs the plugin raises', () => {
  const all = new Set(Object.values(stored).flatMap((m) => [...opsOf(m)]));
  for (const op of ['struct.class.class', 'struct.class.ctor', 'struct.class.method', 'cap.obj.new', 'cap.obj.super', 'cap.stream.generate', 'cap.stream.yield',
    'struct.ui.component', 'struct.ui.state', 'struct.ui.effect', 'struct.ui.memo', 'struct.ui.each', 'struct.ui.class', 'cap.http.client.fetch', 'cap.url.parse',
    'cap.time.after', 'cap.time.to-epoch-ms', 'lib.ts.mini-sql.select-where', 'lib.ts.mini-sql.eq']) assert.ok(all.has(op), `${op} is lifted somewhere`);
  assert.ok(opsOf(stored['src/model.ts']).has('gap.unraised'), 'unraised source is a gap op, kept as text');
});

// @evidence ts-plugin-round-trip
test('every lifted module validates against the catalogue and the packs of its run', () => {
  for (const f of base.r.files) {
    assert.equal(stored[f.file].ir, '1.2.0');
    assert.equal(f.findings, 0, `${f.file} validates`);
    assert.equal(f.strictFindings, 0, `${f.file} validates against 1.2 as published`);
  }
  // modules that use no generated library entry validate against the standard registry alone
  assert.deepEqual(validateModule(stored['src/model.ts']), []);
});

// @evidence ts-plugin-round-trip
test('the census counts every code line of every file once, per tier', () => {
  const census = base.r.census;
  let total = 0;
  for (const f of FILES) {
    const c = census.files[f];
    const lines = codeLines(f, read(LIB, f));
    assert.equal(c.total + c.imports.neutral + c.imports['library-bound'], lines, `${f}: units and imports cover its code lines`);
    assert.equal(Object.values(c.lines).reduce((a, b) => a + b, 0), c.total);
    total += lines;
  }
  assert.equal(census.totals.withImports, total);
  assert.equal(census.totals.files, FILES.length);
  assert.equal(census.census, 'exegra-spec-ir');
  assert.equal(census.ir, '1.2.0');
  assert.ok(census.totals.lines['library-bound'] > 0 && census.totals.lines.neutral > census.totals.lines['library-bound']);
  assert.equal(census.files['src/store.ts'].lines.neutral < census.files['src/store.ts'].total, true, 'unbacked query-builder calls are library-bound');
});

test('output is canonical JSON: sorted keys, two-space indent, LF and a trailing newline', () => {
  const text = read(base.out, 'src/model.ts.spelling.json');
  assert.equal(text, canonicalJson(JSON.parse(text)));
  assert.ok(text.endsWith('}\n') && !text.includes('\r'));
  assert.equal(canonicalJson({ b: 1, a: { d: [{ z: 1, y: 2 }], c: null } }), '{\n  "a": {\n    "c": null,\n    "d": [\n      {\n        "y": 2,\n        "z": 1\n      }\n    ]\n  },\n  "b": 1\n}\n');
});

// @evidence ts-plugin-round-trip
test('modules are stored compact by default, canonical on request, and lower the same either way', () => {
  for (const f of FILES) {
    const text = read(base.out, `${f}.ir.json`);
    assert.ok(isCompactIr(JSON.parse(text)), `${f} is stored compact`);
    assert.deepEqual(decodeIr(text), stored[f]);
  }
  const out = tmp('canonical');
  const r = liftFiles({ root: LIB, files: FILES, profileDir: PROFILE, out, encoding: 'canonical' });
  for (const f of FILES) assert.equal(read(out, `${f}.ir.json`), canonicalJson(stored[f]), `${f} canonical text`);
  const low = tmp('low-canonical');
  lowerSpec({ spec: out, profileDir: PROFILE, out: low });
  for (const f of FILES) assert.equal(read(low, f), read(LIB, f), `${f} round-trips from canonical storage`);
  assert.ok(r.files.every((x) => x.irBytes > 0 && x.lines > 0));
  assert.throws(() => liftFiles({ root: LIB, files: FILES, out, encoding: 'zip' }), /--encoding/);
});

test('the size guard reports bytes per line and flags modules above the threshold', () => {
  const rows = base.r.files;
  const report = irSizeReport(rows);
  assert.equal(report.bytes, rows.reduce((n, r) => n + r.irBytes, 0));
  assert.ok(report.bytesPerLine > 0 && report.oversized.length === 0);
  const tight = irSizeReport(rows, report.worst.bytes - 1);
  assert.deepEqual(tight.oversized.map((o) => o.file), [report.worst.file]);
  assert.deepEqual(irSizeReport(rows, 0).oversized, [], '0 turns the guard off');
});

// @evidence ts-plugin-inputs-not-baked
test('default packs are generic data; a project pack adds and replaces entries', () => {
  liftFiles({ root: LIB, files: ['src/clock.ts'], profileDir: PROFILE, out: tmp('p0') });
  assert.equal(HOST['Math.floor'].means, 'core.f64-floor');
  assert.equal(packOf('@opentelemetry/api'), 'lib.ts.otel');
  assert.equal(packOf('some-lib'), 'lib.ts.some-lib');
  assert.equal(PACKAGES['mini-sql|eq'], undefined, 'no default pack knows the sample library');

  const packs = tmp('packs');
  fs.writeFileSync(path.join(packs, 'project.json'), JSON.stringify({
    pack: 'lib.ts.es', host: true, origins: [], entries: { 'Math.floor': { op: 'math-floor' } },
  }));
  fs.writeFileSync(path.join(packs, 'sql.json'), JSON.stringify({ pack: 'lib.ts.sql', origins: ['mini-sql'], entries: { 'mini-sql|eq': { op: 'equals' } } }));
  const out = tmp('p1');
  liftFiles({ root: LIB, files: ['src/clock.ts', 'src/store.ts'], profileDir: PROFILE, packsDir: packs, out });
  const clock = opsOf(readStored(read(out, 'src/clock.ts.ir.json')));
  assert.ok(clock.has('lib.ts.es.math-floor') && !clock.has('core.f64-floor'), 'the project pack replaced the entry and dropped its means');
  const store = opsOf(readStored(read(out, 'src/store.ts.ir.json')));
  assert.ok(store.has('lib.ts.sql.equals') && store.has('lib.ts.sql.select-where'), 'the project pack names the library\'s pack and its entries');
  const low = tmp('p1low');
  lowerSpec({ spec: out, profileDir: PROFILE, packsDir: packs, out: low });
  assert.equal(read(low, 'src/clock.ts'), read(LIB, 'src/clock.ts'));
  assert.equal(read(low, 'src/store.ts'), read(LIB, 'src/store.ts'));
});

// @evidence ts-plugin-inputs-not-baked
test('a complete pack set as Exegra pack documents replaces the defaults and preloads generated names', () => {
  const packs = tmp('docs');
  fs.writeFileSync(path.join(packs, 'z-plugin.json'), JSON.stringify({ plugin: 'ts', aliases: {}, opaque: [] }));
  fs.writeFileSync(path.join(packs, 'lib.ts.sql.json'), JSON.stringify({
    pack: 'lib.ts.sql', version: '1.1.0', plugin: 'ts', package: { name: 'mini-sql', range: '*' }, entries: [],
    ext: { 'ts:bindings': [{ symbol: 'mini-sql|eq', op: 'equals' }], 'ts:generated': [{ symbol: 'mini-sql|Select.where', op: 'filter-rows' }] },
  }));
  const out = tmp('docs-out');
  liftFiles({ root: LIB, files: ['src/clock.ts', 'src/store.ts'], profileDir: PROFILE, packsDir: packs, out });
  const store = opsOf(readStored(read(out, 'src/store.ts.ir.json')));
  assert.ok(store.has('lib.ts.sql.equals') && store.has('lib.ts.sql.filter-rows'), 'hand and preloaded entries name the ops');
  assert.ok(!opsOf(readStored(read(out, 'src/clock.ts.ir.json'))).has('core.f64-floor'), 'the default entries are not loaded');
  assert.equal(HOST['Math.floor'], undefined);
  const low = tmp('docs-low');
  lowerSpec({ spec: out, profileDir: PROFILE, packsDir: packs, out: low });
  for (const f of ['src/clock.ts', 'src/store.ts']) assert.equal(read(low, f), read(LIB, f));
});

// @evidence ts-plugin-inputs-not-baked
test('a machine-local settings file adds program roots, the formatter directory and lib naming', () => {
  const dir = tmp('settings');
  const settings = path.join(dir, 'settings.json');
  fs.writeFileSync(path.join(dir, 'roots.txt'), '# every source\nsrc/model.ts\nsrc/clock.ts\n');
  fs.writeFileSync(settings, JSON.stringify({ programRoots: 'roots.txt', typescriptLib: 'vendor/ts-lib', formatters: [{ version: '2', cwd: LIB }], sheets: [] }));
  fs.writeFileSync(path.join(LIB, 'biome.json'), fs.readFileSync(path.join(ROOT, 'src', 'plugins', 'typescript', 'biome.default.json')));
  try {
    const p = readProfileDir(PROFILE, settings);
    assert.deepEqual(p.project.programRoots, ['src/model.ts', 'src/clock.ts']);
    assert.deepEqual(p.project.sheets, [], 'the settings file replaces the profile\'s list');
    assert.equal(p.formatters[0].cwd, path.resolve(LIB));
    const prev = process.env.EXEGRA_TS_PROJECT;
    process.env.EXEGRA_TS_PROJECT = settings;
    try {
      const out = tmp('settings-out');
      liftFiles({ root: LIB, files: ['src/shelf.ts'], profileDir: PROFILE, out });
      const low = tmp('settings-low');
      lowerSpec({ spec: out, profileDir: PROFILE, out: low });
      assert.equal(read(low, 'src/shelf.ts'), read(LIB, 'src/shelf.ts'), 'formats in the project directory');
    } finally {
      if (prev === undefined) delete process.env.EXEGRA_TS_PROJECT;
      else process.env.EXEGRA_TS_PROJECT = prev;
    }
  } finally {
    fs.rmSync(path.join(LIB, 'biome.json'));
  }
});

test('sidecars are spelling schema 1.1 documents with the plugin sidecar under ext', () => {
  const doc = readProfileDir(PROFILE).documents[0];
  const sc = JSON.parse(read(base.out, 'src/model.ts.spelling.json'));
  assert.equal(sc.profile, `${doc.id}@${doc.version}`);
  assert.ok(sc.ext['ts:sidecar'].header);
  assert.deepEqual(validateSpelling(sc, { module: stored['src/model.ts'], profile: doc }), []);
});

// @evidence ts-plugin-inputs-not-baked
test('project settings come from the profile directory', () => {
  const profile = readProfileDir(PROFILE);
  assert.deepEqual(validateProfile(profile.documents[0]), [], 'the sample profile is a valid schema 1.1 profile');
  assert.deepEqual(profile.project.sheets, [{ files: '^src/ui/', sheet: 'src/ui/styles.css' }]);
  assert.ok(opsOf(stored['src/ui/LoanList.tsx']).has('struct.ui.class'), 'class names resolve against the configured sheet');
  const out = tmp('nosheet');
  liftFiles({ root: LIB, files: ['src/ui/Counter.tsx'], out });
  assert.ok(!opsOf(readStored(read(out, 'src/ui/Counter.tsx.ir.json'))).has('struct.ui.class'), 'without the profile no sheet is known');
  const low = tmp('nosheetlow');
  lowerSpec({ spec: out, out: low });
  assert.equal(read(low, 'src/ui/Counter.tsx'), read(LIB, 'src/ui/Counter.tsx'));
});

// @evidence ts-plugin-inputs-not-baked
test('a mined profile compresses sidecars to deviations and still round-trips', () => {
  const doc = mineFiles({ root: LIB, files: FILES, id: 'lending-library', project: { sheets: [{ files: '^src/ui/', sheet: 'src/ui/styles.css' }] } });
  assert.deepEqual(validateProfile(doc), []);
  assert.ok(doc.ext['ts:compressor'].rules.length > 0);
  const dir = tmp('mined');
  fs.writeFileSync(path.join(dir, 'profile.json'), JSON.stringify({ ...doc, ext: { ...doc.ext, 'ts:project': { ...doc.ext['ts:project'], sidecar: 'sparse' } } }));
  const files = ['src/model.ts', 'src/shelf.ts'];
  const out = tmp('sparse');
  liftFiles({ root: LIB, files, profileDir: dir, out });
  for (const f of files) {
    const sc = JSON.parse(read(out, `${f}.spelling.json`)).ext['ts:sidecar'];
    assert.ok(sc.module && !sc.entrySpelling, `${f} has a sparse sidecar`);
    assert.ok(read(out, `${f}.spelling.json`).length < read(base.out, `${f}.spelling.json`).length);
  }
  const low = tmp('sparselow');
  lowerSpec({ spec: out, profileDir: dir, out: low });
  for (const f of files) assert.equal(read(low, f), read(LIB, f), `${f} round-trips from its sparse sidecar`);
});

test('the test-swap hook reads per-test outcomes from bun and TAP output', () => {
  assert.deepEqual(outcomesOf('(pass) a > b [1.00ms]\n(fail) c\n'), ['fail c', 'pass a > b']);
  assert.deepEqual(outcomesOf('ok 1 - first\nnot ok 2 - second\nok 3 - third # SKIP\n'), ['fail second', 'pass first', 'skip third']);
});

test('a lift does not depend on the working directory; typeRootsFrom picks where default type roots are found', () => {
  const proj = tmp('typeroots');
  const put = (rel, text) => { fs.mkdirSync(path.dirname(path.join(proj, rel)), { recursive: true }); fs.writeFileSync(path.join(proj, rel), text); };
  put('tsconfig.json', JSON.stringify({ compilerOptions: { strict: true, target: 'ESNext', module: 'ESNext', moduleResolution: 'bundler', skipLibCheck: true }, include: ['src'] }));
  put('node_modules/@types/ledger/package.json', JSON.stringify({ name: '@types/ledger', types: 'index.d.ts' }));
  put('node_modules/@types/ledger/index.d.ts', 'declare interface Ledger {\n  total: number;\n  add(n: number): void;\n}\n');
  put('src/book.ts', 'export function credit(ledger: Ledger, n: number): number {\n  ledger.add(n);\n  return ledger.total;\n}\n');
  put('files.txt', 'src/book.ts\n');
  // the working directory is read once per process, so each lift is its own process
  const liftFrom = (cwd, settings) => {
    const out = tmp('typeroots-out');
    const env = { ...process.env };
    delete env.EXEGRA_TS_PROJECT;
    if (settings) {
      env.EXEGRA_TS_PROJECT = path.join(tmp('typeroots-settings'), 'settings.json');
      fs.writeFileSync(env.EXEGRA_TS_PROJECT, JSON.stringify(settings));
    }
    const r = spawnSync(process.execPath, [path.join(ROOT, 'cli', 'exegra.js'), 'ts', 'lift', '--root', proj, '--files', path.join(proj, 'files.txt'), '--out', out, '--encoding', 'canonical'], { cwd, env, encoding: 'utf8' });
    assert.equal(r.status, 0, r.stderr);
    return read(out, 'src/book.ts.ir.json');
  };
  const inside = liftFrom(proj);
  assert.match(inside, /ledger-add/, 'the global type from @types/ledger is known');
  assert.equal(liftFrom(os.tmpdir()), inside, 'the same module from any working directory');
  assert.notEqual(liftFrom(os.tmpdir(), { typeRootsFrom: tmp('elsewhere') }), inside, 'type roots found from another directory miss @types/ledger');
});

test('a comment before an own-line template argument, and an async generator parameter default, lower back byte for byte', () => {
  const shop = path.join(ROOT, 'tests', 'fixtures', 'ts-shop');
  const files = ['src/db/paging.ts'];
  const out = tmp('paging');
  const r = liftFiles({ root: shop, files, profileDir: path.join(shop, 'profile'), out });
  assert.deepEqual(r.failed, []);
  const low = tmp('paginglow');
  lowerSpec({ spec: out, profileDir: path.join(shop, 'profile'), out: low });
  assert.equal(read(low, files[0]), read(shop, files[0]));
});
