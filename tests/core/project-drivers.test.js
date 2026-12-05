import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { fileSets, globRe, readConfig } from '../../src/project/config.js';
import { readManifest, writeManifest } from '../../src/project/manifest.js';
import { markerDrift, summarise } from '../../src/project/markers.js';

// The project drivers' plugin-neutral parts (docs/project-drivers.md) on tests/fixtures/ts-shop. The lifting runs are in
// tests/proofs/project-drivers.test.js.

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const SHOP = path.join(ROOT, 'tests', 'fixtures', 'ts-shop');
const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-project-'));

// @evidence project-drivers-generic
test('globs match posix paths relative to the root', () => {
  assert.ok(globRe('packages/*/src/**/*.ts').test('packages/core/src/a/b.ts'));
  assert.ok(globRe('packages/*/src/**/*.ts').test('packages/core/src/b.ts'));
  assert.ok(!globRe('packages/*/src/**/*.ts').test('packages/core/test/b.ts'));
  assert.ok(globRe('**/*.{ts,tsx}').test('x/y.tsx'));
  assert.ok(!globRe('*.ts').test('x/y.ts'));
});

// @evidence project-drivers-generic
test('the config gives the generated, hand and derived sets and each file area', () => {
  const cfg = readConfig(path.join(SHOP, 'exegra.project.json'));
  const sets = fileSets(cfg);
  assert.deepEqual(sets.generated, ['packages/cart/src/cart.ts', 'packages/cart/src/index.ts', 'packages/core/src/money.ts', 'packages/core/src/pricing.ts', 'packages/web/src/receipt.ts']);
  assert.deepEqual(sets.hand, ['packages/web/src/vendor/analytics.ts']);
  assert.equal(sets.area['packages/cart/src/cart.ts'], 'cart');
  assert.equal(cfg.differential[0].cwd, path.join(SHOP, 'packages', 'core'));
});

// @evidence project-drivers-generic
test('a config with an unknown key or a missing plugin is refused', () => {
  const d = tmp();
  fs.writeFileSync(path.join(d, 'p.json'), JSON.stringify({ exegraProject: '1.0.0', plugin: 'ts', areas: [], extra: 1 }));
  assert.throws(() => readConfig(path.join(d, 'p.json')), /unknown key extra/);
  fs.writeFileSync(path.join(d, 'p.json'), JSON.stringify({ exegraProject: '1.0.0', areas: [] }));
  assert.throws(() => readConfig(path.join(d, 'p.json')), /plugin/);
});

// @evidence project-drivers-generic
test('the manifest round-trips rows and the context', () => {
  const d = tmp();
  const rows = new Map([
    ['b.ts', { path: 'b.ts', producer: 'ts', source: 's1', spec: 'p1', markers: '1/30' }],
    ['a.ts', { path: 'a.ts', producer: 'hand', source: 's2', spec: '-', markers: '-' }],
  ]);
  writeManifest(d, 'ctx', rows);
  const back = readManifest(d);
  assert.equal(back.context, 'ctx');
  assert.deepEqual([...back.rows.keys()], ['a.ts', 'b.ts']);
  assert.deepEqual(back.rows.get('b.ts'), rows.get('b.ts'));
});

// @evidence project-drivers-generic
test('marker drift tells edited, moved, removed and added regions apart', () => {
  const m = (id, hash, bytes = 10) => ({ id, kind: 'gap', reason: 'r', ref: { path: 'f.ts', syntax: id, hash, bytes } });
  const d = markerDrift([m('a', 'h1'), m('b', 'h2'), m('c', 'h3'), m('d', 'h4')], [m('a', 'h1'), m('b', 'h9', 12), m('e', 'h3'), m('f', 'h5')]);
  assert.equal(d.unchanged, 1);
  assert.deepEqual(d.edited.map((x) => x.id), ['b']);
  assert.deepEqual(d.moved, [{ from: 'c', to: 'e' }]);
  assert.deepEqual(d.removed.map((x) => x.id), ['d']);
  assert.deepEqual(d.added.map((x) => x.id), ['f']);
  const s = summarise({ 'f.ts': [m('a', 'h1'), m('b', 'h2', 5)] }, () => 'core');
  assert.deepEqual(s.totals, { files: 1, markers: 2, bytes: 15, lines: 0 });
  assert.deepEqual(s.byArea, { core: { count: 2, bytes: 15 } });
});
