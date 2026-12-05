import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

// `exegra regen` and `exegra conform` (docs/project-drivers.md) on a copy of tests/fixtures/ts-shop: three packages, a
// hand-written foreign file and a test suite. Every lift runs in its own process, so these run with the proofs.

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const SHOP = path.join(ROOT, 'tests', 'fixtures', 'ts-shop');

function copy() {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-shop-'));
  fs.cpSync(SHOP, dir, { recursive: true });
  return dir;
}
// the differential run starts node --test itself; it must not report to this test runner
const { NODE_TEST_CONTEXT, ...env } = process.env;
function exegra(dir, ...args) {
  const r = spawnSync(process.execPath, ['--stack-size=4000', path.join(ROOT, 'cli', 'exegra.js'), ...args, '--project', path.join(dir, 'exegra.project.json')], { encoding: 'utf8', env });
  const line = r.stdout.trim().split('\n').at(-1);
  return { status: r.status, out: JSON.parse(line), err: r.stderr };
}
const edit = (dir, rel, from, to) => {
  const p = path.join(dir, rel);
  const text = fs.readFileSync(p, 'utf8');
  assert.ok(text.includes(from), `${rel} holds ${from}`);
  fs.writeFileSync(p, text.replace(from, to));
};
const read = (dir, rel) => fs.readFileSync(path.join(dir, rel), 'utf8');

const dir = copy();
const first = exegra(dir, 'regen');

// @evidence project-drivers-generic
test('a first regen lifts every generated file and holds the foreign file by hash', () => {
  assert.equal(first.status, 0, first.err);
  assert.equal(first.out.lifted, 5);
  assert.deepEqual(first.out.hand.map((h) => h.file), ['packages/web/src/vendor/analytics.ts']);
  const manifest = read(dir, 'spec/manifest.tsv');
  assert.match(manifest, /packages\/web\/src\/vendor\/analytics\.ts\thand\t[0-9a-f]{32}\t-/);
  assert.ok(!fs.existsSync(path.join(dir, 'spec', 'packages/web/src/vendor/analytics.ts.ir.json')), 'a foreign file is never lifted');
  assert.match(read(dir, 'spec/packages/core/src/money.ts.ir.json'), /exegra-ir-compact\/1/, 'stored modules are compact by default');
  const again = exegra(dir, 'regen');
  assert.equal(again.out.lifted + again.out.lowered, 0, 'nothing changed, nothing is redone');
  assert.equal(again.out.unchanged, 5);
});

// @evidence project-drivers-generic
test('conform passes round trip, spec, validation, census, unlifted and the differential tests', () => {
  const report = path.join(dir, 'conform.json');
  const r = exegra(dir, 'conform', '--report', report);
  assert.equal(r.status, 0, JSON.stringify(r.out) + r.err);
  const full = JSON.parse(fs.readFileSync(report, 'utf8'));
  assert.deepEqual(Object.keys(full.checks), ['roundtrip', 'spec', 'validate', 'census', 'unlifted', 'differential']);
  assert.equal(full.checks.roundtrip.pass.length, 5);
  assert.equal(full.checks.census.totals.files, 5);
  assert.equal(full.checks.unlifted.totals.markers, 1, 'the rest destructuring is the one unlifted region');
  assert.deepEqual(Object.keys(full.checks.unlifted.markers), ['packages/core/src/pricing.ts']);
  assert.equal(full.checks.differential.runs[0].compared, 6);
  assert.deepEqual(full.checks.differential.runs[0].changed, []);
});

// @evidence project-drivers-generic
test('a hand edit to a generated file is taken back into the spec; its importers are lifted again, the rest are not', () => {
  edit(dir, 'packages/core/src/pricing.ts', 'const [first, ...rest] = tags;', 'const [first, ...rest] = tags.filter(Boolean);');
  const plan = exegra(dir, 'regen', '--check');
  assert.equal(plan.status, 1, 'check mode exits 1 when something would change');
  const r = exegra(dir, 'regen');
  assert.equal(r.status, 0, r.err);
  assert.deepEqual(r.out.specChanged, ['packages/core/src/pricing.ts']);
  assert.deepEqual(r.out.files.lifted.sort(), ['packages/cart/src/cart.ts (imports a changed file)', 'packages/cart/src/index.ts (imports a changed file)', 'packages/core/src/pricing.ts (source edited)', 'packages/web/src/receipt.ts (imports a changed file)']);
  assert.equal(r.out.unchanged, 1, 'money.ts imports nothing that changed');
  const drift = r.out.drift.find((d) => d.file === 'packages/core/src/pricing.ts');
  assert.ok(drift && drift.growth > 0, 'the unlifted region grew and is reported');
  assert.equal(exegra(dir, 'conform', '--checks', 'roundtrip,spec').status, 0);
});

// @evidence project-drivers-generic
test('a spec edit is lowered to source; an edit on both sides is a conflict', () => {
  edit(dir, 'spec/packages/core/src/money.ts.ir.json', '"EUR"', '"USD"');
  edit(dir, 'spec/packages/core/src/money.ts.ir.json', '"EUR"', '"USD"');
  const r = exegra(dir, 'regen');
  assert.equal(r.status, 0, r.err);
  assert.deepEqual(r.out.files.lowered, ['packages/core/src/money.ts (spec edited)']);
  assert.deepEqual(r.out.canonicalised, []);
  assert.match(read(dir, 'packages/core/src/money.ts'), /export const CURRENCY = "USD";/);
  edit(dir, 'spec/packages/core/src/money.ts.ir.json', '"USD"', '"GBP"');
  edit(dir, 'packages/core/src/money.ts', 'Amounts are', 'All amounts are');
  const c = exegra(dir, 'regen');
  assert.equal(c.status, 1);
  assert.deepEqual(c.out.conflicts, [{ file: 'packages/core/src/money.ts', why: 'source and spec both changed' }]);
});

// @evidence project-drivers-generic
test('a checkout holding only the spec gets its sources back byte for byte', () => {
  const d = copy();
  assert.equal(exegra(d, 'regen').status, 0);
  const before = read(d, 'packages/cart/src/cart.ts');
  fs.rmSync(path.join(d, 'packages', 'cart', 'src'), { recursive: true });
  const r = exegra(d, 'regen');
  assert.equal(r.status, 0, r.err);
  assert.deepEqual(r.out.files.lowered, ['packages/cart/src/cart.ts (source missing)', 'packages/cart/src/index.ts (source missing)']);
  assert.equal(read(d, 'packages/cart/src/cart.ts'), before);
  const hand = path.join(d, 'packages/web/src/vendor/analytics.ts');
  fs.appendFileSync(hand, '// edited\n');
  const h = exegra(d, 'regen');
  assert.deepEqual(h.out.hand, [{ file: 'packages/web/src/vendor/analytics.ts', producer: 'hand', change: 'drift' }]);
});
