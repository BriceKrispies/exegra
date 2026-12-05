import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { canonicalIrText, decodeIr, encodeIr, IR_COMPACT_FORMAT, irStats, isCompactIr, readStoredIr } from '../../src/core/ir-compact.js';
import { deriveOpUid, validateModule } from '../../src/core/spec-ir.js';
import { sha256Hex } from '../../src/core/sha256.js';

// The compact storage encoding (docs/ir-compact.md) on an invented shop module: a large inferred record type
// restated at every use site with fresh member uids, repeated call subtrees, and a deep method chain.

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const uid = (/** @type {string} */ birth) => `u-${sha256Hex(birth).slice(0, 12)}`;

/** The inferred type of a shop's order: many fields, some nested, every member uid born at its use site. */
function orderType(/** @type {string} */ site) {
  const field = (/** @type {string} */ name, /** @type {any} */ ty) => ({ uid: uid(`${site}/${name}`), ty });
  const line = { k: 'record', fields: ['sku', 'title', 'qty', 'price'].map((n, i) => field(`line.${n}`, { k: i === 2 ? 'num' : 'str' })) };
  return {
    k: 'record',
    fields: [
      field('id', { k: 'uuid' }),
      field('customer', { k: 'str' }),
      field('placed', { k: 'instant' }),
      field('status', { k: 'refine', of: { k: 'str' }, pred: { in: ['open', 'paid', 'shipped', 'cancelled'] } }),
      field('lines', { k: 'list', of: line }),
      field('notes', { k: 'option', of: { k: 'str' } }),
      ...Array.from({ length: 30 }, (_, i) => field(`extra${i}`, { k: 'fn', params: [{ k: 'dyn' }], ret: { k: 'dyn' }, row: { effects: [] } })),
    ],
  };
}

/** A shop module: `uses` functions taking an order, each with the same lookup subtree, and one long chain. */
function shopModule(uses = 40, chain = 30) {
  const decls = [{ kind: 'type', params: [], ty: { k: 'dyn' }, uid: uid('Order') }];
  for (let i = 0; i < uses; i++) {
    const p = uid(`f${i}/order`);
    const lookup = { op: 'core.get', args: [{ ref: uid('catalogue') }], attrs: { field: uid('catalogue.items') } };
    decls.push({
      kind: 'fn', uid: uid(`f${i}`), params: [{ uid: p, ty: orderType(`f${i}`) }], ret: { k: 'num' }, row: { effects: [] },
      body: { params: [], body: [
        { op: 'core.call', args: [lookup, { ref: p }], attrs: { fn: uid('price') }, uid: deriveOpUid(uid(`f${i}`), 'body/0') },
        { op: 'eff.return', args: [{ op: 'core.call', args: [lookup, { lit: i }], attrs: { fn: uid('total') } }] },
      ] },
    });
  }
  // A builder chain: each call's receiver is the previous call, so nesting grows with the chain.
  /** @type {any} */
  let recv = { ref: uid('app') };
  for (let i = 0; i < chain; i++) recv = { op: 'core.call', args: [recv, { lit: `/route${i}` }, { lit: { k: 'not-a-type', note: '^caret' } }], attrs: { fn: uid('get') } };
  decls.push({ kind: 'const', uid: uid('server'), ty: orderType('server'), value: recv });
  return { ir: '1.2.0', uid: uid('module:shop'), path: 'src/shop', dialects: {}, imports: [], decls };
}

test('decode inverts encode, and the encoded text is canonical', () => {
  const m = shopModule();
  const text = encodeIr(m);
  assert.deepEqual(decodeIr(text), JSON.parse(canonicalIrText(m)));
  assert.equal(canonicalIrText(decodeIr(text)), canonicalIrText(m));
  assert.equal(encodeIr(decodeIr(text)), text, 'encoding is a function of the module');
  assert.equal(encodeIr(JSON.parse(JSON.stringify(m), (k, v) => v)), text);
  const doc = JSON.parse(text);
  assert.equal(doc.format, IR_COMPACT_FORMAT);
  assert.ok(isCompactIr(doc) && !isCompactIr(m));
  assert.deepEqual(readStoredIr(text), readStoredIr(canonicalIrText(m)));
  assert.ok(text.endsWith('}\n') && !text.includes('\r') && !text.includes('  '), 'no pretty-printing');
});

test('a type is stored once as a shape; each use carries only its member uids', () => {
  const m = shopModule(40);
  const doc = JSON.parse(encodeIr(m));
  const shapes = Object.values(doc.types).map((t) => JSON.stringify(t));
  assert.equal(shapes.filter((s) => s.includes('"cancelled"')).length, 1, 'the status refinement is stored once');
  const order = Object.entries(doc.types).find(([, t]) => JSON.stringify(t).includes('"^"') && t.fields?.length === 36);
  assert.ok(order, 'the order type is one shape');
  const uses = JSON.stringify(doc.decls).split(`"^${order[0]}:`).length - 1 + JSON.stringify(doc.nodes).split(`"^${order[0]}:`).length - 1;
  assert.equal(uses, 41, 'every parameter and the const refer to it');
});

test('repeated subtrees are stored once', () => {
  const doc = JSON.parse(encodeIr(shopModule(40)));
  const lookups = Object.values(doc.nodes).filter((n) => n.op === 'core.get');
  assert.equal(lookups.length, 1);
});

test('size grows linearly with uses of a large type, and stays small against the canonical form', () => {
  const size = (/** @type {number} */ n) => irStats(shopModule(n, 0));
  const [a, b, c] = [size(20), size(40), size(80)];
  const step1 = b.compactBytes - a.compactBytes, step2 = c.compactBytes - b.compactBytes;
  assert.ok(Math.abs(step2 - 2 * step1) < step1 * 0.1, `per-use cost is constant (${step1} per 20, ${step2} per 40)`);
  assert.ok(c.compactBytes * 4 < c.minifiedBytes, `compact ${c.compactBytes} vs minified ${c.minifiedBytes}`);
  const deep = irStats(shopModule(1, 200));
  assert.ok(deep.canonicalBytes > 40 * deep.compactBytes, 'a deep chain costs indentation only in the canonical form');
});

test('a recorded op uid equal to its derived uid is dropped and derived again', () => {
  const m = shopModule(3);
  const text = encodeIr(m);
  assert.ok(text.includes('"uid":0'));
  assert.ok(!text.includes(m.decls[1].body.body[0].uid));
  assert.deepEqual(decodeIr(text).decls[1].body.body[0].uid, m.decls[1].body.body[0].uid);
  const moved = shopModule(3);
  moved.decls[1].body.body[0].uid = uid('moved');
  assert.ok(encodeIr(moved).includes(uid('moved').slice(2)), 'a uid that is not derivable is kept');
  const bad = shopModule(1);
  bad.decls[1].body.body[0].uid = 0;
  assert.throws(() => encodeIr(bad), /uid 0/);
});

test('strings that look like references survive', () => {
  const m = { ir: '1.2.0', uid: uid('m'), path: 'x', dialects: {}, imports: [], decls: [
    { kind: 'const', uid: uid('c'), ty: { k: 'str' }, value: { op: 'core.list', args: ['^', '^^', '^0123456789ab', '^abc:def', 'u-0123456789ab'].map((s) => ({ lit: s })) } },
    { kind: 'const', uid: uid('d'), ty: { k: 'record', fields: [{ uid: uid('d.f'), ty: { k: 'refine', of: { k: 'str' }, pred: { in: ['^', 'u-aaaaaaaaaaaa'] } } }] } },
  ] };
  assert.deepEqual(decodeIr(encodeIr(m)), JSON.parse(canonicalIrText(m)));
  assert.deepEqual(decodeIr(encodeIr({ a: [], b: { c: null, d: [1, true, 'x'] } })), { a: [], b: { c: null, d: [1, true, 'x'] } });
  assert.deepEqual(decodeIr(encodeIr({ a: undefined, b: [undefined] })), { b: [null] }, 'encoded as JSON would store it');
});

test('a one-statement edit changes a few lines of the stored form', () => {
  const m = shopModule(40);
  const before = encodeIr(m).split('\n');
  const edited = shopModule(40);
  edited.decls[20].body.body[1].args[0].args[1] = { lit: 'changed' };
  const after = encodeIr(edited).split('\n');
  const gone = before.filter((l) => !after.includes(l)).length;
  const added = after.filter((l) => !before.includes(l)).length;
  assert.ok(gone <= 2 && added <= 2, `${gone} lines removed, ${added} added`);
  assert.ok(before.length > 40, 'one declaration or table entry per line');
});

test('the encoded form of a valid module decodes to a valid module', () => {
  const m = shopModule(5);
  assert.deepEqual(validateModule(decodeIr(encodeIr(m))), validateModule(m));
});

test('malformed compact documents are refused', () => {
  const text = encodeIr(shopModule(2));
  assert.throws(() => decodeIr({ format: 'other' }), /not an/);
  const doc = JSON.parse(text);
  const key = Object.keys(doc.types)[0];
  delete doc.types[key];
  assert.throws(() => decodeIr(doc), /unknown/);
});

test('exegra ir encode, decode and stats', () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-ir-'));
  const spec = path.join(dir, 'spec', 'src');
  fs.mkdirSync(spec, { recursive: true });
  fs.writeFileSync(path.join(spec, 'shop.ts.ir.json'), canonicalIrText(shopModule(10)));
  fs.writeFileSync(path.join(spec, 'shop.ts'), 'export const a = 1;\n\nexport const b = 2;\n');
  const ir = (/** @type {string[]} */ ...args) => spawnSync(process.execPath, [path.join(ROOT, 'cli', 'exegra.js'), 'ir', ...args], { encoding: 'utf8' });
  const enc = ir('encode', path.join(dir, 'spec'), '--out', path.join(dir, 'compact'));
  assert.equal(enc.status, 0, enc.stdout + enc.stderr);
  const r = JSON.parse(enc.stdout);
  assert.ok(r.ok && r.modules === 1 && r.bytesAfter < r.bytesBefore);
  const compact = path.join(dir, 'compact', 'src', 'shop.ts.ir.json');
  assert.ok(isCompactIr(JSON.parse(fs.readFileSync(compact, 'utf8'))));
  const dec = ir('decode', compact);
  assert.equal(dec.stdout, canonicalIrText(shopModule(10)), 'decode of one file prints the canonical text');
  const stats = ir('stats', path.join(dir, 'compact'), '--root', path.join(dir, 'spec'));
  const s = JSON.parse(stats.stdout);
  assert.equal(stats.status, 0, stats.stdout);
  assert.equal(s.sourceLines, 2);
  assert.ok(s.compactBytes < s.canonicalBytes && s.compactBytesPerLine > 0);
  const tight = ir('stats', compact, '--max-ir-bytes', '10');
  assert.equal(tight.status, 1);
  assert.equal(JSON.parse(tight.stdout).oversized.length, 1);
  assert.equal(ir('encode', path.join(dir, 'spec')).status, 2, 'a directory needs --out');
});
