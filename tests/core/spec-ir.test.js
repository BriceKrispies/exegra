import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { validateModule, classifyDecl, census, standardRegistry } from '../../src/core/spec-ir.js';

// The Spec IR container (docs/spec-ir.md) on an invented shop module.

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', '..');

const registry = standardRegistry();
registry.set('lib.ts.pdf-render', { name: 'lib.ts.pdf-render', version: '2.0.0', cls: 'binding' });
registry.set('low.imp', { name: 'low.imp', version: '1.0.0', cls: 'low' });

const ORDER = { k: 'named', ref: 'u-00000000f001' };
const ref = (/** @type {string} */ u) => ({ ref: u });

/** A module with one declaration of each tier. */
function shop() {
  return {
    ir: '1.0.0', uid: 'u-000000000001', path: 'shop/orders',
    dialects: { core: '1.0.0', eff: '1.0.0', 'cap.persist.rel': '1.0.0', 'cap.time': '1.0.0', 'cap.fail': '1.0.0', 'cap.crypto': '1.0.0', 'struct.http': '1.0.0', 'lib.ts.pdf-render': '2.0.0' },
    imports: [],
    decls: [
      { kind: 'fn', uid: 'u-000000000010', params: [{ uid: 'u-000000000a10', ty: ORDER }], ret: { k: 'dec', scale: 2 }, row: { effects: [] },
        body: { params: [], body: [{ op: 'core.fold', args: [ref('u-000000000a10'), { lit: '0.00' }],
          regions: [{ params: [{ uid: 'u-000000000b10', ty: { k: 'dec', scale: 2 } }, { uid: 'u-000000000b11', ty: { k: 'var', name: 'line' } }],
            body: [{ op: 'core.add', args: [ref('u-000000000b10'), { op: 'core.get', args: [ref('u-000000000b11')], attrs: { field: 'u-00000000f002' } }] }] }] }] } },
      { kind: 'fn', uid: 'u-000000000011', params: [{ uid: 'u-000000000a11', ty: { k: 'uuid' } }], ret: { k: 'option', of: ORDER },
        row: { effects: ['cap.persist.rel', 'cap.time', 'cap.fail'] },
        body: { params: [], body: [{ op: 'cap.time.now' }, { op: 'cap.persist.rel.update', args: [ref('u-000000000a11')] }, { op: 'cap.fail.raise', args: [{ lit: 'not-found' }] }] } },
      { kind: 'fn', uid: 'u-000000000012', params: [{ uid: 'u-000000000a12', ty: { k: 'bytes' } }], ret: { k: 'str' }, row: { effects: [] },
        body: { params: [], body: [{ op: 'cap.crypto.hmac', args: [ref('u-000000000a12')] }] } },
      { kind: 'fn', uid: 'u-000000000013', params: [{ uid: 'u-000000000a13', ty: ORDER }], ret: { k: 'foreign', binding: 'pdf-render.Document' },
        row: { effects: ['lib.ts.pdf-render'] },
        body: { params: [], body: [{ op: 'lib.ts.pdf-render.new-document' }, { op: 'lib.ts.pdf-render.text', args: [ref('u-000000000a13')] }, { op: 'lib.ts.pdf-render.end' }, { op: 'core.concat', args: [ref('u-000000000a13'), { lit: '.pdf' }] }] } },
      { kind: 'fn', uid: 'u-000000000014', params: [], ret: { k: 'unit' }, row: { effects: ['cap.persist.rel'] },
        body: { params: [], body: [{ op: 'cap.persist.rel.raw', args: [{ lit: 'refresh materialized view order_stats' }] }] } },
      { kind: 'struct', uid: 'u-000000000015', dialect: 'struct.http', entity: 'route',
        body: [{ op: 'struct.http.route', attrs: { method: 'POST', path: '/orders/:id/ship', handler: 'u-000000000011' } }] },
      { kind: 'foreign', uid: 'u-000000000016', ty: { k: 'fn', params: [], ret: { k: 'dyn' }, row: { effects: [] } }, row: { effects: [] },
        contract: { examples: [] }, anchor: { path: 'src/client.ts', locator: '/statements/4', hash: 'sha256:00' }, because: 'meta-object-protocol' },
    ],
  };
}
const codes = (/** @type {any[]} */ f) => f.map((x) => x.code);

// @evidence spec-ir-container-shape
test('a well-formed module validates, and the example in docs/spec-ir.md validates too', () => {
  assert.deepEqual(validateModule(shop(), registry), []);
  const doc = fs.readFileSync(path.join(ROOT, 'docs', 'spec-ir.md'), 'utf8');
  const block = /### 3\.1[\s\S]*?```json\n([\s\S]*?)```/.exec(doc);
  assert.ok(block, 'section 3.1 has a json example');
  assert.deepEqual(validateModule(JSON.parse(block[1])), []);
});

// @evidence spec-ir-container-shape
test('malformed containers are refused with a precise code', () => {
  const m = shop();
  m.ir = '2.0.0';
  m.decls[1].uid = 'u-000000000010';
  /** @type {any} */ (m.decls[6]).because = 'too-hard';
  m.decls[0].body.body[0].args.push({ ref: 'order.lines' });
  m.dialects['cap.time'] = '1.4.0';
  const got = codes(validateModule(m, registry));
  for (const c of ['spec-ir.version', 'spec-ir.uid-duplicate', 'spec-ir.foreign', 'spec-ir.ref']) assert.ok(got.includes(c), `${c} in ${got}`);
  assert.equal(got.filter((c) => c === 'spec-ir.version').length, 2, 'the container and a dialect newer than the registry');
});

// @evidence spec-ir-store-rejects-low-ops
test('the store refuses a low op, an unregistered dialect and a dialect missing from the header', () => {
  const leaky = shop();
  leaky.decls[0].body.body.push({ op: 'low.imp.while', args: [ref('u-000000000a10')] });
  assert.deepEqual(codes(validateModule(leaky, registry)), ['spec-ir.low-op']);

  const nested = shop();
  nested.decls[0].body.body[0].regions[0].body.push(/** @type {any} */ ({ op: 'low.js.typeof' }));
  assert.deepEqual(codes(validateModule(nested, registry)), ['spec-ir.dialect-unknown'], 'low.js is not registered here');

  const header = shop();
  header.dialects['low.imp'] = '1.0.0';
  assert.deepEqual(codes(validateModule(header, registry)), ['spec-ir.low-op']);

  const undeclared = shop();
  delete (/** @type {any} */ (undeclared.dialects))['cap.time'];
  const got = codes(validateModule(undeclared, registry));
  assert.ok(got.length > 0 && got.every((c) => c === 'spec-ir.dialect-undeclared'), String(got));
});

// @evidence spec-ir-tiers-from-store
test('each declaration gets its tier from the stored IR alone', () => {
  const m = shop();
  const tiers = m.decls.map((d) => classifyDecl(d, registry));
  assert.deepEqual(tiers.map((t) => t.tier), ['neutral', 'neutral', 'neutral', 'library-bound', 'library-bound', 'neutral', 'foreign']);
  assert.deepEqual(tiers.map((t) => t.modelled), [true, true, false, false, false, true, false], 'crypto is assumed, so its user is neutral but not modelled');
  assert.equal(tiers[3].bindingDensity, 0.75, 'three of four ops call the binding: a thin wrapper');

  const backed = { kind: 'binding', uid: 'u-000000000020', pack: 'lib.ts.pdf-render', symbol: 'eq', ty: { k: 'bool' }, row: { effects: [] }, means: { op: 'cap.persist.rel.eq' } };
  assert.equal(classifyDecl(backed, registry).tier, 'neutral');
  assert.equal(classifyDecl({ ...backed, means: undefined }, registry).tier, 'library-bound');

  const lines = { 'u-000000000010': 14, 'u-000000000011': 22, 'u-000000000012': 9, 'u-000000000013': 31, 'u-000000000014': 6, 'u-000000000015': 12, 'u-000000000016': 18 };
  const c = census([m], registry, lines);
  assert.deepEqual(c.lines, { neutral: 57, 'library-bound': 37, foreign: 18 });
  assert.equal(c.modelled, 48);
  assert.equal(c.thinWrapper, 37, 'the pdf renderer and the raw-SQL function: opaque ops count like binding calls');
});
