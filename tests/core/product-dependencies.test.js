// Dependencies between products (src/core/layers.js, cli/admit-product.js): product.dependsOn, a reference into another
// product allowed only through a declared dependency, products as entities that integrity rules range over, and
// the install, upgrade and removal refusals of admission.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { analyzeLayers } from '../../src/core/layers.js';
import { admitProduct, admitProductRemoval } from '../../cli/admit.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const PLATFORM_FILE = path.join(HERE, '..', 'fixtures', 'layers', 'platform.jsonc');
const PLATFORM = fs.readFileSync(PLATFORM_FILE, 'utf8');

/**
 * A product file over the mini platform.
 * @param {string} id @param {{version?: string, dependsOn?: any[], fields?: any[], records?: any[]}} [o]
 */
function product(id, o = {}) {
  const ns = id.replace(/-/g, '_') + '__';
  const header = { id, name: id, ...(o.version ? { version: o.version } : {}), ...(o.dependsOn ? { dependsOn: o.dependsOn } : {}), imports: { spec: '../platform.jsonc', entities: ['product-module', 'tenant-id'] } };
  const records = o.records ?? [{ id: `${ns}item`, name: 'Item', owner: 'product-module', key: ['tenant', 'slug'], fields: o.fields ?? [{ name: 'tenant', type: 'tenant-id' }, { name: 'slug', type: 'string' }], retention: 'Until the tenant deletes it.' }];
  return { file: `${id}.jsonc`, text: JSON.stringify({ product: header, records }, null, 2), platform: { declared: '../platform.jsonc', matches: true, expected: '../platform.jsonc' } };
}

/** A product whose record refers to the catalog's item. @param {any[]} [dependsOn] */
const orders = (dependsOn) => product('orders', {
  version: '1.0.0',
  ...(dependsOn ? { dependsOn } : {}),
  records: [{ id: 'orders__order', name: 'Order', owner: 'product-module', key: ['tenant', 'id'], fields: [{ name: 'tenant', type: 'tenant-id' }, { name: 'id', type: 'string' }, { name: 'item', type: 'string', refersTo: 'catalog__item' }], retention: 'Until the tenant deletes it.' }],
});
const catalog = (version = '1.0.0', fields = undefined) => product('catalog', { version, ...(fields ? { fields } : {}) });
const codes = (/** @type {any[]} */ ds) => ds.filter((d) => d.severity === 'error').map((d) => d.code).sort();

// A reference into another product is refused without a dependency and accepted through one whose range holds the installed version.
// @evidence product-dependencies-checked
test('a cross-product reference is accepted only through a declared dependency', () => {
  assert.deepEqual(codes(analyzeLayers(PLATFORM, [catalog(), orders()]).diagnostics), ['layer.cross-product-reference']);
  const a = analyzeLayers(PLATFORM, [catalog(), orders([{ product: 'catalog', versions: { min: '1.0.0', below: '2.0.0' } }])]);
  assert.deepEqual(codes(a.diagnostics), []);
  assert.deepEqual(a.layers.map((l) => l.dependsOn ?? null), [null, [{ product: 'catalog', versions: { min: '1.0.0', below: '2.0.0' } }]]);
});

// A dependency on a product that is absent, at a version outside its range, or that closes a cycle is refused, naming the cycle.
// @evidence product-dependencies-checked
test('absent and incompatible and cyclic dependencies are refused', () => {
  assert.deepEqual(codes(analyzeLayers(PLATFORM, [orders([{ product: 'catalog' }])]).diagnostics), ['layer.dependency-absent', 'layer.reference-unknown']);
  const old = analyzeLayers(PLATFORM, [catalog('2.1.0'), orders([{ product: 'catalog', versions: { min: '1.0.0', below: '2.0.0' } }])]);
  assert.deepEqual(codes(old.diagnostics), ['layer.dependency-incompatible']);
  assert.match(old.diagnostics.find((d) => d.code === 'layer.dependency-incompatible')?.message ?? '', /1\.0\.0 up to, not including, 2\.0\.0, but catalog\.jsonc is version 2\.1\.0/);
  const a = product('alpha', { dependsOn: [{ product: 'beta' }] });
  const b = product('beta', { dependsOn: [{ product: 'gamma' }] });
  const c = product('gamma', { dependsOn: [{ product: 'alpha' }] });
  const cyc = analyzeLayers(PLATFORM, [a, b, c]).diagnostics.filter((d) => d.code === 'layer.dependency-cycle');
  assert.equal(cyc.length, 1);
  assert.match(cyc[0].message, /alpha -> beta -> gamma -> alpha/);
  assert.deepEqual(codes(analyzeLayers(PLATFORM, [product('alpha', { dependsOn: [{ product: 'alpha' }] })]).diagnostics), ['layer.dependency-cycle']);
  for (const bad of [[{ product: 'catalog', versions: { min: '2.0.0', below: '1.0.0' } }], [{ product: 'catalog', versions: '1.0.0' }], [{ product: 'catalog', extra: 1 }], 'catalog']) {
    assert.ok(codes(analyzeLayers(PLATFORM, [catalog(), orders(/** @type {any} */ (bad))]).diagnostics).includes('layer.header-invalid'), JSON.stringify(bad));
  }
});

// Each product file is an entity of kind product (version, dependsOn, references), and an integrity rule over products is evaluated on the layered model: acyclicity through a derived relation, or a stricter policy that refuses every cross-product reference.
// @evidence product-dependencies-checked
test('products are entities that integrity rules range over', () => {
  const rules = {
    integrityRelations: [{ id: 'product-depends-on', statement: 'Product a depends on b, directly or through others.', params: [{ name: 'a', kinds: ['product'] }, { name: 'b', kinds: ['product'] }], clauses: ['b in a.dependsOn', 'exists m in a.dependsOn, product-depends-on(m, b)'] }],
    integrityRules: [
      { id: 'product-dependencies-acyclic', statement: 'No product depends on itself through its dependencies.', severity: 'error', rule: 'forall p : product, !product-depends-on(p, p)' },
      { id: 'no-cross-product-references', statement: 'No product refers into another.', severity: 'warning', rule: 'forall p : product, !nonempty p.references' },
    ],
  };
  const platform = PLATFORM.replace(/\n\}\s*$/, `,\n"integrityRelations": ${JSON.stringify(rules.integrityRelations)},\n"integrityRules": ${JSON.stringify(rules.integrityRules)}\n}\n`);
  const a = analyzeLayers(platform, [catalog(), orders([{ product: 'catalog' }])]);
  const p = a.model?.entities.get('orders');
  assert.equal(p?.kind, 'product');
  assert.deepEqual(p?.data, { id: 'orders', name: 'orders', version: '1.0.0', dependsOn: ['catalog'], references: ['catalog'], file: 'orders.jsonc' });
  assert.equal(p?.loc.file, 'orders.jsonc');
  const violated = a.diagnostics.filter((d) => d.code === 'integrity.violated');
  assert.deepEqual(violated.map((d) => [d.severity, d.entityId]), [['warning', 'orders']]);
  assert.ok(!a.diagnostics.some((d) => d.code === 'integrity.vacuous'));
  const cyc = analyzeLayers(platform, [product('alpha', { dependsOn: [{ product: 'beta' }] }), product('beta', { dependsOn: [{ product: 'alpha' }] })]);
  assert.deepEqual(cyc.diagnostics.filter((d) => d.code === 'integrity.violated' && /product-dependencies-acyclic/.test(d.message)).map((d) => d.entityId).sort(), ['alpha', 'beta']);
});

// Admission refuses a product whose dependency is absent or out of range, an upgrade that leaves a dependant's range or breaks what it refers to, and the removal of a product another depends on.
// @evidence product-dependencies-admission
test('admission refuses absent and incompatible and breaking and still-referenced dependencies', () => {
  const dep = [{ product: 'catalog', versions: { min: '1.0.0', below: '2.0.0' } }];
  assert.deepEqual(admitProduct(PLATFORM, [], orders(dep)).reasons.map((r) => r.code), ['admit.dependency-absent']);
  assert.deepEqual(admitProduct(PLATFORM, [catalog('2.0.0')], orders(dep)).reasons.map((r) => r.code), ['admit.dependency-incompatible']);
  assert.equal(admitProduct(PLATFORM, [catalog('1.0.0')], orders(dep)).verdict, 'admitted');
  // Upgrades of the catalog with orders installed.
  const installed = [catalog('1.0.0'), orders(dep)];
  const more = [{ name: 'tenant', type: 'tenant-id' }, { name: 'slug', type: 'string' }, { name: 'title', type: 'string' }];
  assert.equal(admitProduct(PLATFORM, installed, catalog('1.1.0', more)).verdict, 'admitted');
  assert.deepEqual(admitProduct(PLATFORM, installed, catalog('2.0.0')).reasons.map((r) => r.code), ['admit.dependency-incompatible']);
  const retyped = admitProduct(PLATFORM, installed, catalog('1.2.0', [{ name: 'tenant', type: 'tenant-id' }, { name: 'slug', type: 'u64' }]));
  assert.deepEqual(retyped.reasons.map((r) => [r.code, r.id, r.entity]), [['admit.breaking-reference', 'orders', 'catalog__item']]);
  assert.match(retyped.reasons[0].message, /"slug" changed from "string" to "u64"/);
  const removed = admitProduct(PLATFORM, installed, product('catalog', { version: '1.3.0', records: [{ id: 'catalog__thing', name: 'Thing', owner: 'product-module', key: ['tenant'], fields: [{ name: 'tenant', type: 'tenant-id' }], retention: 'Until the tenant deletes it.' }] }));
  assert.deepEqual(removed.reasons.map((r) => [r.code, r.change]), [['admit.breaking-reference', 'removed']]);
  // Removal.
  const r = admitProductRemoval(PLATFORM, installed, 'catalog');
  assert.equal(r.verdict, 'rejected');
  assert.deepEqual(r.reasons.map((x) => [x.code, x.dependants]), [['admit.product-referenced', ['orders']]]);
  assert.equal(admitProductRemoval(PLATFORM, installed, 'orders').verdict, 'admitted');
});
