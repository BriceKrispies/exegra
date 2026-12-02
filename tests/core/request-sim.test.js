import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { analyzeSpec } from '../../src/core/analyze.js';
import { simulateRequest, simulateQuery, SimulationError } from '../../src/core/request-sim.js';

// Request simulation on the shop fixture (docs/request-simulation.md): requests to place-order and cart-total run on
// the Lean request step against the world states before-sale and sale-restocked.

const SHOP = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', 'fixtures', 'request-sim', 'shop', 'spec.jsonc');
const TEXT = fs.readFileSync(SHOP, 'utf8');
const errors = (/** @type {any} */ r) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error');

/** The shop with `edit` applied to its text. @param {(s: string) => string} [edit] */
function shop(edit = (s) => s) {
  const text = edit(TEXT);
  return analyzeSpec(text);
}
const MODEL = /** @type {any} */ (shop().model);

/** @param {string} contract @param {string} as @param {string} tenant @param {any} input @param {string} [state] */
const run = (contract, as, tenant, input, state = 'before-sale') => simulateRequest(MODEL, { contract, as, tenant, input, state });

/** The store rows of a record in a result, as objects of core values. @param {any} r @param {string} record */
const rowsOf = (r, record) => r.store.filter((/** @type {any} */ x) => x.record === record).map((/** @type {any} */ x) => Object.fromEntries(x.values));

/** A text replaced exactly once. @param {string} a @param {string} b */
const once = (a, b) => (/** @type {string} */ s) => {
  assert.equal(s.split(a).length, 2, `"${a}" occurs once in the fixture`);
  return s.replace(a, b);
};

// @evidence request-simulation-shop
test('the shop fixture validates with no error', () => {
  assert.deepEqual(errors(shop()).map((/** @type {any} */ d) => `${d.code} ${d.message}`), []);
});

// @evidence request-simulation-shop
test('alice places an order from her cart with a coupon and the whole change set commits', () => {
  const r = run('place-order', 'alice', 't-a', { order: 'o-301', cart: 'c-17', coupon: 'SPRING' });
  assert.deepEqual(r.outcome, { kind: 'ok', response: { order: 'o-301', total: 7560 } });
  assert.equal(r.admission.admitted, true);
  assert.equal(r.committed.length, 6);
  assert.equal(r.storeChanged, true);
  assert.deepEqual(rowsOf(r, 'coupon').find((/** @type {any} */ c) => c.code === 'SPRING').uses, 42);
  assert.deepEqual(rowsOf(r, 'stock').map((/** @type {any} */ s) => [s.sku, s.available, s.version]), [['sku-1', 3, 2], ['sku-2', 0, 4]]);
  assert.deepEqual(r.queued, ['event order-placed {order "o-301"}']);
  assert.match(r.tree, /5 response: ok order "o-301", total 7560/);
});

// @evidence request-simulation-shop
test('dave is refused at admission in a tenant he is not a member of and nothing changes', () => {
  const r = run('place-order', 'dave', 't-a', { order: 'o-302', cart: 'c-17' });
  assert.equal(r.outcome.kind, 'refused');
  assert.equal(r.outcome.phase, 'admission');
  assert.deepEqual(r.admission.refusals, [[0, 'membership tenant: dave is not a member of t-a'], [1, 'requires orders-admin: no role of dave confers it here']]);
  assert.equal(r.storeChanged, false);
  assert.deepEqual(r.rounds, []);
});

// @evidence request-simulation-shop
test('carol is refused in a tenant whose plan does not entitle placing orders', () => {
  const r = run('place-order', 'carol', 't-c', { order: 'o-302', cart: 'c-17' });
  assert.equal(r.outcome.phase, 'admission');
  assert.match(r.admission.refusals[0][1], /plan does not entitle it/);
});

// @evidence request-simulation-shop
test('an input of the wrong type and a missing input are refused before any load', () => {
  const r = run('place-order', 'alice', 't-a', { order: 5 });
  assert.equal(r.outcome.kind, 'refused');
  assert.equal(r.outcome.phase, 'inputs');
  assert.deepEqual(r.inputNotes, ['input order: 5 is not a string', 'input cart is missing']);
  assert.equal(r.storeChanged, false);
});

// @evidence request-simulation-shop
test('bob cannot load the cart of alice and the request fails with cart-not-found', () => {
  const r = run('place-order', 'bob', 't-a', { order: 'o-302', cart: 'c-17' });
  assert.deepEqual([r.outcome.kind, r.outcome.error], ['error', 'cart-not-found']);
  assert.ok(r.rounds.every((/** @type {any} */ x) => x.loaded.every((/** @type {string} */ l) => !l.startsWith('cart@'))));
  assert.equal(r.storeChanged, false);
});

// @evidence request-simulation-shop
test('carol in t-b loads only the cart of t-b with the same id', () => {
  const r = run('cart-total', 'carol', 't-b', { cart: 'c-17' });
  assert.deepEqual(r.outcome, { kind: 'ok', response: { total: 2500 } });
  assert.ok(r.rounds.flatMap((/** @type {any} */ x) => x.loaded).every((/** @type {string} */ l) => l.includes('@t-b')));
});

// @evidence request-simulation-shop
test('an order id that exists conflicts at commit and is retried twice before failing', () => {
  const r = run('place-order', 'alice', 't-a', { order: 'o-1', cart: 'c-17' });
  assert.deepEqual([r.outcome.kind, r.outcome.error], ['error', 'conflict']);
  assert.equal(r.conflicts, 2);
  assert.equal(r.committed, null);
  assert.match(r.commitError, /same key/);
  assert.equal(r.storeChanged, false);
  assert.deepEqual(r.queued, []);
});

// @evidence request-simulation-shop
test('a change set taking stock below zero is refused at commit with nothing written', () => {
  const r = run('place-order', 'bob', 't-a', { order: 'o-303', cart: 'c-18' });
  assert.deepEqual([r.outcome.kind, r.outcome.error], ['error', 'fault']);
  assert.equal(r.conflicts, 0);
  assert.match(r.commitError, /available: -1 is below the minimum 0/);
  assert.equal(r.proposed.length, 3);
  assert.equal(r.storeChanged, false);
});

// @evidence request-simulation-shop
test('bob places the same order on the restocked world state', () => {
  const r = run('place-order', 'bob', 't-a', { order: 'o-303', cart: 'c-18' }, 'sale-restocked');
  assert.deepEqual(r.outcome, { kind: 'ok', response: { order: 'o-303', total: 6800 } });
});

// @evidence request-simulation-shop
test('an exhausted coupon fails with coupon-exhausted', () => {
  const r = run('place-order', 'alice', 't-a', { order: 'o-9', cart: 'c-17', coupon: 'OLD' });
  assert.deepEqual([r.outcome.kind, r.outcome.error], ['error', 'coupon-exhausted']);
});

const BROKEN_REF = once('{ "tenant": "t-a", "id": "l-3", "cart": "c-18"', '{ "tenant": "t-a", "id": "l-3", "cart": "c-99"');

// @evidence world-state-rules-checked
test('a world state with a broken reference is reported by validate', () => {
  const ds = errors(shop(BROKEN_REF));
  assert.deepEqual(ds.map((/** @type {any} */ d) => d.code), ['world-state.rule', 'world-state.rule']);
  assert.deepEqual(ds.map((/** @type {any} */ d) => d.entityId), ['before-sale', 'sale-restocked']);
  assert.match(ds[0].message, /reference rule of record "cart-line"/);
  assert.match(ds[0].message, /c-99/);
});

// @evidence world-state-rules-checked
test('the simulator refuses a world state with a broken reference', () => {
  const model = /** @type {any} */ (shop(BROKEN_REF).model);
  assert.throws(() => simulateRequest(model, { contract: 'cart-total', as: 'alice', tenant: 't-a', input: { cart: 'c-17' }, state: 'before-sale' }),
    (e) => e instanceof SimulationError && /breaks a record rule/.test(e.message));
});

// @evidence world-state-rules-checked
test('world state rows of the wrong type and unknown fields and tenants are reported', () => {
  const cases = /** @type {[(s: string) => string, string, RegExp][]} */ ([
    [once('"tenant": "t-a", "sku": "sku-1", "available": 5', '"tenant": "t-a", "sku": "sku-1", "available": "five"'), 'world-state.row', /"five" is not a i64/],
    [once('"region": "abroad"', '"region": "abroad", "vip": true'), 'world-state.row', /"vip", which is not a field of record "customer"/],
    [once('{ "tenant": "t-a", "code": "OLD"', '{ "tenant": "t-z", "code": "OLD"'), 'world-state.tenant', /tenant "t-z", which is not a tenant/],
    [once('{ "id": "before-sale",', '{ "id": "before-sale", "basedOn": "sale-restocked",'), 'world-state.based-on', /has a cycle/],
    [once('{ "tenant": "t-a", "id": "o-1",', '{ "id": "o-1",'), 'world-state.rule', /tenant rule of record "order"/],
  ]);
  for (const [edit, code, message] of cases) {
    const ds = errors(shop(edit));
    assert.ok(ds.length >= 1 && ds.every((/** @type {any} */ d) => d.code === code), `${code}: ${ds.map((/** @type {any} */ d) => `${d.code} ${d.message}`).join(' | ')}`);
    assert.match(ds[0].message, message);
  }
});

// @evidence change-set-derivation-checked
test('store derivations that break the change set rules are each reported once', () => {
  const cases = /** @type {[(s: string) => string, string, RegExp][]} */ ([
    [once('"stocks": "stock"', '"stocks": "stock-level"'), 'derivation.store', /not a record/],
    [once('"conflict": "conflict", "insufficient"', '"conflict": "clash", "insufficient"'), 'derivation.store', /"conflict" of contract "place-order"/],
    [once('"rows": { "carts": "cart", "lines": "cart-line", "stocks": "stock", "coupons": "coupon" },', '"rows": { "carts": "cart", "lines": "cart-line", "stocks": "stock", "coupons": "coupon" }, "commit": "cart-total",'), 'derivation.store', /names no commit contract/],
    [once('"rows": { "carts": "cart", "lines": "cart-line", "stocks": "stock", "coupons": "coupon" }', '"rows": { "carts": "cart", "lines": "cart-line", "stocks": "coupon", "coupons": "coupon" }'), 'derivation.store', /not a field of record "coupon"/],
  ]);
  for (const [edit, code, message] of cases) {
    const ds = errors(shop(edit));
    assert.deepEqual(ds.map((/** @type {any} */ d) => d.code), [code], ds.map((/** @type {any} */ d) => d.message).join(' | '));
    assert.match(ds[0].message, message);
  }
});

// @evidence change-set-derivation-checked
test('a change-set type with its fields out of order is reported as change-set.type', () => {
  const ds = errors(shop(once('{ "name": "writes", "type": "list<write>" }, { "name": "events", "type": "list<event-out>" }', '{ "name": "events", "type": "list<event-out>" }, { "name": "writes", "type": "list<write>" }')));
  assert.ok(ds.some((/** @type {any} */ d) => d.code === 'change-set.type' && /in that order/.test(d.message)), ds.map((/** @type {any} */ d) => `${d.code} ${d.message}`).join(' | '));
});

// @evidence request-simulation-query-terms
test('alice gets the value of her cart through a query term that joins lines to their cart and product', () => {
  const r = run('cart-value', 'alice', 't-a', { cart: 'c-17' });
  assert.deepEqual(r.outcome, { kind: 'ok', response: { total: 8400 } });
  assert.deepEqual(r.loads, ['from cart-line line join cart on line.cart join product on line.sku where line.cart = input cart']);
  assert.deepEqual(r.rounds[0].needs, []);
  assert.equal(r.rounds[0].loaded.length, 5);
  assert.match(r.tree, /query from cart-line line join cart on line\.cart/);
});

// @evidence request-simulation-query-terms
test('a join through a cart bob may not read loads none of its lines', () => {
  const r = run('cart-value', 'bob', 't-a', { cart: 'c-17' });
  assert.equal(r.outcome.kind, 'error');
  assert.equal(r.outcome.error, 'cart-not-found');
  assert.deepEqual(r.rounds[0].loaded, []);
});

// @evidence request-simulation-query-terms
test('a query term in t-b reads only rows of t-b', () => {
  const r = run('cart-value', 'carol', 't-b', { cart: 'c-17' });
  assert.deepEqual(r.outcome, { kind: 'ok', response: { total: 2500 } });
  assert.ok(r.rounds[0].loaded.length > 0 && r.rounds[0].loaded.every((/** @type {string} */ l) => /@t-b /.test(l)), r.rounds[0].loaded.join(' | '));
});

// @evidence request-simulation-query-terms
test('simulate --query groups and aggregates and reads through row policies', () => {
  const g = simulateQuery(MODEL, { state: 'before-sale', as: 'alice', tenant: 't-a', query: { from: 'cart-line', as: 'line', join: [{ as: 'product', along: 'line.sku' }], groupBy: { cart: 'line.cart' }, aggregates: { lines: 'count', units: 'sum line.quantity', dearest: 'max product.price' }, orderBy: ['line.cart'] } });
  assert.deepEqual(g.rows, [{ cart: 'c-17', lines: 2, units: 3, dearest: 3400 }, { cart: 'c-18', lines: 1, units: 2, dearest: 3400 }]);
  const s = simulateQuery(MODEL, { state: 'before-sale', as: 'alice', tenant: 't-a', query: { from: 'cart', orderBy: ['cart.id desc'], limit: 5, select: { id: 'cart.id', who: 'cart.customer' } } });
  assert.deepEqual(s.rows, [{ id: 'c-17', who: 'alice' }]);
  assert.throws(() => simulateQuery(MODEL, { state: 'before-sale', query: { from: 'cart', join: [{ along: 'cart.nope' }] } }), (/** @type {any} */ e) => e instanceof SimulationError && /"nope" is not a field of record "cart"/.test(e.message));
});

// @evidence change-set-derivation-checked
test('load query terms that do not check are each reported once as derivation.query', () => {
  const cases = /** @type {[(s: string) => string, RegExp][]} */ ([
    [once('"along": "line.sku"', '"along": "line.quantity"'), /not a reference to a record/],
    [once('"from": "cart-line"', '"from": "cart-lines"'), /"cart-lines" is not a record/],
    [once('"line.cart",', '"line.price",'), /do not compare/],
    [once('"from": "cart-line"', '"from": "cart-line", "select": { "id": "line.id" }'), /states no select/],
  ]);
  for (const [edit, message] of cases) {
    const ds = errors(shop(edit));
    assert.deepEqual(ds.map((/** @type {any} */ d) => d.code), ['derivation.query'], ds.map((/** @type {any} */ d) => d.message).join(' | '));
    assert.match(ds[0].message, message);
  }
});
