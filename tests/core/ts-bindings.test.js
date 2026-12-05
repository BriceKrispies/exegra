import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { validateModule } from '../../src/core/spec-ir.js';
import { diffSnapshots, schemaSnapshot } from '../../src/core/relational-snapshot.js';
import { liftFiles, lowerSpec, readStored } from '../../src/plugins/typescript/index.js';
import { migrateSpec, snapshotSpec } from '../../src/plugins/typescript/snapshot.js';

// Schema, query and route binding means on an invented shop: tests/fixtures/ts-shop, with type stubs shaped
// like a Postgres table and query builder and an HTTP router.

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const SHOP = path.join(ROOT, 'tests', 'fixtures', 'ts-shop');
const PROFILE = path.join(SHOP, 'profile');
const FILES = fs.readFileSync(path.join(SHOP, 'files.txt'), 'utf8').split(/\r?\n/).filter(Boolean);
const tmp = (name) => fs.mkdtempSync(path.join(os.tmpdir(), `exegra-shop-${name}-`));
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

const spec = tmp('spec');
const lifted = liftFiles({ root: SHOP, files: FILES, profileDir: PROFILE, out: spec });
const stored = Object.fromEntries(FILES.map((f) => [f, readStored(read(spec, `${f}.ir.json`))]));
const snap = snapshotSpec(spec);

// @evidence ts-bindings-neutral-lift
test('the shop lifts to struct.data, struct.query and struct.http and lowers back byte for byte', () => {
  assert.deepEqual(lifted.failed, []);
  assert.deepEqual(lifted.files.filter((f) => !f.lossless || f.strictFindings), [], 'lossless and valid against the published catalogue');
  const low = tmp('low');
  lowerSpec({ spec, profileDir: PROFILE, out: low });
  for (const f of FILES) assert.equal(read(low, f), read(SHOP, f), `${f} round-trips`);
  const all = new Set(Object.values(stored).flatMap((m) => [...opsOf(m)]));
  for (const op of ['struct.data.namespace', 'struct.data.enum', 'struct.data.record', 'struct.data.field', 'struct.data.constraint', 'struct.data.key',
    'struct.data.reference', 'struct.data.index', 'struct.query.select', 'struct.query.from', 'struct.query.filter', 'struct.query.join-on',
    'struct.query.cmp', 'struct.query.values', 'struct.query.on-conflict', 'struct.query.sort', 'cap.persist.rel.transaction',
    'struct.http.module', 'struct.http.route', 'struct.http.middleware', 'cap.http.serve.request-part']) assert.ok(all.has(op), `${op} is lifted somewhere`);
  assert.deepEqual([...all].filter((op) => op.startsWith('lib.ts.drizzle-orm') || op.startsWith('lib.ts.elysia')), [], 'no schema, query or route call stays a library op');
  // raw SQL fragments are the plugin's opaque op and lib.ts.es a host pack, both registered with the run's packs
  for (const f of FILES) assert.deepEqual(validateModule(stored[f]).filter((x) => !x.message.startsWith('cap.persist.rel.raw-fragment ') && !x.message.includes('lib.ts.es')), [], `${f} validates against the standard catalogue`);
});

// @evidence ts-bindings-neutral-lift
test('binding means move schema, query and route lines from library-bound to neutral', () => {
  const packs = tmp('nomeans');
  fs.writeFileSync(path.join(packs, 'plugin.json'), JSON.stringify({ plugin: 'ts', aliases: {}, opaque: [] }));
  const bare = liftFiles({ root: SHOP, files: FILES, profileDir: PROFILE, packsDir: packs, out: tmp('bare') });
  const share = (c, t) => c.totals.lines[t];
  assert.equal(share(bare.census, 'neutral') + share(bare.census, 'library-bound'), share(lifted.census, 'neutral') + share(lifted.census, 'library-bound'), 'the same lines are counted');
  assert.ok(share(lifted.census, 'library-bound') < share(bare.census, 'library-bound') / 3, 'most library-bound lines become neutral');
  for (const f of ['src/db/queries.ts', 'src/http/routes.ts']) assert.equal(lifted.census.files[f].lines['library-bound'], 0, `${f} is neutral`);
  // raw SQL in checks and partial indexes stays opaque, so only those entries stay library-bound
  assert.ok(lifted.census.files['src/db/schema.ts'].lines['library-bound'] > 0);
  assert.ok(lifted.census.files['src/db/schema.ts'].lines.neutral > lifted.census.files['src/db/schema.ts'].lines['library-bound']);
});

// @evidence ts-bindings-schema-snapshot
test('the schema snapshot derived from the IR holds tables, columns, keys, references, indexes, checks and enums', () => {
  const s = snap.schema;
  assert.deepEqual(s.unresolved, []);
  assert.deepEqual(s.namespaces, ['shop']);
  assert.deepEqual(s.enums['shop.order_state'].values, ['open', 'paid', 'shipped', 'cancelled'], 'enum values follow a constant across the module');
  assert.deepEqual(Object.keys(s.tables), ['public.customers', 'shop.order_lines', 'shop.orders', 'shop.products']);
  const orders = s.tables['shop.orders'];
  assert.deepEqual(orders.columnOrder, ['id', 'customer_id', 'state', 'placed_at', 'note']);
  assert.deepEqual(orders.columns.id, { default: { random: true }, primaryKey: true, type: 'uuid' });
  assert.deepEqual(orders.columns.customer_id.references, { table: 'public.customers', column: 'id', name: 'orders_customer_fk', onDelete: 'restrict' });
  assert.deepEqual(orders.columns.state, { default: { value: 'open' }, enum: 'shop.order_state', notNull: true, type: 'enum' });
  assert.deepEqual(orders.columns.placed_at.typeParams, { withTimezone: true });
  assert.deepEqual(orders.indexes.orders_customer_placed_idx, { columns: [{ column: 'customer_id' }, { column: 'placed_at', dir: 'desc' }], unique: false });
  assert.equal(orders.indexes.orders_open_idx.where, '"state" = \'open\'');
  const products = s.tables['shop.products'];
  assert.equal(products.checks.products_price_positive, '"price" > 0');
  assert.deepEqual(products.columns.price.typeParams, { precision: 10, scale: 2 });
  assert.equal(products.columns.tags.array, true);
  assert.equal(products.columns.currency.enum, 'public.currency');
  const lines = s.tables['shop.order_lines'];
  assert.deepEqual(lines.primaryKey, { columns: ['order_id', 'product_id'], name: 'order_lines_pk' });
  assert.equal(lines.rls, true);
  assert.equal(s.tables['shop.orders'].rls, undefined);
  assert.deepEqual(lines.foreignKeys.map((f) => [f.name, f.columns, f.references, f.onDelete ?? null]), [
    ['order_lines_order_fk', ['order_id'], { table: 'shop.orders', columns: ['id'] }, 'cascade'],
    ['order_lines_product_fk', ['product_id'], { table: 'shop.products', columns: ['id'] }, null],
  ]);
  assert.equal(s.tables['public.customers'].indexes.customers_email_unique.unique, true);
});

// @evidence ts-bindings-schema-snapshot
test('routes and query shapes are derived from the IR', () => {
  const routes = snap.routes.items.map((r) => [r.method, r.path, r.middleware.join(','), JSON.stringify(r.hook)]);
  assert.deepEqual(routes, [
    ['GET', '/shop/orders/open/:customerId', 'guard', '{"requireSession":true}'],
    ['PATCH', '/shop/orders/paid', '', '{"requireService":true}'],
    ['POST', '/shop/orders/', 'guard', '{"requireSession":true}'],
    ['GET', '/shop/products', '', '{"detail":{"summary":"Search the catalogue","tags":["catalogue"]}}'],
  ]);
  const post = snap.routes.items.find((r) => r.method === 'POST');
  assert.deepEqual(Object.keys(post.schemas), ['body', 'response']);
  assert.equal(post.schemas.body.kind, 'Object');
  assert.ok(snap.routes.items.every((r) => r.module === 'module.shop'));
  const q = Object.fromEntries(snap.queries.items.map((x) => [`${x.where.split('#')[1]}:${x.kind}:${[...x.writes, ...x.reads].join(',')}`, x.clauses.join(',')]));
  assert.equal(q['openOrders:select:shop.order_lines,shop.orders'], 'filter,from,group,join-on,select');
  assert.equal(q['markPaid:update:shop.orders'], 'filter,returning,set,update');
  assert.equal(q['upsertCustomer:insert:public.customers'], 'insert,on-conflict,values');
  assert.equal(q['forgetCustomer:delete:public.customers'], 'delete,filter');
});

// @evidence ts-bindings-migration-intent
test('a snapshot is taken at a revision of the spec, and two revisions diff to neutral migration steps', () => {
  const repo = tmp('repo');
  const g = (...a) => execFileSync('git', a, { cwd: repo, encoding: 'utf8' });
  g('init', '-q');
  g('config', 'user.email', 'shop@example.invalid');
  g('config', 'user.name', 'shop');
  const out = path.join(repo, 'spec');
  liftFiles({ root: SHOP, files: ['src/db/schema.ts'], profileDir: PROFILE, out });
  g('add', '-A');
  g('commit', '-qm', 'v1');
  const v1 = g('rev-parse', 'HEAD').trim();
  // the next revision of the schema: a column added and one changed, an index added, a check dropped, an enum value added
  const src = tmp('v2');
  fs.cpSync(SHOP, src, { recursive: true });
  const file = path.join(src, 'src/db/schema.ts');
  const text = read(src, 'src/db/schema.ts')
    .replace('"cancelled"] as const', '"cancelled", "refunded"] as const')
    .replace('    note: text("note"),\n', '    note: text("note").notNull(),\n    total: numeric("total"),\n')
    .replace('    check("products_price_positive", sql`${table.price} > 0`),\n', '    index("products_title_idx").on(table.title),\n');
  fs.writeFileSync(file, text);
  fs.rmSync(out, { recursive: true });
  liftFiles({ root: src, files: ['src/db/schema.ts'], profileDir: path.join(src, 'profile'), out });
  g('add', '-A');
  g('commit', '-qm', 'v2');
  const atV1 = snapshotSpec(out, v1).schema;
  assert.deepEqual(atV1.tables['shop.orders'].columnOrder, ['id', 'customer_id', 'state', 'placed_at', 'note'], 'the snapshot at v1 is read from git');
  const m = migrateSpec(out, v1, 'HEAD');
  assert.equal(m.op, 'struct.data.migration');
  assert.notEqual(m.attrs.from, m.attrs.to);
  const steps = m.attrs.steps.map((s) => [s.kind, s.table ?? s.enum, s.column ?? s.name ?? null]);
  assert.deepEqual(steps, [
    ['alter-enum', 'shop.order_state', null],
    ['add-column', 'shop.orders', 'total'],
    ['alter-column', 'shop.orders', 'note'],
    ['add-index', 'shop.products', 'products_title_idx'],
    ['drop-check', 'shop.products', 'products_price_positive'],
  ]);
  assert.deepEqual(m.attrs.steps[0].add, ['refunded']);
  assert.deepEqual(m.attrs.steps[2].changes, { notNull: { from: null, to: true } });
  assert.deepEqual(diffSnapshots(atV1, atV1).attrs.steps, [], 'a snapshot does not differ from itself');
  assert.equal(validateModule({ ir: '1.2.0', uid: 'u-000000000001', path: 'm', imports: [], dialects: { core: '1.2.0', 'struct.data': '1.2.0' }, decls: [{ kind: 'const', uid: 'u-000000000002', ty: { k: 'dyn' }, value: m }] }).length, 0, 'the migration is a valid struct.data op');
});

// @evidence ts-bindings-schema-snapshot
test('a schema built without a namespace or extras still snapshots', () => {
  const s = schemaSnapshot([{ uid: 'u-a', path: 'a', decls: [{ kind: 'const', uid: 'u-t', ty: { k: 'dyn' }, value: { op: 'struct.data.record', attrs: { table: 'notes' }, args: [
    { op: 'core.record', attrs: { fields: ['u-f'] }, args: [{ op: 'struct.data.constraint', attrs: { kind: 'not-null' }, args: [{ op: 'struct.data.field', attrs: { column: 'body', type: 'text' } }] }] },
  ] } }] }], { names: { 'u-f': 'body' } });
  assert.deepEqual(s.tables['public.notes'].columns, { body: { notNull: true, type: 'text' } });
  assert.deepEqual(s.tables['public.notes'].fields, { body: 'body' });
});
