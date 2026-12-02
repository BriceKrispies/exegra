import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { readinessGaps } from '../../src/core/readiness.js';
import { columnName, columnType, fillTemplate, storageNaming, tableName } from '../../src/core/relational-storage.js';
import { requiredCapabilities } from '../../src/core/capabilities.js';
import { spec, get, STORAGE_FIXTURES, OPERATION_FIXTURES, READINESS_FIXTURES } from '../fixtures/relational-storage/fixtures.js';

// Relational storage and operation declarations (EX-35): a shop generated as TypeScript over Postgres, and for each
// rule a mutation of it that breaks exactly that rule once.

const doc = fs.readFileSync(new URL('../../docs/model-and-format.md', import.meta.url), 'utf8');
const errors = (/** @type {any} */ r) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error');
const codes = (/** @type {any} */ ds) => ds.map((/** @type {any} */ d) => d.code);
const show = (/** @type {any} */ r) => r.diagnostics.map((/** @type {any} */ d) => `${d.code} ${d.message}`).join('\n');

// The shop with tables in a per-tenant and a control partition, row policies, column overrides, named constraints
// and served operations validates with no error and no readiness gap, targeting typescript over postgres and rust.
// @evidence relational-storage-rules operation-declaration-rules typescript-postgres-readiness
test('a shop stored in postgres with declared operations validates and is ready', () => {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    const r = analyzeSpec(spec(undefined, { generation }));
    assert.deepEqual(errors(r).map((/** @type {any} */ d) => `${d.code} ${d.message}`), []);
    assert.deepEqual(readinessGaps(/** @type {any} */ (r.model)), []);
  }
});

// The conventions name tables, columns and constraints; a record or field states a name only where it deviates.
// @evidence relational-storage-rules
test('names and column types follow the conventions and the overrides', () => {
  const r = analyzeSpec(spec());
  const model = /** @type {any} */ (r.model);
  const rec = (/** @type {string} */ id) => model.entities.get(id);
  const fld = (/** @type {string} */ id, /** @type {string} */ name) => rec(id).data.fields.find((/** @type {any} */ f) => f.name === name);
  assert.equal(tableName(model, rec('order')), 'order');
  assert.equal(tableName(model, rec('order-line')), 'order_lines');
  assert.equal(tableName(model, rec('audit-entry')), 'audit_entry');
  assert.equal(columnName(model, fld('order-line', 'tenant-id')), 'tenant_id');
  assert.equal(columnName(model, fld('order-line', 'note')), 'note_text');
  assert.equal(columnType(model, fld('order-line', 'id')), 'uuid');
  assert.equal(columnType(model, fld('order-line', 'price')), 'numeric(18,2)');
  assert.equal(columnType(model, fld('order-line', 'status')), 'text');
  assert.equal(columnType(model, fld('order-line', 'tags')), 'jsonb');
  assert.equal(columnType(model, fld('order', 'created-at')), 'timestamptz');
  const n = storageNaming(model);
  assert.equal(n.foreignKey, 'fk_{table}_{column}');
  assert.equal(fillTemplate(n.index, { table: 'order', columns: 'tenant_id_created_at_desc' }), 'order_tenant_id_created_at_desc_idx');
});

// A literal SQL default is accepted with a warning, since nothing checks it against the store.
// @evidence relational-storage-rules
test('an expression default is a warning and not an error', () => {
  const r = analyzeSpec(spec((d) => { get(d.records, 'order').fields[2].column.default = { kind: 'expression', sql: "now() - interval '1 day'" }; }));
  assert.deepEqual(codes(errors(r)), [], show(r));
  assert.deepEqual(codes(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'warning')), ['record.column-default-expression']);
});

// A name template with an unknown placeholder is reported once as generation.storage-naming; further fixtures break
// each of the other storage rules once (storage types, partitions, row policy kinds, record partition, row policies,
// checks, columns, unique names, index entries, duplicate tables).
// @evidence relational-storage-rules # a name template with an unknown placeholder is reported once as generation.storage-naming
// @evidence relational-storage-rules # a record in an undeclared partition is reported once as record.storage-partition
// @evidence relational-storage-rules # two records stored in one table is reported once as record.table-duplicate
// A tenant input that is not an input is reported once as contract.tenant-input; further fixtures break the tool
// name, idempotency, error code and alternative admission rules once each.
// @evidence operation-declaration-rules # a tenant input that is not an input is reported once as contract.tenant-input
// @evidence operation-declaration-rules # anyOf with a single admission is reported once as contract.auth-structured
// @evidence operation-declaration-rules # a public contract one of whose admissions is the service credential is reported once as auth.service-public
for (const [title, code, mutate] of [...STORAGE_FIXTURES, ...OPERATION_FIXTURES]) {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    test(`${title} is reported once as ${code} (${generation})`, () => {
      const r = analyzeSpec(spec(mutate, { generation }));
      assert.deepEqual(codes(errors(r)), [code], show(r));
      assert.ok(errors(r)[0].loc && errors(r)[0].loc.line > 1);
    });
  }
}

// A record without a namespace is the only gap targeting typescript over postgres, and no gap targeting rust;
// further fixtures leave each other readiness gap once.
// @evidence typescript-postgres-readiness # a record without a namespace is reported once as ready.storage-namespace-missing
// @evidence typescript-postgres-readiness # a served contract without messages is reported once as ready.messages-missing
// @evidence typescript-postgres-readiness # a request-scoped contract with no tenant source is reported once as ready.tenant-source-missing
for (const [title, code, mutate] of READINESS_FIXTURES) {
  test(`${title} is reported once as ${code} only targeting typescript over postgres`, () => {
    const ts = analyzeSpec(spec(mutate));
    assert.deepEqual(codes(readinessGaps(/** @type {any} */ (ts.model))), [code]);
    assert.deepEqual(codes(errors(ts)), [code], show(ts));
    const rust = analyzeSpec(spec(mutate, { generation: 'rust' }));
    assert.deepEqual(codes(errors(rust)), [], show(rust));
  });
}

// A specification without any of the additions is unchanged: the shop with storage, columns, operation facts and
// alternative admissions removed reports exactly what it reported before they existed.
// @evidence relational-storage-rules operation-declaration-rules
test('a specification without the additions is unchanged', () => {
  const r = analyzeSpec(spec((d) => {
    for (const k of ['storage', 'storageNaming', 'storageTypes', 'partitions', 'rowPolicyKinds']) delete d.system.generation[k];
    d.system.generation.target = 'rust';
    for (const x of d.records) {
      delete x.storage;
      for (const f of x.fields) {
        delete f.column; delete f.referenceScope; delete f.refersToFields; delete f.onUpdate;
        if (f.onDelete === 'no-action') f.onDelete = 'restrict';
        if (f.constraints) { for (const k of ['minLength', 'trimmed', 'finite']) delete f.constraints[k]; }
      }
      x.indexes = (x.indexes ?? []).map((/** @type {any} */ ix, /** @type {number} */ i) => ({ name: `ix-${i}`, fields: ix.fields.map((/** @type {any} */ f) => (typeof f === 'string' ? f : f.field)).filter(Boolean) })).filter((/** @type {any} */ ix) => ix.fields.length);
    }
    for (const c of d.contracts) {
      for (const k of ['tenantInput', 'idempotency', 'messages', 'surfaces', 'rowAccess']) delete c[k];
      if (c.binding) { delete c.binding.tool; delete c.binding.catalogId; delete c.binding.tags; }
      for (const e of c.errors ?? []) { delete e.code; delete e.messageKey; }
      if (c.auth.anyOf) c.auth = c.auth.anyOf[0];
    }
    for (const a of d.audits) delete a.action;
    for (const ty of d.types) delete ty.wireCase;
  }));
  assert.deepEqual(codes(errors(r)), [], show(r));
  assert.deepEqual(readinessGaps(/** @type {any} */ (r.model)), []);
});

// With alternative admissions a contract requires what any alternative requires.
// @evidence operation-declaration-rules
test('a contract with alternative admissions requires the capabilities of each', () => {
  const r = analyzeSpec(spec((d) => { get(d.contracts, 'add-order-line').auth.anyOf[1].requires = ['orders-read']; }));
  assert.deepEqual(codes(errors(r)), [], show(r));
  assert.deepEqual(requiredCapabilities(/** @type {any} */ (r.model).entities.get('add-order-line')).sort(), ['orders-read', 'orders-write']);
});

test('every new code has a negative fixture and is documented', () => {
  const want = ['generation.storage-naming', 'generation.storage-types', 'generation.partitions', 'generation.row-policy-kinds', 'record.storage-partition', 'record.row-policy', 'record.storage-check', 'record.column', 'record.unique-name', 'record.table-duplicate', 'record.reference-scope', 'record.field-constraints',
    'contract.tenant-input', 'contract.binding-tool', 'contract.idempotency', 'contract.error-code', 'contract.catalog-id', 'contract.error-message', 'type.wire-case',
    'ready.storage-namespace-missing', 'ready.storage-partition-missing', 'ready.row-policy-missing', 'ready.column-type-unresolved', 'ready.binding-missing', 'ready.messages-missing', 'ready.idempotency-missing', 'ready.tenant-source-missing'];
  const have = new Set([...STORAGE_FIXTURES, ...OPERATION_FIXTURES, ...READINESS_FIXTURES].map(([, code]) => code));
  assert.deepEqual(want.filter((c) => !have.has(c)), []);
  for (const code of [...want, 'record.column-default-expression']) assert.ok(doc.includes(`\`${code}\``), `code ${code} is documented`);
});
