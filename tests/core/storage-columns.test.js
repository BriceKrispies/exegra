import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { readinessGaps } from '../../src/core/readiness.js';
import { arrayShape, columnType, uniqueSets } from '../../src/core/relational-storage.js';
import { spec, STORAGE_FIXTURES_38 } from '../fixtures/relational-storage/fixtures.js';

// Array, identity and generated columns, onUpdate, references to a unique set, index methods and expression
// entries, and parameterised row policies (EX-38), on the shop of tests/fixtures/relational-storage.

const doc = fs.readFileSync(new URL('../../docs/model-and-format.md', import.meta.url), 'utf8');
const errors = (/** @type {any} */ r) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error');
const codes = (/** @type {any} */ ds) => ds.map((/** @type {any} */ d) => d.code);
const show = (/** @type {any} */ r) => r.diagnostics.map((/** @type {any} */ d) => `${d.code} ${d.message}`).join('\n');

// The product record uses every addition and the shop still validates and is ready.
// @evidence relational-storage-columns
test('a record with array identity and generated columns and parameterised policies is ready', () => {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    const r = analyzeSpec(spec(undefined, { generation }));
    assert.deepEqual(codes(errors(r)), [], show(r));
    assert.deepEqual(readinessGaps(/** @type {any} */ (r.model)), []);
  }
});

// An array column is the element's column type with one [] per dimension; the referred unique sets include the
// key, the unique sets and unconditional unique indexes.
// @evidence relational-storage-columns
test('array columns take one dimension per list level', () => {
  const r = analyzeSpec(spec());
  const model = /** @type {any} */ (r.model);
  const product = model.entities.get('product');
  const fld = (/** @type {string} */ name) => product.data.fields.find((/** @type {any} */ f) => f.name === name);
  assert.equal(columnType(model, fld('labels')), 'text[]');
  assert.equal(columnType(model, fld('grid')), 'bigint[][]');
  assert.deepEqual(arrayShape('option<list<set<i32>>>'), { element: 'i32', dimensions: 2 });
  assert.equal(arrayShape('string'), undefined);
  assert.deepEqual(uniqueSets(product), [['id'], ['tenant-id', 'sku']]);
});

// onUpdate on a field that refers to nothing is reported once as record.on-update; further fixtures break the
// referred fields, the column value sources, the index method and name, and the row policy parameters.
// @evidence relational-storage-columns # onUpdate on a field that refers to nothing is reported once as record.on-update
// @evidence relational-storage-columns # referred fields that are not a unique set is reported once as record.refers-to-fields
// @evidence relational-storage-columns # an identity column with a default is reported once as record.column
// @evidence relational-storage-columns # an expression index without a name is reported once as record.index
// @evidence relational-storage-columns # a row policy without a parameter its kind declares is reported once as record.row-policy
for (const [title, code, mutate] of STORAGE_FIXTURES_38) {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    test(`${title} is reported once as ${code} (${generation})`, () => {
      const r = analyzeSpec(spec(mutate, { generation }));
      assert.deepEqual(codes(errors(r)), [code], show(r));
      assert.ok(errors(r)[0].loc && errors(r)[0].loc.line > 1);
    });
  }
}

test('every storage code of EX-38 is documented', () => {
  for (const code of ['record.on-update', 'record.refers-to-fields', 'record.index']) assert.ok(doc.includes(`\`${code}\``), `code ${code} is documented`);
});
