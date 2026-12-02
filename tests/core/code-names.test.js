import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { readinessGaps } from '../../src/core/readiness.js';
import { codeNameOf, mechanicalCodeName, typeStructure } from '../../src/core/codegen-model.js';
import { columnType } from '../../src/core/relational-storage.js';
import { fromWire, toWire } from '../../src/core/wire.js';
import { spec, CODE_NAME_FIXTURES } from '../fixtures/relational-storage/fixtures.js';

// Code names of types and records, and what the format already expresses for bytes columns and untagged unions in
// contract inputs (EX-38), on the shop of tests/fixtures/relational-storage.

const doc = fs.readFileSync(new URL('../../docs/model-and-format.md', import.meta.url), 'utf8');
const errors = (/** @type {any} */ r) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error');
const codes = (/** @type {any} */ ds) => ds.map((/** @type {any} */ d) => d.code);
const show = (/** @type {any} */ r) => r.diagnostics.map((/** @type {any} */ d) => `${d.code} ${d.message}`).join('\n');

// A type and a record with explicit code names, a bytes column and an untagged union input validate and are ready.
// @evidence entity-code-names
test('explicit code names validate and replace the mechanical name', () => {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    const r = analyzeSpec(spec(undefined, { generation }));
    assert.deepEqual(codes(errors(r)), [], show(r));
    assert.deepEqual(readinessGaps(/** @type {any} */ (r.model)), []);
  }
  const model = /** @type {any} */ (analyzeSpec(spec()).model);
  assert.equal(codeNameOf(model.entities.get('money')), 'MoneyAmount');
  assert.equal(codeNameOf(model.entities.get('audit-entry')), 'AuditRecord');
  assert.equal(codeNameOf(model.entities.get('order-line')), 'OrderLine');
  assert.equal(mechanicalCodeName('line-summary'), 'LineSummary');
  const digest = model.entities.get('audit-entry').data.fields.find((/** @type {any} */ f) => f.name === 'digest');
  assert.equal(columnType(model, digest), 'bytea');
});

// An untagged union in a contract input is written without a tag and read back by trying its variants in order.
// @evidence entity-code-names
test('an untagged union input round-trips without a tag', () => {
  const model = /** @type {any} */ (analyzeSpec(spec()).model);
  const t = /** @type {any} */ (typeStructure(model, 'price-filter'));
  const exact = fromWire(t, '9.50');
  assert.equal(exact.variant, 'Exact');
  assert.equal(toWire(t, exact), '9.50');
  const range = fromWire(t, { min: '1.00', max: '2.00' });
  assert.equal(range.variant, 'Range');
  assert.deepEqual(toWire(t, range), { min: '1.00', max: '2.00' });
});

// A code name that is not an identifier is reported once as entity.code-name, and so is one another record has.
// @evidence entity-code-names # a code name that is not an identifier is reported once as entity.code-name
// @evidence entity-code-names # a code name that is the mechanical name of another record is reported once as entity.code-name
for (const [title, code, mutate] of CODE_NAME_FIXTURES) {
  test(`${title} is reported once as ${code}`, () => {
    const r = analyzeSpec(spec(mutate));
    assert.deepEqual(codes(errors(r)), [code], show(r));
    assert.ok(errors(r)[0].loc && errors(r)[0].loc.line > 1);
  });
}

test('the code name rule is documented', () => {
  assert.ok(doc.includes('`entity.code-name`'));
});
