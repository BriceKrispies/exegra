import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { readinessGaps } from '../../src/core/readiness.js';
import { requiredCapabilities } from '../../src/core/capabilities.js';
import { spec, MEMBERSHIP_FIXTURES } from '../fixtures/relational-storage/fixtures.js';

// Admission and authorization of operations (EX-38), on the shop of tests/fixtures/relational-storage: membership
// admission, and for each rule a mutation that breaks exactly that rule once.

const doc = fs.readFileSync(new URL('../../docs/model-and-format.md', import.meta.url), 'utf8');
const errors = (/** @type {any} */ r) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error');
const codes = (/** @type {any} */ ds) => ds.map((/** @type {any} */ d) => d.code);
const show = (/** @type {any} */ r) => r.diagnostics.map((/** @type {any} */ d) => `${d.code} ${d.message}`).join('\n');

// Contracts admitted by membership alone (any signed-in principal; any member of the request's tenant) validate
// and are ready with no capability.
// @evidence membership-admission
test('contracts admitted by membership alone validate and are ready', () => {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    const r = analyzeSpec(spec(undefined, { generation }));
    assert.deepEqual(codes(errors(r)), [], show(r));
    assert.deepEqual(readinessGaps(/** @type {any} */ (r.model)), []);
    const model = /** @type {any} */ (r.model);
    assert.deepEqual(requiredCapabilities(model.entities.get('current-principal')), []);
    assert.deepEqual(requiredCapabilities(model.entities.get('count-open-lines')), ['orders-read']);
  }
});

// Membership on a scheme without a principal is reported once as contract.auth-structured; further fixtures break
// the value, the tenant scope, the tenant source and capability.required once each.
// @evidence membership-admission # membership on the service scheme is reported once as contract.auth-structured
// @evidence membership-admission # tenant membership on a contract not scoped to the request is reported once as auth.membership
// @evidence membership-admission # tenant membership with no tenant source is reported once as auth.membership
// @evidence membership-admission # an admission with neither requires nor membership is reported once as capability.required
for (const [title, code, mutate] of MEMBERSHIP_FIXTURES) {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    test(`${title} is reported once as ${code} (${generation})`, () => {
      const r = analyzeSpec(spec(mutate, { generation }));
      assert.deepEqual(codes(errors(r)), [code], show(r));
      assert.ok(errors(r)[0].loc && errors(r)[0].loc.line > 1);
    });
  }
}

test('every membership code is documented', () => {
  for (const code of ['auth.membership']) assert.ok(doc.includes(`\`${code}\``), `code ${code} is documented`);
});
