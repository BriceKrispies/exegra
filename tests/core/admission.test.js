import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { readinessGaps } from '../../src/core/readiness.js';
import { requiredCapabilities } from '../../src/core/capabilities.js';
import { boundSurfaces } from '../../src/core/operation-declaration.js';
import { spec, get, MEMBERSHIP_FIXTURES, OPERATION_FIXTURES_38 } from '../fixtures/relational-storage/fixtures.js';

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

// A token-only public write with no principal, a tenant from the session with a row read policy, a tenant looked
// up from another input, acting for another principal and a platform operation on one tenant admitted by either of
// two service capabilities validate and are ready.
// @evidence operation-authorization
test('operations with explicit tenant sources surfaces row access and acting for validate and are ready', () => {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    const r = analyzeSpec(spec(undefined, { generation }));
    assert.deepEqual(codes(errors(r)), [], show(r));
    assert.deepEqual(readinessGaps(/** @type {any} */ (r.model)), []);
  }
  const model = /** @type {any} */ (analyzeSpec(spec()).model);
  assert.deepEqual(requiredCapabilities(model.entities.get('accept-invitation')), []);
  assert.deepEqual(requiredCapabilities(model.entities.get('suspend-tenant')).sort(), ['tenants-admin', 'tenants-suspend']);
  assert.deepEqual([...boundSurfaces(model.entities.get('list-order-lines'))].sort(), ['http', 'tool']);
});

// A paired contract whose tool is not bound yet is a warning while the pairing is transitional, and an error once
// it is not.
// @evidence operation-authorization
test('a transitional pairing with a surface still unbound is a warning', () => {
  const unbound = (/** @type {any} */ d) => { delete get(d.contracts, 'list-order-lines').binding.tool; };
  const r = analyzeSpec(spec((d) => { unbound(d); get(d.contracts, 'list-order-lines').surfaces.transitional = true; }));
  assert.deepEqual(codes(errors(r)), [], show(r));
  assert.deepEqual(codes(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'warning')), ['contract.surfaces-transitional']);
  assert.deepEqual(codes(errors(analyzeSpec(spec(unbound)))), ['contract.surfaces']);
});

// Membership none on a session is reported once as contract.auth-structured; further fixtures break the token
// input, the tenant source, the surfaces, the row access and acting for once each.
// @evidence operation-authorization # a token input that is not an input is reported once as auth.token-input
// @evidence operation-authorization # a tenant from the session with an anonymous admission is reported once as contract.tenant-from
// @evidence operation-authorization # a tenant looked up by an input of another type is reported once as contract.tenant-from
// @evidence operation-authorization # surfaces listing a tool that is not bound is reported once as contract.surfaces
// @evidence operation-authorization # row access without the parameter its kind declares is reported once as contract.row-access
// @evidence operation-authorization # acting for a principal named by no input is reported once as contract.acts-for
for (const [title, code, mutate] of OPERATION_FIXTURES_38) {
  for (const generation of /** @type {const} */ (['typescript', 'rust'])) {
    test(`${title} is reported once as ${code} (${generation})`, () => {
      const r = analyzeSpec(spec(mutate, { generation }));
      assert.deepEqual(codes(errors(r)), [code], show(r));
      assert.ok(errors(r)[0].loc && errors(r)[0].loc.line > 1);
    });
  }
}

test('every admission and authorization code of EX-38 is documented', () => {
  for (const code of ['auth.membership', 'auth.token-input', 'contract.tenant-from', 'contract.surfaces', 'contract.surfaces-transitional', 'contract.row-access', 'contract.acts-for']) assert.ok(doc.includes(`\`${code}\``), `code ${code} is documented`);
});
