// Plan allowances and meters (src/core/capabilities.js, checkPlanAllowances; EX-9): every plan states every
// metered quantity, an allowance is a limit or unlimited with a window for a rate, and a quota may take its limit
// from the tenant's plan by naming a rate meter, counted per tenant, principal, session or source address.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { analyzeSpec } from '../../src/core/analyze.js';

/** A small specification with two meters, two plans and two quotas. @param {(d: any) => void} [mutate] */
function spec(mutate = () => {}) {
  const d = {
    exegra: '0.1',
    system: { id: 'site', name: 'Site' },
    components: [{ id: 'gw', name: 'Gateway', category: 'computational' }],
    contracts: [{ id: 'call', name: 'Call', exposure: 'internal' }],
    meters: [
      { id: 'requests', name: 'Requests', kind: 'rate', unit: 'requests' },
      { id: 'connections', name: 'Open connections', kind: 'level', unit: 'connections' },
    ],
    plans: [
      { id: 'starter', name: 'Starter', capabilities: [], allowances: [
        { meter: 'requests', limit: 100, window: '1 s' },
        { meter: 'connections', limit: 50 },
      ] },
      { id: 'enterprise', name: 'Enterprise', capabilities: [], allowances: [
        { meter: 'requests', limit: 2000, window: '1 s' },
        { meter: 'connections', unlimited: true },
      ] },
    ],
    quotas: [
      { id: 'q-session-requests', scope: 'session', contract: 'call', meter: 'requests', onExceed: 'throttle', heldBy: 'gw' },
      { id: 'q-fixed', scope: 'source-address', contract: 'call', limit: 10, window: '1 min', onExceed: 'throttle', heldBy: 'gw' },
    ],
  };
  mutate(d);
  return JSON.stringify(d);
}

/** The error codes of a specification. @param {string} text */
const errors = (text) => analyzeSpec(text).diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);

const plan = (/** @type {any} */ d, /** @type {string} */ id) => d.plans.find((/** @type {any} */ p) => p.id === id);

// The base specification passes: two plans that state both meters, a quota per session that reads its limit from the plan, and a fixed quota.
// @evidence plan-allowances-checked
test('plans that state every meter and a quota that reads its plan pass', () => {
  assert.deepEqual(errors(spec()), []);
});

/** Each rule with a negative fixture that breaks exactly it once. @type {[string, string, (d: any) => void][]} */
const FIXTURES = [
  ['a plan without an allowance for a meter', 'plan.meter-missing', (d) => { plan(d, 'starter').allowances.pop(); }],
  ['a plan without allowances', 'plan.meter-missing', (d) => { delete plan(d, 'enterprise').allowances; }],
  ['a meter stated twice', 'plan.allowance-duplicate', (d) => { plan(d, 'starter').allowances.push({ meter: 'connections', limit: 5 }); }],
  ['an allowance with neither limit nor unlimited', 'plan.allowance-limit', (d) => { delete plan(d, 'starter').allowances[1].limit; }],
  ['an allowance with both', 'plan.allowance-limit', (d) => { plan(d, 'starter').allowances[1].unlimited = true; }],
  ['a negative limit', 'plan.allowance-limit', (d) => { plan(d, 'starter').allowances[1].limit = -1; }],
  ['a rate without a window', 'plan.allowance-window', (d) => { delete plan(d, 'starter').allowances[0].window; }],
  ['a window that is not a duration', 'plan.allowance-window', (d) => { plan(d, 'starter').allowances[0].window = 'daily'; }],
  ['a level with a window', 'plan.allowance-window', (d) => { plan(d, 'starter').allowances[1].window = '1 d'; }],
  ['a quota naming a meter and stating a limit', 'quota.meter', (d) => { d.quotas[0].limit = 5; }],
  ['a quota naming a level meter', 'quota.meter', (d) => { d.quotas[0].meter = 'connections'; }],
  ['a quota with neither a meter nor a window', 'quota.limit-missing', (d) => { delete d.quotas[1].window; }],
];

for (const [name, code, mutate] of FIXTURES) {
  // Each allowance rule refuses its negative fixture with its own code, once.
  // @evidence plan-allowances-checked # refused: a plan without an allowance for a meter
  test(`refused: ${name}`, () => {
    assert.deepEqual(errors(spec(mutate)), [code]);
  });
}

// With no meter declared, plans need no allowances, so a specification without meters is unchanged.
// @evidence plan-allowances-checked
test('a specification without meters needs no allowances', () => {
  assert.deepEqual(errors(spec((d) => { delete d.meters; for (const p of d.plans) delete p.allowances; d.quotas = [d.quotas[1]]; })), []);
});
