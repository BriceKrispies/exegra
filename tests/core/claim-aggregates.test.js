// Aggregates over instances in claim expressions (`<b>.count.<s>`, `<b>.sum|min|max.<v>`,
// `<b>.instances.count`): validated, and decided the same way by the trace check (claims) and the
// explorer (prove, `engine.explore` of formal/Exegra/ProveB.lean), both through ClaimAgg.aggregate.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parseSpec } from '../../src/core/parse.js';
import { validateModel } from '../../src/core/validate.js';
import { initEngine, runScenario } from '../../src/core/engine.js';
import { checkTrace } from '../../src/core/claims.js';
import { proofPlan, exploreRequest } from '../../src/core/proof-export.js';
import { call as leanCall } from '../../src/core/lean.js';

/** @param {Record<string, string>} invariants claim id to expression */
function spec(invariants) {
  return JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' },
    components: [{ id: 'c', name: 'C', category: 'computational' }],
    events: [{ id: 'job', name: 'Job', payload: [{ name: 'n', type: 'number' }] }, { id: 'nothing', name: 'Nothing', payload: [{ name: 'k', type: 'string' }] }],
    behaviors: [
      { id: 'worker', name: 'Worker', subject: 'c', initial: 'idle', instances: { count: 2 },
        variables: [{ name: 'load', type: 'number', initial: 0 }], states: [{ id: 'idle', name: 'Idle' }, { id: 'busy', name: 'Busy' }],
        transitions: [{ id: 'worker-take', from: 'idle', to: 'busy', on: 'job', effects: [{ set: 'load', to: 'event.n' }] }] },
      { id: 'pool', name: 'Pool', subject: 'c', initial: 'p', instances: { key: 'k', max: 2 },
        variables: [{ name: 'n', type: 'number', initial: 1 }], states: [{ id: 'p', name: 'P' }],
        transitions: [{ id: 'pool-noop', from: 'p', to: 'p', on: 'nothing', effects: [] }] },
      { id: 'single', name: 'Single', subject: 'c', initial: 'one', variables: [{ name: 'v', type: 'number', initial: 0 }], states: [{ id: 'one', name: 'One' }], transitions: [] },
    ],
    scenarios: [{ id: 'sc', name: 'Two jobs', behaviors: ['worker', 'pool', 'single'], maxSteps: 10,
      steps: [{ at: 0, event: 'job', target: { behavior: 'worker', instance: 0 }, payload: { n: 3 } }, { at: 1, event: 'job', target: { behavior: 'worker', instance: 1 }, payload: { n: 5 } }] }],
    claims: Object.entries(invariants).map(([id, expr]) => ({ id, kind: 'invariant', statement: id, evaluate: { method: 'state-invariant', scenarios: ['sc'], expr } })),
  });
}

/** @param {string} text */
const model = (text) => /** @type {any} */ (parseSpec(text).model);
/** @param {string} text */
const refErrors = (text) => validateModel(model(text)).filter((d) => d.code === 'expr.reference').map((d) => d.message);

const CLAIMS = {
  'agg-holds': 'worker.count.busy <= 2 && worker.sum.load <= 8 && worker.instances.count == 2 && worker.min.load >= 0',
  'agg-max-violated': 'worker.max.load < 5',
  'agg-empty-keyed': 'pool.instances.count == 0 && pool.min.n == null && pool.sum.n == 0',
};

// @evidence claim-expressions-read-aggregates
test('aggregates in claim expressions validate - a wrong state or variable or single-instance behavior is refused', () => {
  assert.deepEqual(refErrors(spec(CLAIMS)), []);
  const bad = refErrors(spec({ 'bad-a': 'worker.count.sleeping == 0', 'bad-b': 'worker.max.nope == 0', 'bad-c': 'single.sum.v == 0', 'bad-d': 'worker.max.load.x == 0' }));
  assert.equal(bad.length, 4, bad.join('\n'));
  assert.match(bad.join('\n'), /no state "sleeping"/);
  assert.match(bad.join('\n'), /no variable "nope"/);
  assert.match(bad.join('\n'), /behavior "single" has one instance/);
  assert.match(bad.join('\n'), /too deeply qualified/);
});

// @evidence claim-expressions-read-aggregates
test('the trace check and the explorer decide aggregate claims alike', () => {
  initEngine();
  const m = model(spec(CLAIMS));
  const trace = runScenario(m, 'sc');
  assert.equal(trace.outcome, 'quiescent');
  const byTrace = Object.fromEntries(checkTrace(m, trace).map((c) => [c.claimId, c.holds]));
  assert.deepEqual(byTrace, { 'agg-holds': true, 'agg-max-violated': false, 'agg-empty-keyed': true });
  const plan = proofPlan(m, 'sc');
  const r = leanCall('engine.explore', JSON.parse(exploreRequest(plan)));
  assert.ok(r.ok, r.ok ? '' : r.error);
  const byProve = Object.fromEntries(r.value.results.map((/** @type {any} */ x) => [x.id, x.verdict]));
  assert.deepEqual(byProve, { 'agg-holds': 'holds', 'agg-max-violated': 'counterexample', 'agg-empty-keyed': 'holds' });
});
