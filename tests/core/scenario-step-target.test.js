// Scenario steps aimed at one instance (target) and broadcast steps that reach no keyed instance
// (src/core/validate.js, scenarios).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parseSpec } from '../../src/core/parse.js';
import { validateModel } from '../../src/core/validate.js';

/** @param {any[]} steps @param {any} [extra] */
function spec(steps, extra = {}) {
  return JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' },
    components: [{ id: 'c', name: 'C', category: 'computational' }],
    events: [{ id: 'go', name: 'Go', payload: [{ name: 'k', type: 'string', optional: true }] }],
    behaviors: [
      { id: 'counted', name: 'Counted', subject: 'c', initial: 'a', instances: { count: 2 }, variables: [{ name: 'n', type: 'number', initial: 0 }], states: [{ id: 'a', name: 'A' }],
        transitions: [{ id: 'counted-go', from: 'a', to: 'a', on: 'go', effects: [{ set: 'n', to: 'n + 1' }] }] },
      { id: 'keyed', name: 'Keyed', subject: 'c', initial: 'k1', instances: { key: 'k', max: 4 }, variables: [{ name: 'n', type: 'number', initial: 0 }], states: [{ id: 'k1', name: 'K' }],
        transitions: [{ id: 'keyed-go', from: 'k1', to: 'k1', on: 'go', effects: [{ set: 'n', to: 'n + 1' }] }] },
    ],
    scenarios: [{ id: 'sc', name: 'Sc', behaviors: ['counted', 'keyed'], steps, ...extra }],
  });
}
/** @param {string} text */
const codes = (text) => {
  const { model } = parseSpec(text);
  return validateModel(/** @type {any} */ (model)).map((d) => `${d.severity}:${d.code}`).filter((c) => c.includes('scenario.step'));
};

// A step may name its instance; a bad behavior, index or key kind is refused.
// @evidence scenario-steps-target-instances
test('a step target names a running behavior and an instance it has', () => {
  assert.deepEqual(codes(spec([{ at: 0, event: 'go', target: { behavior: 'counted', instance: 1 }, payload: { k: 'x' } }], { routes: [{ event: 'go', behavior: 'keyed', by: 'key', field: 'k' }] })), []);
  assert.deepEqual(codes(spec([{ at: 0, event: 'go', target: { behavior: 'counted', instance: 2 } }], { routes: [{ event: 'go', behavior: 'keyed', by: 'key', field: 'k' }] })), ['error:scenario.step-target']);
  assert.deepEqual(codes(spec([{ at: 0, event: 'go', target: { behavior: 'keyed', instance: 'k-1' } }])), []);
  assert.deepEqual(codes(spec([{ at: 0, event: 'go', target: { behavior: 'keyed', instance: { a: 1 } } }])), ['error:scenario.step-target']);
  assert.deepEqual(codes(spec([{ at: 0, event: 'go', target: { behavior: 'nobody', instance: 0 } }])), ['error:scenario.step-target']);
});

// A broadcast step to a keyed behavior with no route and no population reaches no instance: a warning.
// @evidence scenario-steps-target-instances
test('a broadcast step that reaches no keyed instance is a warning', () => {
  assert.deepEqual(codes(spec([{ at: 0, event: 'go', payload: { k: 'x' } }])), ['warning:scenario.step-reaches-no-instance']);
  assert.deepEqual(codes(spec([{ at: 0, event: 'go', payload: { k: 'x' } }], { routes: [{ event: 'go', behavior: 'keyed', by: 'key', field: 'k' }] })), []);
});

// A targeted step reaches its one instance; the others are untouched.
// @evidence scenario-steps-target-instances
test('a targeted step is delivered to its instance only', async () => {
  const { initEngine, runScenario } = await import('../../src/core/engine.js');
  initEngine();
  const { model } = parseSpec(spec([{ at: 0, event: 'go', target: { behavior: 'counted', instance: 1 } }], { behaviors: ['counted'] }));
  const trace = runScenario(/** @type {any} */ (model), 'sc');
  assert.equal(trace.outcome, 'quiescent');
  assert.deepEqual(trace.final.machines['counted#0'].vars, { n: 0 });
  assert.deepEqual(trace.final.machines['counted#1'].vars, { n: 1 });
});
