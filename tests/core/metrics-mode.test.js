// A run in metrics mode measures what the same run with a full trace measures (formal/Exegra/V2/Interp.lean,
// keepRec: a metrics run keeps only the time and resources of each step's configuration).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parseSpec } from '../../src/core/parse.js';
import { initEngine, runScenario } from '../../src/core/engine.js';

const scenario = (/** @type {string} */ id, /** @type {string} */ output) => ({
  id, name: id, behaviors: ['client', 'server'], workloads: ['users'], timeUnit: 'ms', seed: '5', horizon: '2 s', stopAt: '3 s',
  maxSteps: 100000, output, routes: [{ event: 'reply', behavior: 'client', by: 'key', field: 'client' }], steps: [],
});

const SPEC = JSON.stringify({
  exegra: '0.1', system: { id: 's', name: 'S' },
  components: [{ id: 'c', name: 'C', category: 'computational' }],
  events: [
    { id: 'begin', name: 'Begin', payload: [{ name: 'client', type: 'string' }] }, { id: 'next', name: 'Next' },
    { id: 'call', name: 'Call', payload: [{ name: 'client', type: 'string' }] }, { id: 'done', name: 'Done', payload: [{ name: 'client', type: 'string' }] },
    { id: 'reply', name: 'Reply', payload: [{ name: 'client', type: 'string' }] },
  ],
  resources: [{ id: 'pool', kind: 'threads', capacity: 1, discipline: 'fifo' }],
  behaviors: [
    { id: 'client', name: 'Client', subject: 'c', initial: 'idle', instances: { key: 'client', max: 20 },
      variables: [{ name: 'me', type: 'string', initial: '' }], states: [{ id: 'idle', name: 'Idle' }, { id: 'waiting', name: 'Waiting' }, { id: 'thinking', name: 'Thinking' }],
      transitions: [
        { id: 'client-begin', from: 'idle', to: 'waiting', on: 'begin', effects: [{ set: 'me', to: 'event.client' }, { emit: 'call', payload: { client: 'event.client' } }] },
        { id: 'client-reply', from: 'waiting', to: 'thinking', on: 'reply', effects: [{ timer: 'think', after: { exponential: { mean: '50 ms' } }, emit: 'next' }] },
        { id: 'client-next', from: 'thinking', to: 'waiting', on: 'next', effects: [{ emit: 'call', payload: { client: 'me' } }] },
      ] },
    { id: 'server', name: 'Server', subject: 'c', initial: 'up', states: [{ id: 'up', name: 'Up' }],
      transitions: [
        { id: 'server-call', from: 'up', to: 'up', on: 'call', effects: [{ use: 'pool', demand: { exponential: { mean: '5 ms' } }, then: 'done', payload: { client: 'event.client' } }] },
        { id: 'server-done', from: 'up', to: 'up', on: 'done', effects: [{ emit: 'reply', payload: { client: 'event.client' } }] },
      ] },
  ],
  workloads: [{ id: 'users', kind: 'population', behavior: 'client', count: 20, start: { event: 'begin', at: { uniform: { lo: '0 s', hi: '100 ms' } } }, legitimate: true }],
  requestClasses: [{ id: 'attempt', start: { event: 'call' }, key: 'client', ends: [{ event: 'reply', outcome: 'ok' }] }],
  scenarios: [scenario('full', 'trace'), scenario('lean', 'metrics')],
});

// @evidence metrics-runs-keep-resources-only
test('a metrics run measures what the same run with a full trace measures', () => {
  initEngine();
  const model = /** @type {any} */ (parseSpec(SPEC).model);
  const full = runScenario(model, 'full');
  const lean = runScenario(model, 'lean');
  assert.ok(full.stepsTaken > 500, `a run long enough to matter (${full.stepsTaken} steps)`);
  assert.equal(lean.stepsTaken, full.stepsTaken);
  assert.equal(lean.outcome, full.outcome);
  assert.equal(lean.steps, undefined);
  assert.ok(full.metrics.resources.pool.utilisation.busy > 0);
  assert.deepEqual(lean.metrics, full.metrics);
  assert.deepEqual(lean.final, { ...full.final });
});
