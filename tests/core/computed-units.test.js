// Computed resource units (docs/fidelity.md, "Computed resource units"): `units` of a `use`, `acquire` or
// `release` is a literal integer or {expr}, an expression over the effect's scope evaluated when the effect
// runs. Its value must be a whole number in [1, 2^32); a computed request its class can never grant is
// refused at run time (reason `never`), not statically. Both semantics run it: the behaviour calculus
// (`Core.Behav.Effect.request`/`.release` with a units expression, `unitsOfE`) and the legacy interpreter.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parseSpec } from '../../src/core/parse.js';
import { validateModel } from '../../src/core/validate.js';
import { initEngine, runEngineText, runScenario } from '../../src/core/engine.js';

/**
 * A timed (version-2) input: two jobs each acquire `base + event.bytes / 2` units of a heap when they
 * start, hold them for 50 us (a timer) and release the same count. Job 0 starts at 0 with 40 bytes (30
 * units), job 1 at 10 with 100 bytes (60 units). With `aside`, a behaviour that nothing addresses holds an
 * option-typed variable, which the calculus does not cover, so the input runs on the legacy interpreter.
 * @param {{acquire?: any, release?: any, limit?: number|null, aside?: boolean}} [o]
 */
function input(o = {}) {
  const units = { expr: 'base + event.bytes / 2' };
  const { acquire = units, release = units, limit = null, aside = false } = o;
  return {
    format: 'exegra-sim-input', version: 2,
    time: { unit: 'us', perSecond: 1000000 },
    events: [{ id: 'start' }, { id: 'granted' }, { id: 'refused' }, { id: 'finish' }],
    behaviors: [{
      id: 'job', initial: 'idle', states: ['idle', 'holding'], variables: [{ name: 'base', initial: 10 }],
      instances: { count: 2 },
      transitions: [
        { id: 'ask', from: 'idle', to: 'idle', on: 'start', guard: null, faultOnly: false, effects: [
          { acquire: 'heap', units: acquire, then: 'granted', refused: 'refused', payload: { bytes: 'event.bytes' } }] },
        { id: 'got', from: 'idle', to: 'holding', on: 'granted', guard: null, faultOnly: false, effects: [
          { timer: 'hold', after: 50, emit: 'finish', payload: { bytes: 'event.bytes' } }] },
        { id: 'done', from: 'holding', to: 'idle', on: 'finish', guard: null, faultOnly: false, effects: [
          { release: 'heap', units: release }] },
      ],
    }, ...(aside ? [{ id: 'aside', initial: 'idle', states: ['idle'], variables: [{ name: 'o', initial: null }], types: { o: 'option' }, transitions: [] }] : [])],
    faults: [], routes: [],
    resources: [{ id: 'heap', kind: 'memory', capacity: 100, discipline: 'fifo', queueBound: null, overflow: 'refuse', demandFactor: null,
      classes: [{ id: 'default', priority: 0, reserved: 0, limit, queueBound: null, maxWait: null }] }],
    metrics: {},
    scenario: { id: 'sc', faults: [], stepLimit: 100, seed: '1', horizon: 1000,
      steps: [40, 100].map((bytes, i) => ({ at: i * 10, event: 'start', payload: { bytes }, target: { behavior: 'job', instance: i } })) },
  };
}

/** @param {any} i @returns {any} */
function run(i) {
  initEngine();
  return JSON.parse(runEngineText(JSON.stringify(i)));
}

/** The heap's resource records as `action:units@time` (units for releases, the reason for refusals). @param {any} trace */
function heap(trace) {
  return trace.steps.flatMap((/** @type {any} */ st) => (st.resources ?? []).filter((/** @type {any} */ r) => r.resource === 'heap')
    .map((/** @type {any} */ r) => `${r.action}${r.units !== undefined ? `:${r.units}` : ''}${r.reason ? `:${r.reason}` : ''}@${st.time}`));
}

/** The trace without the machine of `aside` (present only in the legacy-forced input) and the legacy marker. @param {any} trace */
function withoutAside(trace) {
  return JSON.parse(JSON.stringify(trace, (k, v) => (k === 'aside#0' || k === 'aside' || k === 'semantics' ? undefined : v)));
}

// The units are computed when the effect runs: 30 and 60 units held, 90 at most, released by computed counts;
// the calculus and the legacy interpreter give the same trace.
// @evidence computed-resource-units
test('computed units: acquire and release evaluate their expression, on the calculus and the legacy interpreter alike', () => {
  const trace = run(input());
  assert.equal(trace.outcome, 'quiescent');
  assert.equal(trace.semantics, undefined, 'the input runs in the behaviour calculus');
  assert.deepEqual(heap(trace), ['enqueued@0', 'granted@0', 'enqueued@10', 'granted@10', 'released:30@50', 'released:60@60']);
  const held = trace.steps.map((/** @type {any} */ st) => (st.config.resources.heap.held ?? []).map((/** @type {any} */ h) => h.units));
  assert.deepEqual(held[2], [30, 60], 'after both grants job 0 holds 30 units and job 1 holds 60');
  assert.equal(trace.metrics.resources.heap.utilisation.max, 90, 'the utilisation metric reports the most units held');
  assert.equal(trace.metrics.resources.heap.utilisation.busy, 30 * 50 + 60 * 50, 'busy is the integral of the units held');
  const legacy = run(input({ aside: true }));
  assert.equal(legacy.semantics, 'legacy', 'the option-typed variable puts the input outside the calculus');
  assert.deepEqual(withoutAside(legacy), withoutAside(trace));
});

// A value that is not a whole number in [1, 2^32) fails the step, on either path, with the value written as
// a computed timer delay's is.
test('computed units outside [1, 2^32) fail the step with the value', () => {
  const cases = [['base - 10', '0'], ['base - 20', '-10'], ['event.bytes / 3', '13.333333333333334'],
    ['event.bytes * 100000000 + 300000000', '4300000000'], ['event.bytes > 3', 'boolean']];
  for (const [expr, got] of cases) {
    for (const aside of [false, true]) {
      const trace = run(input({ acquire: { expr }, aside }));
      assert.equal(trace.outcome, 'error', `${expr} (${aside ? 'legacy' : 'calculus'})`);
      assert.equal(trace.steps.at(-1).error.message, `Effect units of "heap" evaluated to ${got}, not a whole number in [1, 2^32).`, expr);
    }
  }
  // A release computes its units too.
  const rel = run(input({ release: { expr: 'base - 10' } }));
  assert.equal(rel.steps.at(-1).error.message, 'Effect units of "heap" evaluated to 0, not a whole number in [1, 2^32).');
});

// A computed request larger than its class can ever grant is not refused statically: it is refused when it is
// made (reason `never`, its `refused` event answered with waited 0), on both paths alike. A literal one stays a
// static refusal.
test('a computed request above the class limit is refused at run time, a literal one statically', () => {
  for (const aside of [false, true]) {
    const trace = run(input({ limit: 50, aside }));
    assert.equal(trace.outcome, 'quiescent');
    assert.deepEqual(heap(trace), ['enqueued@0', 'granted@0', 'refused:never@10', 'released:30@50']);
    const answer = trace.steps.find((/** @type {any} */ st) => st.event?.id === 'refused');
    assert.deepEqual(answer.event.payload, { bytes: 100, resource: 'heap', class: 'default', waited: 0, reason: 'never' });
    assert.equal(trace.metrics.resources.heap.utilisation.max, 30);
  }
  assert.deepEqual(withoutAside(run(input({ limit: 50, aside: true }))), withoutAside(run(input({ limit: 50 }))));
  initEngine();
  assert.throws(() => runEngineText(JSON.stringify(input({ limit: 50, acquire: 70, release: 70 }))), /Class "default" of "heap" can never grant 70 units\./);
  assert.throws(() => runEngineText(JSON.stringify(input({ acquire: { exp: 'base' } }))), /units" must be an integer in \[1, 4294967295\] or an object with "expr"/);
});

/**
 * A specification whose worker acquires `units` of a heap per request and releases them.
 * @param {any} units @param {any} [releaseUnits]
 */
function spec(units, releaseUnits = units) {
  return JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' },
    components: [{ id: 'w', name: 'W', category: 'computational' }],
    events: [
      { id: 'job', name: 'Job', payload: [{ name: 'bytes', type: 'number' }, { name: 'tag', type: 'string' }] },
      { id: 'heap-granted', name: 'Granted', payload: [{ name: 'bytes', type: 'number' }] },
      { id: 'job-done', name: 'Done', payload: [{ name: 'bytes', type: 'number' }] },
    ],
    resources: [{ id: 'heap', name: 'Heap', kind: 'memory', capacity: 1000 }],
    behaviors: [{
      id: 'worker', name: 'Worker', subject: 'w', initial: 'idle',
      variables: [{ name: 'base', type: 'number', initial: 10 }, { name: 'label', type: 'string', initial: 'x' }],
      states: [{ id: 'idle', name: 'Idle' }, { id: 'busy', name: 'Busy' }],
      transitions: [
        { id: 'worker-ask', from: 'idle', to: 'idle', on: 'job', effects: [{ acquire: 'heap', units, then: 'heap-granted', payload: { bytes: 'event.bytes' } }] },
        { id: 'worker-got', from: 'idle', to: 'busy', on: 'heap-granted', effects: [{ timer: 'work', after: 5, emit: 'job-done', payload: { bytes: 'event.bytes' } }] },
        { id: 'worker-done', from: 'busy', to: 'idle', on: 'job-done', effects: [{ release: 'heap', units: releaseUnits }] },
      ],
    }],
    scenarios: [{ id: 'sc', name: 'Sc', behaviors: ['worker'], timeUnit: 'us', steps: [{ at: 0, event: 'job', payload: { bytes: 64, tag: 'a' } }] }],
  });
}
/** @param {string} text */
const errors = (text) => validateModel(/** @type {any} */ (parseSpec(text).model)).filter((d) => d.severity === 'error').map((d) => `${d.code}: ${d.message}`);

// In a specification: {expr} validates when it parses, reads only what is in scope and is a number; the lowering
// passes it to the engine unchanged, which evaluates it.
test('specification: computed units validate like a computed delay and reach the engine unchanged', () => {
  const units = { expr: 'base + event.bytes / 4' };
  assert.deepEqual(errors(spec(units)), []);
  initEngine();
  const model = /** @type {any} */ (parseSpec(spec(units)).model);
  const trace = runScenario(model, 'sc');
  assert.equal(trace.outcome, 'quiescent');
  assert.equal(trace.semantics, undefined);
  assert.deepEqual(heap(trace).filter((/** @type {string} */ a) => a.startsWith('released')), ['released:26@5']);
  const codes = (/** @type {any} */ u) => errors(spec(u, 4)).map((e) => e.split(':')[0]);
  assert.deepEqual(codes({ expr: 'base +' }), ['expr.syntax']);
  assert.deepEqual(codes({ expr: 'nope * 2' }), ['expr.reference']);
  assert.deepEqual(codes({ expr: 'event.size' }), ['expr.reference']);
  assert.deepEqual(codes({ expr: 'label' }), ['effect.units']);
  assert.deepEqual(codes({ expr: 'event.tag' }), ['effect.units']);
  assert.deepEqual(codes({ expr: 'base', unit: 'B' }), ['effect.units']);
  assert.deepEqual(codes({ expr: 3 }), ['effect.units']);
  assert.deepEqual(codes(0), ['effect.units']);
  assert.deepEqual(codes(1.5), ['effect.units']);
  assert.deepEqual(codes(4), []);
});
