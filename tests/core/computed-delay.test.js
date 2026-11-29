// Computed timer delays ({expr, unit}) and strings joined with numbers, in a specification: the
// simulator evaluates the delay when the timer is set (docs/model-and-format.md, "Timer delays read at
// run time"; docs/simulation.md, "Expressions").
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parseSpec } from '../../src/core/parse.js';
import { validateModel } from '../../src/core/validate.js';
import { initEngine, runScenario } from '../../src/core/engine.js';

/** A client that retries with a doubling backoff and names each attempt `c<instance>#<attempt>`.
 * @param {any} after the retry timer's delay @param {any} [extra] behavior fields */
function spec(after, extra = {}) {
  return JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' },
    components: [{ id: 'c', name: 'C', category: 'computational' }],
    events: [{ id: 'go', name: 'Go' }, { id: 'expired', name: 'Expired' }],
    behaviors: [{
      id: 'client', name: 'Client', subject: 'c', initial: 'idle', instances: { count: 1 }, ...extra,
      variables: [{ name: 'attempts', type: 'number', initial: 0 }, { name: 'backoff', type: 'number', initial: 100 }, { name: 'rid', type: 'string', initial: '' }],
      states: [{ id: 'idle', name: 'Idle' }, { id: 'waiting', name: 'Waiting' }],
      transitions: [
        { id: 'client-go', from: 'idle', to: 'waiting', on: 'go', effects: [
          { set: 'attempts', to: 'attempts + 1' }, { set: 'rid', to: "'c' + instance + '#' + attempts" },
          { timer: 'retry', after, emit: 'expired' }] },
        { id: 'client-retry', from: 'waiting', to: 'waiting', on: 'expired', guard: 'attempts < 4', effects: [
          { set: 'attempts', to: 'attempts + 1' }, { set: 'backoff', to: 'backoff * 2' }, { set: 'rid', to: "'c' + instance + '#' + attempts" },
          { timer: 'retry', after, emit: 'expired' }] },
      ],
    }],
    scenarios: [{ id: 'sc', name: 'Sc', behaviors: ['client'], timeUnit: 'us', steps: [{ at: 0, event: 'go' }] }],
  });
}
/** @param {string} text */
const errors = (text) => validateModel(/** @type {any} */ (parseSpec(text).model)).filter((d) => d.severity === 'error').map((d) => `${d.code}: ${d.message}`);

// The delay is the expression's value in its unit, evaluated when the timer is set: 100, 200 and 400 ms.
// @evidence timer-delays-computed-in-simulation
test('a computed delay doubles the backoff between retries in base units', () => {
  const text = spec({ expr: 'backoff', unit: 'ms' });
  assert.deepEqual(errors(text), []);
  initEngine();
  const trace = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
  assert.equal(trace.outcome, 'quiescent');
  const fired = trace.steps.filter((/** @type {any} */ st) => st.event?.id === 'expired').map((/** @type {any} */ st) => st.time);
  assert.deepEqual(fired, [100000, 300000, 700000, 1500000]);
  assert.deepEqual(trace.final.machines['client#0'].vars, { attempts: 4, backoff: 800, rid: 'c0#4' });
});

// A delay that is not a whole number of at least 0 ends the step with an error that names the timer.
// @evidence timer-delays-computed-in-simulation
test('a computed delay that is not a whole number of at least 0 is an error of the step', () => {
  initEngine();
  for (const [expr, got] of [['backoff / 3', '33.333333333333336'], ['0 - backoff', '-100'], ["'soon'", 'string']]) {
    const trace = runScenario(/** @type {any} */ (parseSpec(spec({ expr, unit: 'ms' })).model), 'sc');
    assert.equal(trace.outcome, 'error', expr);
    assert.match(JSON.stringify(trace.steps.at(-1).error), new RegExp(`Delay of timer \\\\"retry\\\\" must be a whole number of at least 0, got ${got.replace('.', '\\.')}`), expr);
  }
});

// {expr, unit} is allowed on any machine; {expr} alone needs a unit; simulate stays implementation-level.
// @evidence timer-delays-computed-in-simulation
test('validation: a computed delay needs a unit, and simulate stays on implementation-level machines', () => {
  assert.deepEqual(errors(spec({ expr: 'backoff' })).map((e) => e.split(':')[0]), ['effect.after', 'effect.after']);
  assert.deepEqual(errors(spec({ expr: 'backoff', unit: 'weeks' })).map((e) => e.split(':')[0]), ['effect.after', 'effect.after']);
  assert.ok(errors(spec({ expr: 'backoff', simulate: 1000 })).some((e) => e.startsWith('effect.after') && e.includes('implementation-level')));
  assert.ok(errors(spec({ expr: 'rid', unit: 'ms' })).some((e) => e.includes('a delay is a number')));
});

// A string joined with a number runs in the behaviour calculus (no legacy marker) and writes the number as JavaScript does.
// @evidence strings-join-numbers
test('a string joined with a number gives the request id in the calculus', () => {
  initEngine();
  const trace = runScenario(/** @type {any} */ (parseSpec(spec(250)).model), 'sc');
  assert.equal(trace.semantics, undefined, 'the run is in the behaviour calculus');
  assert.deepEqual(trace.final.machines['client#0'].vars.rid, 'c0#4');
});
