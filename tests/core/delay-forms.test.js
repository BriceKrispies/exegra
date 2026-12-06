// One schema for delays and distributions: every form validate accepts lowers (engineInput) and runs
// (simulate), and every form it refuses is refused with a message naming the forms; a scenario without
// a seed whose delays draw is refused by validate as simulate refuses it. Also: an emitted `instance`
// field is typed (formal/Exegra/Elab.lean, payloadFieldTy).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parseSpec } from '../../src/core/parse.js';
import { validateModel } from '../../src/core/validate.js';
import { initEngine, runScenario } from '../../src/core/engine.js';

/**
 * A ping/pong pair whose delay sits at `site`: an emit's "after" (untimed or, with instances, timed)
 * or a timer's "after".
 * @param {'emit'|'emit-timed'|'timer'} site @param {unknown} delay @param {boolean} seed
 */
function spec(site, delay, seed) {
  const fx = site === 'timer' ? { timer: 't', after: delay, emit: 'pong' } : { emit: 'pong', after: delay };
  return JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' },
    components: [{ id: 'c', name: 'C', category: 'computational' }],
    events: [{ id: 'ping', name: 'Ping' }, { id: 'pong', name: 'Pong' }],
    behaviors: [{ id: 'b', name: 'B', subject: 'c', initial: 'a', ...(site === 'emit-timed' ? { instances: { count: 1 } } : {}),
      states: [{ id: 'a', name: 'A' }, { id: 'z', name: 'Z' }],
      transitions: [{ id: 'b-ping', from: 'a', to: 'a', on: 'ping', effects: [fx] }, { id: 'b-pong', from: 'a', to: 'z', on: 'pong', effects: [] }] }],
    scenarios: [{ id: 'sc', name: 'Sc', behaviors: ['b'], maxSteps: 10, ...(seed ? { seed: '7' } : {}), steps: [{ at: 0, event: 'ping' }] }],
  });
}

/** @param {string} text */
const errors = (text) => validateModel(/** @type {any} */ (parseSpec(text).model)).filter((d) => d.severity === 'error');

const ACCEPTED = [
  2, '2 ms', '1.5 ms', { kind: 'fixed', value: 2 }, { kind: 'choice', values: [1, 2] }, { kind: 'uniform', lo: 1, hi: 3 },
  { constant: '2 ms' }, { choice: ['1 ms', '2 ms'] }, { uniform: { lo: '1 ms', hi: '2 ms' } }, { exponential: { mean: '1 ms' } },
  { lognormal: { median: '1 ms', p99: '5 ms' } }, { empirical: { samples: ['1 ms', '2 ms'] } },
];
/** Whether a delay form samples (and so needs a seed). @param {any} d */
const draws = (d) => !!d && typeof d === 'object' && (['uniform', 'table'].includes(d.kind) || ['uniform', 'exponential', 'lognormal', 'empirical'].some((k) => k in d));
const REFUSED = [-1, 2.5, 'soon', '2 parsecs', [1, 2], { choice: [] }, { choice: ['x'] }, { kind: 'weird' }, { kind: 'choice', values: [] }, { gamma: { k: 2 } }, true];

// @evidence delay-forms-validate-as-lowered
test('every delay form validate accepts lowers and runs at every site', () => {
  initEngine();
  for (const site of /** @type {const} */ (['emit', 'emit-timed', 'timer'])) {
    for (const delay of ACCEPTED) {
      const text = spec(site, delay, draws(delay));
      const what = `${site} ${JSON.stringify(delay)}`;
      assert.deepEqual(errors(text).map((d) => d.message), [], what);
      const trace = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
      assert.notEqual(trace.outcome, 'error', `${what}: ${JSON.stringify(trace.error ?? trace.steps?.at(-1)?.error)}`);
      assert.equal(trace.final.machines[site === 'emit-timed' ? 'b#0' : 'b'].state, 'z', what);
    }
  }
});

// @evidence delay-forms-validate-as-lowered
test('a delay form the lowering refuses is refused by validate with the forms it takes', () => {
  for (const site of /** @type {const} */ (['emit', 'emit-timed', 'timer'])) {
    for (const delay of REFUSED) {
      const errs = errors(spec(site, delay, true)).filter((d) => d.code === 'effect.after');
      assert.equal(errs.length, 1, `${site} ${JSON.stringify(delay)}`);
    }
  }
  const [e] = errors(spec('emit', { choise: ['1 ms'] }, true));
  assert.match(e.message, /\{choice: \[durations\]\}/);
});

// @evidence delay-forms-validate-as-lowered
test('a drawing delay in a scenario without a seed is refused by validate but a choice is not', () => {
  assert.deepEqual(errors(spec('emit', { uniform: { lo: '1 ms', hi: '2 ms' } }, false)).map((d) => d.code), ['scenario.seed']);
  assert.deepEqual(errors(spec('timer', { kind: 'choice', values: [1, 2] }, false)), []);
});

/** A behavior that emits its own `instance` to a recorder. @param {'count'|'key'} kind */
function instanceSpec(kind) {
  return JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' },
    components: [{ id: 'c', name: 'C', category: 'computational' }],
    events: [{ id: 'go', name: 'Go', payload: [{ name: 'k', type: 'string' }] }, { id: 'who', name: 'Who', payload: [{ name: 'w', type: kind === 'count' ? 'number' : 'string' }] }],
    behaviors: [
      { id: 'src', name: 'Src', subject: 'c', initial: 'a', instances: kind === 'count' ? { count: 2 } : { key: 'k', max: 2 }, states: [{ id: 'a', name: 'A' }],
        transitions: [{ id: 'src-go', from: 'a', to: 'a', on: 'go', effects: [{ emit: 'who', payload: { w: 'instance' } }] }] },
      { id: 'rec', name: 'Rec', subject: 'c', initial: 'r', variables: [{ name: 'last', type: kind === 'count' ? 'number' : 'string', initial: kind === 'count' ? -1 : '' }],
        states: [{ id: 'r', name: 'R' }], transitions: [{ id: 'rec-who', from: 'r', to: 'r', on: 'who', effects: [{ set: 'last', to: 'event.w' }] }] },
    ],
    scenarios: [{ id: 'sc', name: 'Sc', behaviors: ['src', 'rec'], maxSteps: 10,
      ...(kind === 'key' ? { routes: [{ event: 'go', behavior: 'src', by: 'key', field: 'k' }] } : {}),
      steps: [{ at: 0, event: 'go', payload: { k: 'x1' }, ...(kind === 'count' ? { target: { behavior: 'src', instance: 1 } } : {}) }] }],
  });
}

// @evidence emitted-instance-typed
test('a counted or keyed behavior emits its own instance: its index or its key', () => {
  initEngine();
  for (const [kind, want] of /** @type {const} */ ([['count', 1], ['key', 'x1']])) {
    const text = instanceSpec(kind);
    assert.deepEqual(errors(text).map((d) => d.message), [], kind);
    const trace = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
    assert.notEqual(trace.outcome, 'error', `${kind}: ${JSON.stringify(trace.steps?.find((/** @type {any} */ s) => s.error)?.error)}`);
    assert.equal(trace.final.machines.rec.vars.last, want, kind);
  }
});
