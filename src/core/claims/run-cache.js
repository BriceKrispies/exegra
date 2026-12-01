// The traces run in one evaluation pass, shared by every evaluator of that pass.

import { runScenario } from '../engine.js';

/** @typedef {import('../types.js').Model} Model */

/**
 * The traces already run in the current evaluateClaims pass, by scenario and fault list. Many trace claims
 * (and their negatives) run the same scenario with the same faults over the same model; one pass runs each
 * once. It exists only for the duration of a pass over one model, so nothing can go stale.
 * @type {Map<string, any>|null}
 */
let passRuns = null;

/**
 * runScenario, remembered for the rest of the current pass.
 * @param {Model} model @param {string} scenarioId @param {{faults?: string[]}} [opts]
 */
export function runScenarioOnce(model, scenarioId, opts) {
  if (!passRuns) return runScenario(model, scenarioId, opts);
  const key = `${scenarioId}\0${opts?.faults ? opts.faults.join('\x01') : '*'}`;
  if (passRuns.has(key)) {
    const hit = passRuns.get(key);
    if (hit instanceof Error) throw hit;
    return hit;
  }
  try {
    const trace = runScenario(model, scenarioId, opts);
    passRuns.set(key, trace);
    return trace;
  } catch (e) {
    passRuns.set(key, e);
    throw e;
  }
}

/**
 * Run fn with a fresh pass cache, restoring the outer one after (an evaluation inside an evaluation, such as the
 * source claim of a transfers claim, has its own pass).
 * @template T @param {() => T} fn @returns {T}
 */
export function withPassRuns(fn) {
  const outer = passRuns;
  passRuns = new Map();
  try {
    return fn();
  } finally {
    passRuns = outer;
  }
}
