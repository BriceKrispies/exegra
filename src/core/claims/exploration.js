// Exploration of trace claims whose scenarios have more than one run (EX-22). One scripted run decides nothing
// about the other orders of simultaneous deliveries, fault subsets and draws, so the claim is also checked by the
// bounded explorer `exegra prove` uses (engine.explore, engine.temporal of formal/Exegra/ProveB.lean). This module
// names the jobs and reads their results; the shell runs them under a budget and caches them
// (cli/explorations.js), and claim evaluation stays deterministic: a job without a result is "not run".

import { proofPlan, exploreRequest, temporalRequest, proofResults } from '../proof-export.js';
import { sha256Hex } from '../sha256.js';
import { methodsOf } from '../claim-methods.js';
import { runScenarioOnce } from './run-cache.js';
import { triggerOn } from './vacuity.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./vacuity.js').Probe} Probe */
/**
 * @typedef {{key: string, fn: 'engine.explore'|'engine.temporal', args: any, scenarioId: string, claimId: string, probe: boolean}} ExploreJob
 *   one explorer call for one claim (or one vacuity probe of it) on one scenario; key: the digest of the call
 * @typedef {{verdict: 'holds'|'counterexample'|'incomplete'|'error', states?: number|null, reason?: string, error?: string,
 *   maxStates?: number, timeoutMs?: number, [k: string]: any}} ExploreResult
 *   the explorer's result for one claim (formal/Exegra/ProveB.lean verdictJson), or why there is none: reason
 *   `cap` or `bound` (the explorer's), `time` (the shell's wall-clock budget ran out); error: the explorer refused
 * @typedef {Record<string, ExploreResult>} Explorations
 */

/** The state budget of one exploration made for a claim (prove's own default is far larger). */
export const EXPLORE_MAX_STATES = 20000;

const TRACE_METHODS = new Set(methodsOf('trace').filter((m) => m !== 'liveness'));

/** A configuration in which two or more pending entries share the earliest time: the order is a choice. @param {any} c */
function tie(c) {
  const p = Array.isArray(c?.pending) ? c.pending : [];
  if (p.length < 2) return false;
  const t = Math.min(...p.map((/** @type {any} */ e) => e.time));
  return p.filter((/** @type {any} */ e) => e.time === t).length > 1;
}

/**
 * Why the scripted run of a scenario is not its only run: its faults (each subset is a run), random draws, and
 * simultaneous deliveries whose order the scripted run fixed. Empty: the scripted run is every run.
 * @param {any} trace @returns {string[]}
 */
export function otherRuns(trace) {
  /** @type {string[]} */
  const why = [];
  const faults = Array.isArray(trace.faults) ? trace.faults : [];
  if (faults.length) why.push(`each subset of its faults (${faults.join(', ')})`);
  const draws = (Array.isArray(trace.initialDraws) ? trace.initialDraws.length : 0)
    + trace.steps.reduce((/** @type {number} */ n, /** @type {any} */ s) => n + (Array.isArray(s.draws) ? s.draws.length : 0), 0);
  if (draws) why.push(`every value of its ${draws === 1 ? 'random draw' : `${draws} random draws`}`);
  if ([trace.initial, ...trace.steps.filter((/** @type {any} */ s) => !s.error).map((/** @type {any} */ s) => s.config)].some(tie)) {
    why.push('every order of the deliveries the scripted run made at the same time');
  }
  return why;
}

/** @type {WeakMap<Model, Map<string, any>>} */
const plans = new WeakMap();

/**
 * The proof plan of a scenario at a state budget, with the digest of its engine input; an Error when it cannot be made.
 * @param {Model} model @param {string} scenarioId @param {number} maxStates
 */
function planOf(model, scenarioId, maxStates) {
  let byModel = plans.get(model);
  if (!byModel) { byModel = new Map(); plans.set(model, byModel); }
  const k = `${scenarioId}\0${maxStates}`;
  if (!byModel.has(k)) {
    try {
      const plan = proofPlan(model, scenarioId, { maxStates });
      byModel.set(k, { plan, digest: sha256Hex(plan.inputText) });
    } catch (e) {
      byModel.set(k, e instanceof Error ? e : new Error(String(e)));
    }
  }
  return byModel.get(k);
}

/**
 * The explorer call for a claim (or a probe) on a scenario: the same request `exegra prove` sends, for this claim only.
 * @param {Model} model @param {string} scenarioId @param {string} claimId @param {Probe|null} probe @param {number} maxStates
 * @returns {ExploreJob|{error: string}}
 */
export function jobFor(model, scenarioId, claimId, probe, maxStates) {
  const p = planOf(model, scenarioId, maxStates);
  if (p instanceof Error) return { error: p.message };
  const { plan, digest } = p;
  /** @type {any} */
  let one;
  if (probe) {
    one = probe.kind === 'invariant' ? { claimId: `${claimId}#trigger`, expr: probe.expr } : { claimId: `${claimId}#trigger`, expr: '', temporal: probe.evaluate };
  } else {
    one = plan.claims.find((/** @type {any} */ c) => c.claimId === claimId && !c.live);
    if (!one) {
      const skip = plan.skipped.find((/** @type {any} */ s) => s.claimId === claimId);
      return { error: skip ? skip.explanation : 'the claim does not apply to this scenario' };
    }
  }
  const single = { ...plan, claims: [one], skipped: [] };
  const fn = one.temporal ? 'engine.temporal' : 'engine.explore';
  const args = JSON.parse(one.temporal ? temporalRequest(single) : exploreRequest(single));
  const key = sha256Hex(`${fn}\n${digest}\n${JSON.stringify({ ...args, input: null })}`);
  return { key, fn, args, scenarioId, claimId, probe: !!probe };
}

/**
 * The exploration jobs of every trace claim of a model: for each scenario a claim lists that has other runs than its
 * scripted one, the claim itself, and the probes of a trigger the scripted run never reached.
 * @param {Model} model @param {{maxStates?: number, claims?: string[]|null}} [opts] claims: only these claims
 * @returns {ExploreJob[]}
 */
export function explorationJobs(model, opts = {}) {
  const maxStates = opts.maxStates ?? EXPLORE_MAX_STATES;
  /** @type {Map<string, ExploreJob>} */
  const jobs = new Map();
  const only = opts.claims ? new Set(opts.claims) : null;
  for (const claim of model.byKind.claim ?? []) {
    if (only && !only.has(claim.id)) continue;
    const ev = claim.data.evaluate;
    if (!ev || typeof ev !== 'object' || !TRACE_METHODS.has(ev.method) || !Array.isArray(ev.scenarios)) continue;
    for (const sid of ev.scenarios) {
      const sc = typeof sid === 'string' ? model.entities.get(sid) : undefined;
      if (!sc || sc.kind !== 'scenario') continue;
      /** @type {any} */
      let trace;
      try { trace = runScenarioOnce(model, sid); } catch { continue; }
      if (!otherRuns(trace).length) continue;
      const add = (/** @type {Probe|null} */ probe) => {
        const j = jobFor(model, sid, claim.id, probe, maxStates);
        if ('key' in j) jobs.set(j.key, j);
      };
      add(null);
      const t = triggerOn(model, ev, trace);
      if (t.reached === false) for (const pr of t.probes ?? []) add(pr);
    }
  }
  return [...jobs.values()];
}

/**
 * The result of the exploration of a claim (or probe) on a scenario, and the job it is the result of.
 * @param {Model} model @param {Explorations|null|undefined} explorations @param {string} scenarioId @param {string} claimId
 * @param {Probe|null} probe @param {number} [maxStates]
 * @returns {{job: ExploreJob|null, result: ExploreResult|null, error?: string}}
 */
export function explorationOf(model, explorations, scenarioId, claimId, probe, maxStates = EXPLORE_MAX_STATES) {
  const j = jobFor(model, scenarioId, claimId, probe, maxStates);
  if (!('key' in j)) return { job: null, result: null, error: j.error };
  const r = explorations && Object.hasOwn(explorations, j.key) ? explorations[j.key] : null;
  return { job: j, result: r };
}

/**
 * The counterexample of an explored claim as `exegra prove` words it: its explanation and the run.
 * @param {Model} model @param {ExploreJob} job @param {ExploreResult} r
 * @returns {{explanation: string, stepList: string[], stepCount: number, faults: string[]}}
 */
export function explainedCounterexample(model, job, r) {
  const p = planOf(model, job.scenarioId, job.args.maxStates);
  const plan = p instanceof Error ? null : p.plan;
  const one = plan?.claims.find((/** @type {any} */ c) => c.claimId === job.claimId);
  if (!plan || !one) return { explanation: 'The explorer found a run that violates the claim.', stepList: [], stepCount: Array.isArray(r.steps) ? r.steps.length : 0, faults: r.faults ?? [] };
  const [res] = /** @type {any[]} */ (proofResults(model, { ...plan, claims: [one], skipped: [] }, { results: [r] }, new Map(), { file: "", namespace: "" }));
  return { explanation: res.explanation, stepList: res.counterexample?.stepList ?? [], stepCount: res.counterexample?.stepCount ?? 0, faults: res.counterexample?.faults ?? [] };
}
