// Negatives: runs a claim declares that must break it, so that a check that cannot fail is told apart from one
// that holds. Trace, journey and replays claims run theirs through runNegativeRuns, with one result shape
// (NegativeRun) and each caller's own wording.

import { runScenarioOnce } from './run-cache.js';
import { evalTraceProperty, describeOutcome } from './trace-monitors.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').NegativeRun} NegativeRun */

/**
 * Run each declared negative: `prepare` reads the declaration (or refuses it with a NegativeRun that did not run),
 * `run` runs it (a throw makes it a NegativeRun that did not run, worded by `notRun`), `judge` says whether the run
 * broke the claim. Only `run` is guarded: a failure of the check itself is the evaluator's.
 * @param {any[]} decl
 * @param {{prepare: (n: any) => {skip: NegativeRun}|{ok: any}, run: (n: any, p: any) => any, notRun: (n: any, p: any, e: Error) => NegativeRun,
 *   judge: (n: any, p: any, out: any) => NegativeRun}} how
 * @returns {NegativeRun[]}
 */
export function runNegativeRuns(decl, how) {
  /** @type {NegativeRun[]} */
  const runs = [];
  for (const n of decl) {
    const p = how.prepare(n);
    if ('skip' in p) { runs.push(p.skip); continue; }
    /** @type {any} */
    let out;
    try { out = how.run(n, p.ok); } catch (e) {
      runs.push(how.notRun(n, p.ok, /** @type {Error} */ (e)));
      continue;
    }
    runs.push(how.judge(n, p.ok, out));
  }
  return runs;
}

/**
 * The negatives that did not break the check.
 * @template T @param {T[]} runs @param {(n: T) => boolean} [broke] default: a NegativeRun that violated it
 * @returns {T[]}
 */
export function weakOf(runs, broke = (n) => /** @type {any} */ (n).violated) {
  return runs.filter((n) => !broke(n));
}

/** A negative that did not break the check, for an evaluator that stops at the first one. @param {string} scenario @param {string[]} faults @param {string} outcome @param {string} explanation @returns {NegativeRun} */
export function unbroken(scenario, faults, outcome, explanation) {
  return { scenario, faults, violated: false, outcome, explanation };
}

/**
 * Run the declared negatives of a trace claim. A negative counts only when it definitely violates the
 * claim: the absence of a required occurrence in a run that did not finish quiescent does not count.
 * @param {Model} model @param {any} ev
 * @returns {{runs: NegativeRun[]}}
 */
export function runNegatives(model, ev) {
  const decl = Array.isArray(ev.negatives) ? ev.negatives : [];
  const runs = runNegativeRuns(decl, {
    prepare: (n) => {
      const faults = Array.isArray(n?.faults) ? n.faults.filter((/** @type {any} */ x) => typeof x === 'string') : [];
      const sc = typeof n?.scenario === 'string' ? model.entities.get(n.scenario) : undefined;
      if (!sc || sc.kind !== 'scenario') return { skip: { scenario: String(n?.scenario), faults, violated: false, outcome: 'not-run', explanation: 'it is not a scenario of this model' } };
      const own = Array.isArray(sc.data.faults) ? sc.data.faults : [];
      return { ok: { sc, faults, own } };
    },
    run: (n, { sc, faults, own }) => runScenarioOnce(model, sc.id, { faults: [...own, ...faults] }),
    notRun: (n, { sc, faults }, e) => ({ scenario: sc.id, faults, violated: false, outcome: 'not-run', explanation: `it could not be run: ${e.message}` }),
    judge: (n, { sc, faults }, /** @type {any} */ trace) => {
      const r = evalTraceProperty(model, ev, trace);
      const definite = r.verdict === 'violated' && !(r.absence && trace.outcome !== 'quiescent');
      /** @type {NegativeRun} */
      const run = { scenario: sc.id, faults, violated: definite, outcome: trace.outcome,
        explanation: definite ? r.explanation
          : r.verdict === 'violated' ? `the run was ${describeOutcome(trace)} before the expected occurrence was seen`
          : r.verdict === 'inconclusive' ? r.explanation
          : `the claim held on that run, which ended ${trace.outcome === 'quiescent' ? 'quiescent' : describeOutcome(trace)}` };
      if (definite && r.stepIndex !== undefined) run.stepIndex = r.stepIndex;
      return run;
    },
  });
  return { runs };
}
