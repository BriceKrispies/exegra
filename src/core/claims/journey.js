// Journey claims: a uiScenario run against the model (docs/claims-and-evidence.md, "Journey claims").

import { lowerJourney, checkJourneyTrace, journeyScenarioId, withScenario } from '../journey.js';
import { runNegativeRuns, weakOf } from './negatives.js';
import { runScenarioOnce } from './run-cache.js';
import { evalBools } from './trace-monitors.js';
import { JOURNEY } from './types.js';
import { unique, list, plural } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('../types.js').Entity} Entity */
/** @typedef {import('./types.js').Counterexample} Counterexample */
/** @typedef {import('./types.js').NegativeRun} NegativeRun */

/**
 * A journey claim: the uiScenario lowered into a scenario over the listed behaviours (src/core/journey.js), run by
 * the engine, its modelled expectations checked on the trace. Verified, like a trace claim, only when it holds and
 * each negative (the journey run with extra faults, such as a refused response) violates it.
 * @param {Model} model @param {Entity} claim @param {any} ev
 */
export function evaluateJourneyClaim(model, claim, ev) {
  const low = lowerJourney(model, ev);
  const sid = journeyScenarioId(claim.id);
  const selected = unique([String(ev.journey), ...low.scenario.behaviors]);
  const skipped = low.notModelled.length
    ? ` Not modelled, so not checked: ${low.notModelled.map((n) => `step ${n.index} (${n.kind}): ${n.why}`).join('; ')}.`
    : '';
  const scope = `Ran journey "${ev.journey}" as a scenario of ${plural(low.plan.filter((p) => p.input !== undefined).length, 'input', 'inputs')} over ${list(low.scenario.behaviors.map((b) => `"${b}"`))} and checked its modelled expectations on that trace.${skipped} This is a check of this run, not of all executions.`;
  const base = { evaluator: JOURNEY, scope, selected, notModelled: low.notModelled };
  if (low.problems.length) return { ...base, outcome: 'undecided', explanation: `The journey could not be lowered: ${low.problems.join('; ')}.` };
  const m = withScenario(model, sid, low.scenario);
  /** @param {string[]} extra */
  const run = (extra) => {
    const faults = [...new Set([...low.scenario.faults, ...extra])];
    const trace = runScenarioOnce(m, sid, { faults });
    const r = checkJourneyTrace(low.plan, trace, evalBools);
    return { trace, r };
  };
  /** @type {any} */
  let main;
  try { main = run([]); } catch (e) { return { ...base, outcome: 'undecided', explanation: `The lowered journey could not be run: ${/** @type {Error} */ (e).message}` }; }
  const { trace, r } = main;
  if (r.verdict === 'violated') {
    /** @type {Counterexample} */
    const counter = { summary: `Journey "${ev.journey}": ${r.explanation}`, entities: unique([String(ev.journey), ...(r.stepIndex !== undefined && r.stepIndex >= 0 ? trace.steps[r.stepIndex]?.responsible ?? [] : [])]), scenario: sid };
    if (r.stepIndex !== undefined) counter.stepIndex = r.stepIndex;
    return { ...base, outcome: 'fail', counterexample: counter, explanation: `${counter.summary}.` };
  }
  if (r.verdict === 'inconclusive') return { ...base, outcome: 'undecided', explanation: `Journey "${ev.journey}": ${r.explanation}.` };
  if (trace.outcome === 'error') return { ...base, outcome: 'undecided', explanation: `The run of journey "${ev.journey}" ended in an error, so it did not complete.` };
  if (!r.checked) return { ...base, outcome: 'undecided', vacuous: true, explanation: `No expectation of journey "${ev.journey}" is modelled, so nothing was checked. Map its expectation steps to expressions over the behaviours (expect).` };
  const negs = runNegativeRuns(Array.isArray(ev.negatives) ? ev.negatives : [], {
    prepare: (n) => ({ ok: Array.isArray(n?.faults) ? n.faults.filter((/** @type {any} */ x) => typeof x === 'string') : [] }),
    run: (n, faults) => run(faults),
    notRun: (n, faults, e) => ({ scenario: sid, faults, violated: false, outcome: 'not-run', explanation: `it could not be run: ${e.message}` }),
    judge: (n, faults, nr) => {
      /** @type {NegativeRun} */
      const neg = { scenario: sid, faults, violated: nr.r.verdict === 'violated', outcome: nr.trace.outcome, explanation: nr.r.verdict === 'violated' ? nr.r.explanation : nr.r.verdict === 'inconclusive' ? nr.r.explanation : 'every modelled expectation still held' };
      if (nr.r.verdict === 'violated' && nr.r.stepIndex !== undefined) neg.stepIndex = nr.r.stepIndex;
      return neg;
    },
  });
  const held = `Every one of the ${plural(r.checked, 'modelled expectation', 'modelled expectations')} of journey "${ev.journey}" held`;
  if (!negs.length) return { ...base, outcome: 'undecided', negatives: [], explanation: `${held}, but the claim declares no negative, so nothing shows this check can fail. A journey claim is verified only when the journey, run with a fault such as a refused or lost response, violates it (evaluate.negatives).` };
  const weak = weakOf(negs);
  if (weak.length) return { ...base, outcome: 'undecided', negatives: negs, weak, explanation: `${held}, but ${weak.map((n) => `the negative with ${n.faults.join(', ')} did not violate it (${n.explanation})`).join('; and ')}.` };
  return { ...base, outcome: 'pass', negatives: negs, explanation: `${held}. Each of its ${plural(negs.length, 'negative', 'negatives')} violated it: ${negs.map((n) => `with ${n.faults.join(', ')}, ${n.explanation}`).join('; ')}.` };
}
