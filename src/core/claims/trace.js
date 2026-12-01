// Trace claims: a trace method (state-invariant, precedes, eventually, never) checked on the run of each listed
// scenario, verified only when each declared negative breaks it.

import { faultOnlyProducers, enablesAny, matcherText } from '../trace-facts.js';
import { runNegatives, weakOf } from './negatives.js';
import { runScenarioOnce } from './run-cache.js';
import { evalTraceProperty, orderDecisions, antecedentText } from './trace-monitors.js';
import { TRACE } from './types.js';
import { unique, list, plural } from './text.js';
import { qualify } from './qualify.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('../types.js').Entity} Entity */
/** @typedef {import('./types.js').Outcome} Outcome */
/** @typedef {import('./types.js').Counterexample} Counterexample */

/**
 * Evaluate one trace method over the scripted run of each listed scenario and aggregate.
 * @param {Model} model @param {any} ev @returns {Outcome & {evaluator: string}}
 */
function scriptedTraceClaim(model, ev) {
  const ids = typeof ev.scenarios === 'string' ? [ev.scenarios] : Array.isArray(ev.scenarios) ? ev.scenarios : [];
  /** @type {Entity[]} */
  const scenarios = [];
  /** @type {string[]} */
  const problems = [];
  for (const id of ids) {
    const sc = model.entities.get(id);
    if (!sc || sc.kind !== 'scenario') problems.push(`"${id}" is not a scenario`);
    else scenarios.push(sc);
  }
  const selected = unique(scenarios.flatMap((s) => [s.id, ...(Array.isArray(s.data.behaviors) ? s.data.behaviors : [])]));
  if (!ids.length) return { outcome: 'undecided', evaluator: TRACE, scope: 'Nothing was checked: the claim lists no scenario.', explanation: 'No scenario is listed, so there is no trace to check.', selected };

  /** @type {{id: string, steps: number, faults: string[], outcome: string}[]} */
  const ran = [];
  /** @type {string[]} */
  const reasons = [...problems.map((p) => `${p[0].toUpperCase()}${p.slice(1)}.`)];
  /** @type {Counterexample|null} */
  let counter = null;
  let exercised = false;
  /** @type {string[]} */
  const vacuousWhy = [];
  /** @type {Set<string>} */
  const orderNotes = new Set();
  let totalSteps = 0;
  const notes = [];
  for (const sc of scenarios) {
    /** @type {any} */
    let trace;
    try { trace = runScenarioOnce(model, sc.id); } catch (e) { reasons.push(`Scenario "${sc.id}" could not be run: ${/** @type {Error} */ (e).message}`); continue; }
    totalSteps += trace.steps.length;
    ran.push({ id: sc.id, steps: trace.steps.length, faults: trace.faults ?? [], outcome: trace.outcome });
    const errStep = trace.steps.find((/** @type {any} */ s) => s.error);
    const r = evalTraceProperty(model, ev, trace);
    if (r.exercised) exercised = true;
    else if (r.vacuous) vacuousWhy.push(`in scenario "${sc.id}" ${r.vacuous}`);
    for (const d of orderDecisions(model, trace)) orderNotes.add(d);
    if (r.verdict === 'violated' && !(r.absence && trace.outcome !== 'quiescent')) {
      if (!counter) {
        counter = { summary: r.explanation, entities: unique([...(r.entities ?? [])]), scenario: sc.id };
        if (r.stepIndex !== undefined) counter.stepIndex = r.stepIndex;
      }
    } else if (r.verdict === 'violated') {
      reasons.push(`Scenario "${sc.id}" ended ${trace.outcome === 'error' ? `in an error${errStep ? ` at step ${errStep.index}: ${errStep.error.message}` : ''}` : `at its step limit after ${trace.steps.length} steps`} before the expected occurrence was seen, so its absence is not established.`);
    } else if (r.verdict === 'inconclusive') {
      reasons.push(`Scenario "${sc.id}": ${r.explanation}`);
    } else if (trace.outcome === 'error') {
      reasons.push(`Scenario "${sc.id}" ended in an error${errStep ? ` at step ${errStep.index}: ${errStep.error.message}` : ''}; nothing violated the property before it, but the run did not complete.`);
    } else if (trace.outcome === 'step-limit') {
      notes.push(`Scenario "${sc.id}" stopped at its step limit after ${trace.steps.length} steps, so later steps were not run.`);
    }
  }

  const label = ran.length
    ? ran.map((t) => `${t.id} (${plural(t.steps, 'step', 'steps')}${t.faults.length ? `, faults: ${t.faults.join(', ')}` : ''})`).join(', ')
    : 'no scenario';
  const caveat = 'This is a check of these traces, not of all possible executions.';
  const baseScope = ev.method === 'state-invariant'
    ? `Checked every configuration of the traces of scenarios ${label}. ${caveat}`
    : ev.method === 'eventually' && ev.expr !== undefined && ev.occurs === undefined
      ? `Checked the final configuration of the traces of scenarios ${label}. ${caveat}`
      : `Checked the events delivered and transitions fired in the traces of scenarios ${label}. ${caveat}`;
  /** @type {string[]} */
  const extra = [];
  if (orderNotes.size) extra.push(`Declaration order decided which transition fired: ${[...orderNotes].join('; ')}. Swapping the declaration order of those transitions would change these traces.`);
  if (ev.method === 'never') {
    const only = faultOnlyProducers(model, ev.occurs, scenarios);
    if (only.length && !ran.some((t) => enablesAny(model, t.faults, only))) {
      extra.push(`The forbidden occurrence can only be produced through faultOnly transition${only.length === 1 ? '' : 's'} ${list(only.map((id) => `"${id}"`))}, which fire${only.length === 1 ? 's' : ''} only when an enable-transition fault targets ${only.length === 1 ? 'it' : 'them'}; no listed scenario enables ${only.length === 1 ? 'it' : 'them'}, so this holds for runs without such a fault, and for runs with one only as far as a negative exercises it.`);
    }
  }
  if (ev.method === 'precedes') extra.push('An occurrence counts as produced by the system when a transition fired or emitted it; a delivery from the scenario script does not, and an ordering between two scripted deliveries is not reported as verified.');
  const scope = extra.length ? `${baseScope} ${extra.join(' ')}` : baseScope;

  if (counter) {
    return { outcome: 'fail', evaluator: TRACE, scope, selected: unique([...selected, ...counter.entities]), counterexample: counter, explanation: `${counter.summary} (scenario "${counter.scenario}"${counter.stepIndex !== undefined ? `, ${counter.stepIndex < 0 ? 'initial configuration' : `step ${counter.stepIndex}`}` : ''}).` };
  }
  if (reasons.length) return { outcome: 'undecided', evaluator: TRACE, scope, selected, explanation: reasons.join(' ') };
  if ((ev.method === 'within' || ev.method === 'quiet-after') && !exercised) {
    return { outcome: 'undecided', evaluator: TRACE, scope, selected, vacuous: true, explanation: `The ${matcherText(ev.trigger)} never occurs in any listed trace, so the bound was never exercised and the check is vacuous. It is not reported as verified.` };
  }
  if (ev.method === 'precedes' && !exercised) {
    const why = vacuousWhy.length ? `The ordering was never witnessed by the system: ${vacuousWhy.join('; ')}.` : 'The "then" occurrence never happens in any listed trace, so the ordering was never exercised and the check is vacuous.';
    return { outcome: 'undecided', evaluator: TRACE, scope, selected, vacuous: true, explanation: `${why} It is not reported as verified.` };
  }
  if (ev.method === 'state-invariant') {
    if (!totalSteps) {
      return { outcome: 'undecided', evaluator: TRACE, scope, selected, vacuous: true, explanation: 'Every listed trace has zero steps, so the invariant was only looked at in initial configurations and nothing was exercised. It is not reported as verified.' };
    }
    const ante = antecedentText(ev.expr);
    if (ante !== null && !exercised) {
      const why = vacuousWhy.length ? `The antecedent \`${ante}\` was true, but ${vacuousWhy.join('; ')}, so the implication was never exercised and the check is vacuous.` : `The antecedent \`${ante}\` was never true in any configuration reached by a step of any listed trace, so the implication was never exercised and the check is vacuous.`;
      return { outcome: 'undecided', evaluator: TRACE, scope, selected, vacuous: true, explanation: `${why} It is not reported as verified.` };
    }
  }
  const holdsText = {
    'state-invariant': 'The expression held on every listed trace',
    precedes: 'The ordering held on every listed trace',
    within: 'Every trigger was answered within the bound on every listed trace',
    'quiet-after': 'Nothing forbidden came after the bound on any listed trace',
    eventually: 'The expected occurrence or final state was observed on every listed trace',
    never: 'The forbidden occurrence did not happen on any listed trace',
  }[/** @type {'state-invariant'} */ (ev.method)];
  const neg = runNegatives(model, ev);
  if (!neg.runs.length) {
    return { outcome: 'undecided', evaluator: TRACE, scope, selected, negatives: [], explanation: `${holdsText}, but the claim declares no negative, so nothing shows this check can fail. A trace claim is verified only when one of its scenarios, run with a fault that removes the protection, violates it (evaluate.negatives).` };
  }
  const failedNeg = weakOf(neg.runs);
  if (failedNeg.length) {
    return { outcome: 'undecided', evaluator: TRACE, scope, selected, negatives: neg.runs, weak: failedNeg, explanation: `${holdsText}, but ${failedNeg.map((n) => `the negative "${n.scenario}" with ${n.faults.join(', ')} did not violate it (${n.explanation})`).join('; and ')}. A check its negatives cannot break is not told apart from one that always passes.` };
  }
  const negText = ` Each of its ${plural(neg.runs.length, 'negative', 'negatives')} violated it: ${neg.runs.map((n) => `"${n.scenario}" with ${n.faults.join(', ')}${n.stepIndex !== undefined ? ` at step ${n.stepIndex}` : ''}`).join('; ')}.`;
  const what = {
    'state-invariant': `The expression held in the initial configuration and after every step of`,
    precedes: 'Every occurrence of the "then" matcher had an earlier occurrence of the "first" matcher in',
    within: 'Every occurrence of the trigger was answered by the response within the bound in',
    'quiet-after': 'Nothing forbidden came more than the bound after the trigger in',
    eventually: 'The expected occurrence or final state was observed in',
    never: 'The forbidden occurrence did not happen in',
  }[/** @type {'state-invariant'} */ (ev.method)];
  return { outcome: 'pass', evaluator: TRACE, scope, selected, negatives: neg.runs, explanation: `${what} each of the ${plural(ran.length, 'trace', 'traces')} of ${list(ran.map((t) => `"${t.id}"`))}.${notes.length ? ` ${notes.join(' ')}` : ''}${negText} Other executions, faults or inputs were not examined.` };
}

/**
 * Evaluate a trace claim: its scripted runs, qualified by the exploration of the other runs of its scenarios, the
 * vacuity of its trigger and the kinds of its negatives (qualify.js); Lean decides the outcome from the qualifiers.
 * @param {Model} model @param {any} ev @param {{claimId?: string, explorations?: import('./qualify.js').ExplorationInput|null}} [opts]
 * @returns {Outcome & {evaluator: string}}
 */
export function evaluateTraceClaim(model, ev, opts = {}) {
  const res = scriptedTraceClaim(model, ev);
  return opts.claimId ? qualify(model, ev, opts.claimId, res, opts.explorations ?? null) : res;
}
