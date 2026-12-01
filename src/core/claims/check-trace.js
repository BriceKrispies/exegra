// The trace monitor: the applicable invariant and temporal claims checked on one trace. Composition reads its
// verdicts, so it lives apart from the facade.

import { methodsOf } from '../claim-methods.js';
import { scenarioMachineIds } from '../pool-rules.js';
import { checkContractEvents } from '../contract-trace.js';
import { evalTraceProperty, applicable, antecedentText, describeOutcome } from './trace-monitors.js';

/** @typedef {import('../types.js').Model} Model */

const TRACE_METHODS = methodsOf('trace');

/**
 * Evaluate every applicable invariant/temporal claim against one trace.
 * A claim is applicable when every behavior it refers to is part of the
 * trace's scenario (an event matcher is always applicable).
 * @param {Model} model @param {any} trace
 * @returns {{claimId: string, holds: boolean, pending?: boolean, vacuous?: boolean, stepIndex?: number, explanation: string, automatic?: boolean, check?: string}[]}
 *   `pending` marks a check that is undecided on this (unfinished or unevaluable) trace; it is not a violation;
 *   `vacuous` marks one undecided because it exercised nothing.
 */
export function checkTrace(model, trace) {
  const scenario = model.entities.get(trace.scenarioId);
  const behaviors = scenarioMachineIds(model, scenario);
  const out = [];
  for (const claim of model.byKind.claim ?? []) {
    if (claim.data.kind !== 'invariant' && claim.data.kind !== 'temporal') continue;
    const ev = claim.data.evaluate;
    if (!ev || typeof ev !== 'object' || !TRACE_METHODS.includes(ev.method)) continue;
    // A claim is stated about the scenarios it lists; it says nothing about other inputs.
    if (!Array.isArray(ev.scenarios) || !ev.scenarios.includes(trace.scenarioId)) continue;
    if (!applicable(model, ev, behaviors)) continue;
    const r = evalTraceProperty(model, ev, trace);
    const unfinished = trace.outcome !== 'quiescent';
    if (r.verdict === 'holds' && ev.method === 'state-invariant' && trace.outcome !== 'running' && !r.exercised && antecedentText(ev.expr) !== null) {
      out.push({ claimId: claim.id, holds: false, pending: true, vacuous: true, explanation: `The antecedent \`${antecedentText(ev.expr)}\` was never true in this trace, so the implication was never exercised.` });
    } else if (r.verdict === 'holds') {
      out.push({ claimId: claim.id, holds: true, explanation: r.explanation + (unfinished ? ` The run is ${describeOutcome(trace)}, so this holds for the steps executed so far.` : '') });
    } else if (r.verdict === 'violated') {
      let explanation = r.explanation;
      if (r.absence && unfinished) explanation += ` The run is ${describeOutcome(trace)}, so this may still happen.`;
      const item = { claimId: claim.id, holds: false, explanation };
      // Something that has not happened yet in an unfinished run is undecided, not violated.
      if (r.absence && unfinished) /** @type {any} */ (item).pending = true;
      if (r.stepIndex !== undefined) /** @type {any} */ (item).stepIndex = r.stepIndex;
      out.push(item);
    } else {
      out.push({ claimId: claim.id, holds: false, pending: true, explanation: `Could not be evaluated on this trace: ${r.explanation}` });
    }
  }
  // Automatic checks that need no claim: the contract events of the trace (contract-trace.js).
  out.push(...checkContractEvents(model, trace));
  return out;
}

/**
 * The verdict of every applicable invariant and temporal claim on one trace (checkTrace), by claim id.
 * @param {Model} model @param {any} trace @returns {Record<string, string>}
 */
export function verdictsOn(model, trace) {
  /** @type {Record<string, string>} */
  const out = {};
  for (const c of checkTrace(model, trace)) {
    if (c.automatic) continue;
    const v = c.pending ? 'undecided' : c.holds ? 'holds' : 'violated';
    out[c.claimId] = out[c.claimId] === 'violated' || v === 'violated' ? 'violated' : out[c.claimId] === 'undecided' || v === 'undecided' ? 'undecided' : v;
  }
  return out;
}
