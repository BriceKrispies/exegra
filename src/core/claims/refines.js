// Refinement (docs/claims-and-evidence.md, "Refinement").

import { checkRefinementTrace, refinementOf } from '../refinement.js';
import { exploreRefinement } from '../refinement-explore.js';
import { runScenarioOnce } from './run-cache.js';
import { REFINEMENT } from './types.js';
import { unique, plural } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('../types.js').Entity} Entity */

/**
 * A refines claim: run each scenario of the implementation behavior (the listed ones, or every scenario
 * that runs it) with its own faults, and check every step the behavior takes against its model through
 * the refinement mapping (src/core/refinement.js). Violated at the first failing step; verified when every
 * step of every run passed, at least one step moved the model, and no run ended in an error.
 * @param {Model} model @param {any} ev
 */
export function evaluateRefines(model, ev) {
  const id = typeof ev.behavior === 'string' ? ev.behavior : Array.isArray(ev.behavior) && ev.behavior.length === 1 ? ev.behavior[0] : null;
  const impl = id ? model.entities.get(id) : undefined;
  if (!impl || impl.kind !== 'behavior') {
    return { outcome: 'undecided', evaluator: REFINEMENT, scope: 'Nothing was checked: the claim names no behavior.', explanation: `"behavior" must name one implementation behavior; ${id ? `"${id}" is not a behavior` : 'it names none or several'}.`, selected: [] };
  }
  const ref = refinementOf(model, impl);
  if (!ref) {
    return { outcome: 'undecided', evaluator: REFINEMENT, scope: 'Nothing was checked: the behavior declares no refinement.', explanation: `Behavior "${impl.id}" does not declare "refines" naming a behavior together with a "refinement" mapping.`, selected: [impl.id] };
  }
  const A = ref.model;
  const listed = typeof ev.scenarios === 'string' ? [ev.scenarios] : Array.isArray(ev.scenarios) ? ev.scenarios : null;
  const scenarios = listed
    ? listed.map((/** @type {string} */ s) => model.entities.get(s)).filter((/** @type {any} */ s) => s && s.kind === 'scenario')
    : (model.byKind.scenario ?? []).filter((s) => Array.isArray(s.data.behaviors) && s.data.behaviors.includes(impl.id));
  const selected = unique([impl.id, A.id, ...scenarios.map((/** @type {Entity} */ s) => s.id)]);
  const what = `every step of "${impl.id}" against "${A.id}" through its refinement mapping`;
  if (!scenarios.length) {
    return { outcome: 'undecided', evaluator: REFINEMENT, scope: `Nothing was checked: ${listed ? 'no listed scenario exists' : `no scenario runs "${impl.id}"`}.`, explanation: 'There is no trace of the implementation behavior to check, so the refinement is not established.', selected };
  }

  /** @type {{id: string, steps: number, outcome: string}[]} */
  const ran = [];
  /** @type {string[]} */
  const reasons = [];
  /** @type {string[]} */
  const notes = [];
  let checked = 0, moving = 0;
  /** @type {{id: string, states: number, steps: number}[]} */
  const explored = [];
  for (const sc of scenarios) {
    if (!(Array.isArray(sc.data.behaviors) && sc.data.behaviors.includes(impl.id))) { reasons.push(`Scenario "${sc.id}" does not run "${impl.id}".`); continue; }
    /** @type {any} */
    let trace;
    try { trace = runScenarioOnce(model, sc.id); } catch (e) { reasons.push(`Scenario "${sc.id}" could not be run: ${/** @type {Error} */ (e).message}`); continue; }
    ran.push({ id: sc.id, steps: trace.steps.length, outcome: trace.outcome });
    const r = checkRefinementTrace(model, impl, trace, sc.id);
    checked += r.checkedSteps;
    moving += r.movingSteps;
    if (r.failure) {
      const f = r.failure;
      const scope = `Checked ${what} in the trace of scenario "${sc.id}" up to its first failing step. This is a check of these traces, not of all possible executions.`;
      return {
        outcome: 'fail', evaluator: REFINEMENT, scope, selected: unique([...selected, ...f.entities]),
        counterexample: { summary: f.summary, entities: f.entities, scenario: f.scenario, stepIndex: f.stepIndex, reason: f.reason, trace: f.trace },
        explanation: `${f.summary} (scenario "${f.scenario}", ${f.stepIndex < 0 ? 'initial configuration' : `step ${f.stepIndex}`}).`,
      };
    }
    if (r.unsupported) { reasons.push(r.unsupported); continue; }
    const errStep = trace.steps.find((/** @type {any} */ s) => s.error);
    if (trace.outcome === 'error') { reasons.push(`Scenario "${sc.id}" ended in an error${errStep ? ` at step ${errStep.index}: ${errStep.error.message}` : ''}; every step before it refined the model, but the run did not complete.`); continue; }
    if (trace.outcome === 'step-limit') notes.push(`Scenario "${sc.id}" stopped at its step limit after ${trace.steps.length} steps, so later steps were not run.`);
    // Every other execution of the scenario: each order of simultaneous entries (WG-5685 criterion 10, WG-4852).
    const x = exploreRefinement(model, impl, sc.id);
    if (x.status === 'failure') {
      const f = x.failure;
      const scope = `Checked ${what} over the executions of scenario "${sc.id}" that deliver simultaneous entries in every order, up to the first failing step; the engine's own trace of it refined the model.`;
      return {
        outcome: 'fail', evaluator: REFINEMENT, scope, selected: unique([...selected, ...f.entities]),
        counterexample: { summary: f.summary, entities: f.entities, scenario: f.scenario, stepIndex: f.stepIndex, reason: f.reason, trace: f.trace, order: x.order, explored: true },
        explanation: `${f.summary} (scenario "${f.scenario}", in the execution that delivers ${x.order.join(', ')}; the engine's order does not reach it).`,
      };
    }
    if (x.status === 'incomplete') { reasons.push(`Scenario "${sc.id}": ${x.reason} The engine's trace refined the model, which is not enough to report the refinement verified.`); continue; }
    explored.push({ id: sc.id, states: x.states, steps: x.steps });
  }
  const label = ran.map((t) => `${t.id} (${plural(t.steps, 'step', 'steps')})`).join(', ') || 'no scenario';
  const exploredLabel = explored.map((t) => `${t.id} (${plural(t.states, 'configuration', 'configurations')}, ${plural(t.steps, 'step', 'steps')})`).join(', ');
  const scope = explored.length === ran.length && ran.length
    ? `Checked ${what} in the traces of scenarios ${label}, and over every execution of their inputs that delivers simultaneous entries in another order: ${exploredLabel}. This covers the executions of these scenarios' inputs, not other inputs.${notes.length ? ` ${notes.join(' ')}` : ''}`
    : `Checked ${what} in the traces of scenarios ${label}, each run with its own faults. This is a check of these traces, not of all possible executions.${notes.length ? ` ${notes.join(' ')}` : ''}`;
  if (reasons.length) return { outcome: 'undecided', evaluator: REFINEMENT, scope, selected, explanation: reasons.join(' ') };
  if (!moving) {
    return { outcome: 'undecided', evaluator: REFINEMENT, scope, selected, vacuous: true, explanation: checked ? `Every one of the ${plural(checked, 'step', 'steps')} of "${impl.id}" is a stutter, so no step of the model was matched. It is not reported as verified.` : `"${impl.id}" fired no transition in any trace, so only initial configurations were compared. It is not reported as verified.` };
  }
  return {
    outcome: 'pass', evaluator: REFINEMENT, scope, selected,
    explanation: `The initial configuration of "${impl.id}" maps to that of "${A.id}", and each of its ${plural(checked, 'step', 'steps')} (${moving} matched to a model transition, ${checked - moving} stutters) refined the model in ${plural(ran.length, 'trace', 'traces')}, and every step of every order of simultaneous entries the explorer reached refined it too.${notes.length ? ` ${notes.join(' ')}` : ''} Other inputs were not examined.`,
  };
}
