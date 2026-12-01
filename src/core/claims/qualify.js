// The qualifiers of a trace check (EX-22): what the explorer found on the other runs of its scenarios, whether its
// trigger was reached, and the kind of each negative. They travel with the check's fact; Lean decides the outcome
// from them (Exegra.Verdict.qualifiedOutcome). Here they are gathered and worded, one text per reason Lean may give.

import { defectOnlyTransitions } from '../claim-strength.js';
import { runScenarioOnce } from './run-cache.js';
import { otherRuns, explorationOf, explainedCounterexample, EXPLORE_MAX_STATES } from './exploration.js';
import { triggerOn } from './vacuity.js';
import { plural, list } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').NegativeRun} NegativeRun */
/** @typedef {import('./exploration.js').Explorations} Explorations */
/**
 * @typedef {{exploration: 'single'|'holds'|'counterexample'|'incomplete'|'not-run', vacuous: boolean,
 *   negatives: ('environmental'|'defect'|'sole-writer-defect')[]}} Qualifiers
 * @typedef {{results: Explorations, maxStates?: number, timeoutMs?: number}} ExplorationInput
 *   the explorer's results by job key (cli/explorations.js) and the budget they were made with
 */

/**
 * The kind of a negative: environmental when one of its faults is not a transition switch; a sole-writer defect when
 * it only enables defect transitions that are the only way the claim can be violated (holds-by-construction of
 * src/core/claim-strength.js); a defect otherwise.
 * @param {Model} model @param {any} ev @param {string[]} faults @returns {Qualifiers['negatives'][number]}
 */
export function negativeKind(model, ev, faults) {
  const fs = faults.map((id) => model.entities.get(id)).filter((f) => f && f.kind === 'fault');
  if (!fs.length || fs.some((f) => f?.data.kind !== 'enable-transition' && f?.data.kind !== 'disable-transition')) return 'environmental';
  const only = defectOnlyTransitions(model, ev);
  const enabled = fs.filter((f) => f?.data.kind === 'enable-transition').map((f) => f?.data.transition);
  return only && only.length && enabled.length === fs.length && enabled.every((t) => only.includes(t)) ? 'sole-writer-defect' : 'defect';
}

/**
 * Qualify the scripted result of a trace claim: attach `qualifiers`, the texts of each reason, and say in the scope
 * whether the result covers one run, every run (explored) or a bounded part of them.
 * @param {Model} model @param {any} ev @param {string} claimId @param {any} res the scripted result
 * @param {ExplorationInput|null} input
 */
export function qualify(model, ev, claimId, res, input) {
  const ids = (typeof ev.scenarios === 'string' ? [ev.scenarios] : Array.isArray(ev.scenarios) ? ev.scenarios : [])
    .filter((/** @type {any} */ id) => model.entities.get(id)?.kind === 'scenario');
  const maxStates = input?.maxStates ?? EXPLORE_MAX_STATES;
  /** @type {string[]} */
  const coverage = [];
  /** @type {{scenario: string, text: string, cex: any}|null} */
  let cex = null;
  /** @type {string[]} */
  const incomplete = [];
  /** @type {string[]} */
  const notRun = [];
  let explored = false;
  let ran = 0;
  let vacuous = true;
  /** @type {string[]} */
  const vacuousWhy = [];
  for (const sid of ids) {
    /** @type {any} */
    let trace;
    try { trace = runScenarioOnce(model, sid); } catch { continue; }
    ran++;
    const why = otherRuns(model, trace);
    const trig = triggerOn(model, ev, trace);
    if (!why.length) {
      coverage.push(`Scenario "${sid}" has one run (no faults, draws or simultaneous deliveries), so its scripted run is every run.`);
    } else {
      const { job, result, error } = explorationOf(model, input?.results, sid, claimId, null, maxStates);
      const others = `besides the scripted run, ${list(why)}`;
      if (!job) {
        notRun.push(`scenario "${sid}" has other runs (${others}) and the explorer cannot check the claim there: ${error}`);
        coverage.push(`Scenario "${sid}" has other runs (${others}); only its scripted run was checked.`);
      } else if (!result) {
        notRun.push(`scenario "${sid}" has other runs (${others}) and no exploration of them was run`);
        coverage.push(`Scenario "${sid}" has other runs (${others}); only its scripted run was checked.`);
      } else if (result.verdict === 'counterexample') {
        const c = explainedCounterexample(model, job, result);
        if (!cex) cex = { scenario: sid, text: c.explanation, cex: c };
        coverage.push(`Scenario "${sid}" has other runs (${others}); the bounded explorer of exegra prove found one that violates the claim.`);
      } else if (result.verdict === 'holds') {
        explored = true;
        coverage.push(`Scenario "${sid}" has other runs (${others}); the explorer of exegra prove checked every one: ${plural(result.states ?? 0, 'state', 'states')} visited and the frontier emptied within ${plural(job.args.bound, 'step', 'steps')} (exhaustive for this scenario).`);
      } else {
        const stop = result.verdict === 'error' ? `the explorer refused it: ${result.error}`
          : result.reason === 'time' ? `the time budget (${result.timeoutMs ?? '?'} ms) ran out`
            : result.reason === 'bound' ? `runs were still going after ${plural(job.args.bound, 'step', 'steps')}`
              : `the state budget (${maxStates}) was reached or a draw has more values than the explorer tries`;
        const at = typeof result.states === 'number' ? ` at ${plural(result.states, 'state', 'states')}` : '';
        incomplete.push(`scenario "${sid}": checked on one run; exploration of its other runs (${others}) incomplete${at}: ${stop}`);
        coverage.push(`Scenario "${sid}" has other runs (${others}); their exploration stopped${at} before it was complete (${stop}), so the result is bounded, not exhaustive.`);
      }
    }
    // The trigger: reached in the scripted run, or in a run the explorer found.
    if (trig.reached !== false) { vacuous = false; continue; }
    if (why.length && trig.probes?.length) {
      const probes = trig.probes.map((pr) => explorationOf(model, input?.results, sid, claimId, pr, maxStates).result);
      if (probes.some((r) => r?.verdict === 'counterexample' && Array.isArray(r.steps) && r.steps.length > 0)) { vacuous = false; continue; }
      const all = probes.every((r) => r?.verdict === 'holds');
      vacuousWhy.push(`in scenario "${sid}" ${trig.why}${all ? ', in the scripted run and in every state the explorer reached' : ' in the scripted run (its other runs were not all explored)'}`);
    } else {
      vacuousWhy.push(`in scenario "${sid}" ${trig.why}`);
    }
  }
  if (!ran) return res;
  if (!vacuousWhy.length) vacuous = false;

  /** @type {Qualifiers['negatives']} */
  const kinds = [];
  for (const n of /** @type {NegativeRun[]} */ (res.negatives ?? [])) {
    n.kind = negativeKind(model, ev, n.faults);
    if (n.violated) kinds.push(n.kind);
  }
  /** @type {Qualifiers} */
  const qualifiers = {
    exploration: cex ? 'counterexample' : incomplete.length ? 'incomplete' : notRun.length ? 'not-run' : explored ? 'holds' : 'single',
    vacuous, negatives: kinds,
  };
  // Every run covered: the scripted-trace caveat no longer describes the result.
  const every = !cex && !incomplete.length && !notRun.length;
  const base = every ? String(res.scope).replace(' This is a check of these traces, not of all possible executions.', '') : res.scope;
  const scope = `${base} ${coverage.join(' ')}`.trim();
  if (every && explored && res.outcome === 'pass') res = { ...res, explanation: String(res.explanation).replace(' Other executions, faults or inputs were not examined.', ' The other runs of the scenarios (fault subsets, delays, orders of simultaneous deliveries) were explored as the scope says.') };
  const only = defectOnlyTransitions(model, ev) ?? [];
  /** @type {Record<string, {explanation: string, counterexample?: any}>} */
  const texts = {
    'explored-counterexample': cex ? {
      explanation: res.outcome === 'fail' ? `${res.explanation} The bounded explorer of exegra prove also finds a violating run of scenario "${cex.scenario}": ${cex.text}`
        : `The scripted run${ids.length === 1 ? '' : 's'} did not show it, but another run of scenario "${cex.scenario}" violates the claim, found by the bounded explorer of exegra prove: ${cex.text}`,
      counterexample: res.outcome === 'fail' && res.counterexample ? res.counterexample : { summary: `${cex.text}${cex.cex.stepList.length ? ` Run: ${cex.cex.stepList.join('; ')}.` : ''}`, entities: [...(res.selected ?? [])], scenario: cex.scenario, stepIndex: Math.max(0, cex.cex.stepCount - 1), run: cex.cex.stepList },
    } : { explanation: '' },
    vacuous: { explanation: `Vacuous: ${vacuousWhy.join('; ')}. The claim held only because what it is about never happened, so it is not reported as verified. ${res.explanation}` },
    'weak-negatives': { explanation: `${res.explanation} Weak: every negative that broke it only enables the defect transition${only.length === 1 ? '' : 's'} ${list(only.map((t) => `"${t}"`))}, the only way the claim can be violated in its scenarios; without that hand-written defect no run can violate it, so the check shows the model is consistent with itself, not that its protection works. A negative with an environmental fault (a drop, delay, duplicate, crash) or a modelled mechanism that can produce the bad state would make it evidence.` },
    'exploration-incomplete': { explanation: `Not verified: ${incomplete.join('; ')}. ${res.explanation}` },
    'not-explored': { explanation: `Not verified: ${notRun.join('; ')}. ${res.explanation}` },
  };
  return { ...res, scope, qualifiers, qualifierTexts: texts };
}
