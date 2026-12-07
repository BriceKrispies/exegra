// Replay claims: a trace recorded outside Exegra replayed through the behaviours (docs/claims-and-evidence.md,
// "Replay claims").

import { loadRecordedTrace, mapTraceRows, mutateTrace } from '../recorded-trace.js';
import { replayRecordedTrace } from '../replay.js';
import { runNegativeRuns, weakOf } from './negatives.js';
import { checkTrace } from './check-trace.js';
import { REPLAY } from './types.js';
import { unique, list, plural } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').Counterexample} Counterexample */
/** @typedef {import('./types.js').NegativeRun} NegativeRun */

/**
 * The state-invariant and temporal claims that list the replayed scenario, evaluated on the replay's trace: each
 * violation with the claim, the recorded row (null for the initial configuration) and why. A replay through a list of
 * behaviours has no scenario, so no claim lists it.
 * @param {Model} model @param {any} trace
 * @returns {{claimId: string, index: number|null, explanation: string}[]}
 */
export function replayClaimViolations(model, trace) {
  if (!model.entities.get(trace?.scenarioId)) return [];
  return checkTrace(model, trace)
    .filter((c) => !c.automatic && !c.holds && !c.pending)
    .map((c) => ({ claimId: c.claimId, index: typeof c.stepIndex === 'number' && c.stepIndex >= 0 ? c.stepIndex : null, explanation: c.explanation }));
}

/**
 * The timing options of a replay from a replays claim's parameters (tolerance, timeScale, untimed), or why they are
 * unusable. @param {any} ev
 * @returns {{ok: true, opts: {tolerance?: number, timeScale?: number, untimed?: boolean}} | {ok: false, explanation: string}}
 */
export function replayTimingOpts(ev) {
  /** @type {{tolerance?: number, timeScale?: number, untimed?: boolean}} */
  const opts = {};
  if (ev.tolerance !== undefined) {
    if (!(typeof ev.tolerance === 'number' && Number.isFinite(ev.tolerance) && ev.tolerance >= 0)) return { ok: false, explanation: `The tolerance must be a number of at least 0, not ${JSON.stringify(ev.tolerance)}.` };
    opts.tolerance = ev.tolerance;
  }
  if (ev.timeScale !== undefined) {
    if (!(typeof ev.timeScale === 'number' && Number.isFinite(ev.timeScale) && ev.timeScale > 0)) return { ok: false, explanation: `The timeScale must be a positive number (recorded time units per model tick), not ${JSON.stringify(ev.timeScale)}.` };
    opts.timeScale = ev.timeScale;
  }
  if (ev.untimed === true) opts.untimed = true;
  return { ok: true, opts };
}

/**
 * A replays claim: a trace recorded outside Exegra, named by its digest, replayed through the behaviours
 * (src/core/replay.js), its times checked against the model's delays, and the state-invariant and temporal claims that
 * list the scenario evaluated on the replay. Verified only when it replays without a divergence or a violated claim and
 * each negative diverges or violates one: the recording changed on purpose ({mutate}), or the recording as it is
 * replayed through the model with defects enabled ({faults}: a wrong variant the recording refutes). A file that is missing or not the one the
 * digest names decides nothing.
 * @param {Model} model @param {any} ev
 */
export function evaluateReplaysClaim(model, ev) {
  const target = typeof ev.scenario === 'string' ? { scenario: ev.scenario } : { behaviors: (Array.isArray(ev.behaviors) ? ev.behaviors : [ev.behaviors]).filter((/** @type {any} */ b) => typeof b === 'string') };
  const over = target.scenario ? `scenario "${target.scenario}"` : list((target.behaviors ?? []).map((b) => `"${b}"`));
  const file = typeof ev.trace?.file === 'string' ? ev.trace.file : '?';
  const selected = unique([...(target.scenario ? [target.scenario] : []), ...(target.behaviors ?? [])]);
  const scope = `Replayed the recorded trace ${file} through ${over}, one recorded event at a time. This checks that recording, not all executions.`;
  const base = { evaluator: REPLAY, scope, selected };
  const loaded = loadRecordedTrace(ev.trace);
  if (!loaded.ok) return { ...base, outcome: 'undecided', explanation: loaded.explanation };
  const mapped = mapTraceRows(loaded.rows, ev.eventMap);
  if (mapped.problems.length) return { ...base, outcome: 'undecided', explanation: `The event map is malformed: ${mapped.problems.join('; ')}.` };
  if (!mapped.rows.length) return { ...base, outcome: 'undecided', vacuous: true, explanation: `No event of the recorded trace ${file} is mapped, so nothing was replayed.` };
  const timingOpts = replayTimingOpts(ev);
  if (!timingOpts.ok) return { ...base, outcome: 'undecided', explanation: timingOpts.explanation };
  const opts = { bound: Number.isInteger(ev.bound) && ev.bound > 0 ? ev.bound : undefined, open: ev.open === true, ...timingOpts.opts };
  const violationText = (/** @type {any} */ v, rows = mapped.rows) => {
    const row = v.index === null ? null : rows[v.index];
    return `claim ${v.claimId} is violated ${row ? `at recorded event ${v.index} (${row.event} at ${row.time})` : 'in the initial configuration'}: ${String(v.explanation).replace(/.$/, '')}`;
  };
  const why = (/** @type {any} */ d, rows = mapped.rows) => {
    const row = rows[d.stepIndex];
    return `recorded event ${d.stepIndex} (${row ? `${row.event} at ${row.time}` : d.event}): ${d.kind}: ${String(d.explanation).replace(/\.$/, '')}`;
  };
  /** @type {any} */
  let main;
  try { main = replayRecordedTrace(model, target, mapped.rows, opts); } catch (e) { return { ...base, outcome: 'undecided', explanation: `The recorded trace could not be replayed: ${/** @type {Error} */ (e).message}` }; }
  const skipped = mapped.skipped ? ` ${plural(mapped.skipped, 'recorded row was', 'recorded rows were')} not mapped and not replayed.` : '';
  if (main.first) {
    const d = main.first;
    /** @type {Counterexample} */
    const counter = { summary: `The recorded trace ${file} diverges at ${why(d)}`, entities: unique([d.event, ...(d.behavior ? [d.behavior] : []), ...(d.transition ? [d.transition] : [])]), stepIndex: d.stepIndex, reason: d.kind };
    if (target.scenario) counter.scenario = target.scenario;
    const more = main.divergences.length > 1 ? ` ${plural(main.divergences.length - 1, 'further divergence follows', 'further divergences follow')}.` : '';
    return { ...base, outcome: 'fail', counterexample: counter, explanation: `${counter.summary}.${more}${skipped}` };
  }
  const violations = target.scenario ? replayClaimViolations(model, main.trace) : [];
  if (violations.length) {
    const v = violations[0];
    /** @type {Counterexample} */
    const counter = { summary: `The recorded trace ${file} replays, but ${violationText(v)}`, entities: [v.claimId], reason: 'claim-violated' };
    if (v.index !== null) counter.stepIndex = v.index;
    if (target.scenario) counter.scenario = target.scenario;
    const more = violations.length > 1 ? ` ${plural(violations.length - 1, 'further claim is', 'further claims are')} violated.` : '';
    return { ...base, outcome: 'fail', counterexample: counter, explanation: `${counter.summary}.${more}${skipped}` };
  }
  const untimedNote = main.timing?.checked ? '' : ` Time was not checked: ${main.timing?.reason}.`;
  const negs = runNegativeRuns(Array.isArray(ev.negatives) ? ev.negatives : [], {
    prepare: (n) => {
      // A wrong variant: the model with the named defects enabled must be refuted by the recording as it is.
      if (n && typeof n === 'object' && Array.isArray(n.faults)) {
        const faults = n.faults.filter((/** @type {any} */ f) => typeof f === 'string');
        return { ok: { rows: mapped.rows, label: `the model with ${list(faults.map((f) => `"${f}"`))}`, faults } };
      }
      const mt = mutateTrace(mapped.rows, n?.mutate);
      const label = mt.ok ? mt.text : 'an unusable mutation';
      if (!mt.ok) return { skip: { scenario: target.scenario ?? '', faults: [], violated: false, outcome: 'not-run', explanation: `${label}: ${mt.explanation}` } };
      return { ok: { rows: mt.rows, label } };
    },
    run: (n, { rows, faults }) => {
      const nr = replayRecordedTrace(model, target, rows, faults ? { ...opts, faults } : opts);
      return { ...nr, violations: !nr.first && target.scenario ? replayClaimViolations(model, nr.trace) : [] };
    },
    notRun: (n, { label }, e) => ({ scenario: target.scenario ?? '', faults: [], violated: false, outcome: 'not-run', explanation: `${label}: it could not be replayed: ${e.message}` }),
    judge: (n, { rows, label, faults }, nr) => {
      const broke = !!nr.first || nr.violations.length > 0;
      /** @type {NegativeRun} */
      const neg = { scenario: target.scenario ?? '', faults: faults ?? [], violated: broke, outcome: broke ? 'diverged' : 'replayed', explanation: nr.first ? `${label}: diverges at ${why(nr.first, rows)}` : nr.violations.length ? `${label}: replays, but ${violationText(nr.violations[0], rows)}` : `${label}: replays without a divergence` };
      if (nr.first) neg.stepIndex = nr.first.stepIndex;
      return neg;
    },
  });
  const held = `All ${plural(mapped.rows.length, 'recorded event', 'recorded events')} of ${file} replayed through ${over} without a divergence.${skipped}${untimedNote}`;
  if (!negs.length) return { ...base, outcome: 'undecided', negatives: [], explanation: `${held} But the claim declares no negative, so nothing shows this replay can fail; add a changed recording that must diverge (evaluate.negatives).` };
  const weak = weakOf(negs);
  if (weak.length) return { ...base, outcome: 'undecided', negatives: negs, weak, explanation: `${held} But a negative did not diverge: ${weak.map((n) => n.explanation).join('; ')}.` };
  return { ...base, outcome: 'pass', negatives: negs, explanation: `${held} Each of its ${plural(negs.length, 'negative', 'negatives')} diverged: ${negs.map((n) => n.explanation).join('; ')}.` };
}
