// Replay claims: a trace recorded outside Exegra replayed through the behaviours (docs/claims-and-evidence.md,
// "Replay claims").

import { loadRecordedTrace, mapTraceRows, mutateTrace } from '../recorded-trace.js';
import { replayRecordedTrace } from '../replay.js';
import { runNegativeRuns, weakOf } from './negatives.js';
import { REPLAY } from './types.js';
import { unique, list, plural } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').Counterexample} Counterexample */
/** @typedef {import('./types.js').NegativeRun} NegativeRun */

/**
 * A replays claim: a trace recorded outside Exegra, named by its digest, replayed through the behaviours
 * (src/core/replay.js). Verified only when it replays without a divergence and each negative, the recording changed
 * on purpose, diverges. A file that is missing or not the one the digest names decides nothing.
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
  const opts = { bound: Number.isInteger(ev.bound) && ev.bound > 0 ? ev.bound : undefined, open: ev.open === true };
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
  const negs = runNegativeRuns(Array.isArray(ev.negatives) ? ev.negatives : [], {
    prepare: (n) => {
      const mt = mutateTrace(mapped.rows, n?.mutate);
      const label = mt.ok ? mt.text : 'an unusable mutation';
      if (!mt.ok) return { skip: { scenario: target.scenario ?? '', faults: [], violated: false, outcome: 'not-run', explanation: `${label}: ${mt.explanation}` } };
      return { ok: { rows: mt.rows, label } };
    },
    run: (n, { rows }) => replayRecordedTrace(model, target, rows, opts),
    notRun: (n, { label }, e) => ({ scenario: target.scenario ?? '', faults: [], violated: false, outcome: 'not-run', explanation: `${label}: it could not be replayed: ${e.message}` }),
    judge: (n, { rows, label }, nr) => {
      /** @type {NegativeRun} */
      const neg = { scenario: target.scenario ?? '', faults: [], violated: !!nr.first, outcome: nr.first ? 'diverged' : 'replayed', explanation: nr.first ? `${label}: diverges at ${why(nr.first, rows)}` : `${label}: replays without a divergence` };
      if (nr.first) neg.stepIndex = nr.first.stepIndex;
      return neg;
    },
  });
  const held = `All ${plural(mapped.rows.length, 'recorded event', 'recorded events')} of ${file} replayed through ${over} without a divergence.${skipped}`;
  if (!negs.length) return { ...base, outcome: 'undecided', negatives: [], explanation: `${held} But the claim declares no negative, so nothing shows this replay can fail; add a changed recording that must diverge (evaluate.negatives).` };
  const weak = weakOf(negs);
  if (weak.length) return { ...base, outcome: 'undecided', negatives: negs, weak, explanation: `${held} But a negative did not diverge: ${weak.map((n) => n.explanation).join('; ')}.` };
  return { ...base, outcome: 'pass', negatives: negs, explanation: `${held} Each of its ${plural(negs.length, 'negative', 'negatives')} diverged: ${negs.map((n) => n.explanation).join('; ')}.` };
}
