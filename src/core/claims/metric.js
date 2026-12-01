// Metric claims (docs/simulation.md, "Claims over metrics"): seeded runs tested statistically.

import { engineInput, runEngineText } from '../engine.js';
import { calibrate, evaluateMetricClaim, quantileKey } from '../metric-claims.js';
import { parseRational } from '../metric-stats.js';
import { durationIn } from '../time-units.js';
import { uncalibratedFor, parameterText } from '../parameter-sources.js';
import { weakOf } from './negatives.js';
import { METRIC } from './types.js';

/** @typedef {import('../types.js').Model} Model */

/**
 * A metric-bound claim: each listed scenario (a format-2 scenario) runs N times with the run
 * seeds of the claim's seed, through the engine, and the per-run statistic is tested by the exact
 * binomial test or the sign-test interval (src/core/metric-claims.js). A bound written as a
 * duration is converted to the base unit of the first scenario. The results become statistical
 * facts (metricVerdictInput); Lean decides `model-holds`, `violated` or `inconclusive`, never verified.
 * Each calibration (calibratedBy) compares the model's runs of its scenario with a recorded measurement file, as the
 * shell read it (`measurements`, keyed by the path the calibration names); one that does not pass leaves the claim
 * inconclusive.
 * @param {Model} model @param {any} ev @param {Record<string, import('../metric-claims.js').MeasurementFile>} [measurements]
 * @param {string} [claimId] named in the errors of the window parameters
 */
export function evaluateMetricBound(model, ev, measurements, claimId = 'metric-bound') {
  const sids = Array.isArray(ev.scenarios) ? ev.scenarios : [ev.scenarios];
  /** The windows the runs measure beyond the scenario window (metrics.windows); set once the unit is known. @type {{from: number, until: number}[]} */
  let windows = [];
  /** @param {string} sid @param {string[]} extra */
  const inputOf = (sid, extra) => {
    const sc = /** @type {any} */ (model.entities.get(sid));
    const own = Array.isArray(sc?.data?.faults) ? sc.data.faults : [];
    const d = sc?.data ?? {};
    if (!((Array.isArray(d.workloads) && d.workloads.length) || d.seed !== undefined || d.horizon !== undefined)) {
      throw new Error(`Scenario "${sid}" is not a format-2 scenario: it declares no workloads, seed or horizon.`);
    }
    const input = /** @type {any} */ (engineInput(model, sid, [...own, ...extra]));
    const st = String(ev.metric?.statistic ?? '');
    if (/^p\d/.test(st)) {
      const qs = input.metrics?.quantiles ?? ['0.5', '0.9', '0.99'];
      input.metrics = { ...(input.metrics ?? {}), quantiles: [...new Set([...qs, quantileKey(st)])] };
    }
    if (windows.length) input.metrics = { ...(input.metrics ?? {}), windows };
    return input;
  };
  const first = inputOf(sids[0], []);
  const unit = first.time.unit;
  /** @param {any} v */
  const num = (v) => (typeof v === 'string' && /[a-z]$/.test(v.trim()) ? String(durationIn(v, unit, 'bound')) : String(v));
  /** @param {any} v @param {string} what */
  const time = (v, what) => {
    if (typeof v === 'number') return v;
    if (typeof v === 'string' && /[a-z]$/.test(v.trim())) return durationIn(v, unit, what);
    throw new Error(`Claim "${claimId}": ${what} "${v}" is neither a duration nor a number (a phase window is not built).`);
  };
  /** @param {any} w @param {string} what */
  const windowOf = (w, what) => {
    if (!w || typeof w !== 'object' || Array.isArray(w)) throw new Error(`Claim "${claimId}": ${what} must be {from, until} (a phase window is not built).`);
    const from = time(w.from, `${what}.from`);
    const until = time(w.until, `${what}.until`);
    if (!(from < until)) throw new Error(`Claim "${claimId}": ${what} must have from below until.`);
    return { from, until };
  };
  const claimWindow = ev.window === undefined ? undefined : windowOf(ev.window, 'window');
  const relWindow = ev.relativeTo?.window === undefined ? undefined : windowOf(ev.relativeTo.window, 'relativeTo.window');
  // Windows are listed once for every input: index 0 the claim's, then the relative metric's own window.
  windows = [];
  const windowIndex = claimWindow ? windows.push(claimWindow) - 1 : undefined;
  const relIndex = relWindow ? windows.push(relWindow) - 1 : windowIndex;
  const claim = {
    metric: ev.metric, op: ev.op, bound: ev.bound === undefined ? undefined : num(ev.bound),
    approx: ev.approx ? { value: num(ev.approx.value), tolerance: String(ev.approx.tolerance) } : undefined,
    runs: Number(ev.runs ?? 59), fraction: ev.fraction ?? '0.95', confidence: ev.confidence ?? '0.95', seed: String(ev.seed ?? '0'),
    windowIndex,
    relativeTo: ev.relativeTo === undefined ? undefined : { metric: ev.relativeTo.metric, windowIndex: relIndex },
  };
  const run = (/** @type {string} */ text) => JSON.parse(runEngineText(text));
  const neg = (/** @type {any[]} */ xs) => (Array.isArray(xs) ? xs : []).map((n) => inputOf(n.scenario, n.faults ?? []));
  const res = /** @type {any} */ (evaluateMetricClaim(run, { scenarios: sids.map((/** @type {string} */ sid) => inputOf(sid, [])), negatives: neg(ev.negatives), controlNegatives: neg(ev.controlNegatives) }, claim));
  const cals = Array.isArray(ev.calibratedBy) ? ev.calibratedBy : [];
  const calibrations = cals.map((/** @type {any} */ cal) => {
    const at = sids.indexOf(cal.scenario ?? sids[0]);
    if (at < 0) return { id: String(cal.id ?? cal.measurement), outcome: /** @type {const} */ ('unusable'), detail: `it names scenario "${cal.scenario}", which the claim does not run` };
    const s = res.scenarios[at];
    const file = measurements && typeof cal.measurement === 'string' && Object.hasOwn(measurements, cal.measurement) ? measurements[cal.measurement] : undefined;
    return calibrate(s.statistics, cal, file, { statistic: String(ev.metric?.statistic ?? ''), confidence: parseRational(claim.confidence), openStarted: s.openStarted, unit });
  });
  if (calibrations.length) res.calibrations = calibrations;
  const show = (/** @type {any} */ s, /** @type {string} */ what) => `${what}: ${s.verdict} over ${s.kept} of ${s.runs} runs${s.passes !== undefined ? ` (${s.passes} pass)` : ''}${s.leftOut ? `, ${s.leftOut} left out as underpowered` : ''}${s.underpowered > s.leftOut ? `, ${s.underpowered - s.leftOut} underpowered counted as not satisfying (${s.openStarted ? 'duplicate starts' : 'the class is not open-started'})` : ''}${s.truncated ? `, ${s.truncated} truncated` : ''}${s.summary ? `; per run min ${s.summary.min}, median ${s.summary.median}, max ${s.summary.max}` : ''}`;
  const parts = [
    ...res.scenarios.map((s, i) => show(s, `scenario "${sids[i]}"`)),
    ...res.negatives.map((s, i) => show(s, `negative ${i} (${ev.negatives[i].scenario} with ${ev.negatives[i].faults.join(', ')})`)),
    ...res.controlNegatives.map((s, i) => show(s, `control negative ${i} (${ev.controlNegatives[i].scenario} with ${ev.controlNegatives[i].faults.join(', ')})`)),
    ...calibrations.map((c) => `calibration "${c.id}": ${c.outcome === 'pass' ? 'passes' : c.outcome}, ${c.detail}`),
  ];
  // The assumed numbers the runs read, so the scope says what the verdict rests on when nothing calibrates it.
  const uncalibrated = uncalibratedFor(model, ev);
  const resting = uncalibrated.length ? ` Uncalibrated parameters the runs read (assumed or to be measured, no calibratedBy): ${uncalibrated.map((p) => `${parameterText(p)} of "${p.entity}" (${p.source?.kind})`).join(', ')}.` : '';
  return {
    evaluator: METRIC, result: res, claim, parts, vacuous: false, weak: weakOf(res.negatives, (/** @type {any} */ n) => n.verdict === 'fails'),
    scope: `Model only; parameters as stated. Seeded runs: N = ${claim.runs}, β = ${claim.fraction}, confidence ${claim.confidence}, base seed ${claim.seed}${ev.asOf ? `, as of ${ev.asOf}` : ''}. Never verified, never counted as evidence.${resting}`,
    selected: [...sids],
  };
}
