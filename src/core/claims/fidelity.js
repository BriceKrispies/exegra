// Fidelity claims and fitting (docs/fidelity.md, "4. Fit and hold-out"): a model's prediction of a probe's reading,
// computed by the Lean engine for each recorded run, against what the probe read on that run.
//
// A recording (exegra measure) holds runs; each run's rows carry the sizes the model reads (payload fields of the
// events the claim lists in `inputs`) and the probe readings (`measures`). The runs are split into fit runs and
// hold-out runs, disjoint by construction. `fitParameters` sets the claim's parameters (behaviour variables) by
// weighted least squares over the fit runs, in exact rational arithmetic, minimising the sum of squared relative
// errors (weights 1/m²), each rounded to the parameter's scale. `evaluateFidelity` runs the claim's scenario once per
// hold-out run, with the scenario's input steps given that run's recorded values, reads the probe's modelled
// quantity from the trace (units held of its resource after the last step, or the most held in any configuration),
// and compares it with the reading under the probe's comparison.
//
// Pure apart from the recorded-trace reader and the build provider the shell registers; the engine runs in Lean.

import { loadRecordedTrace, splitRuns } from '../recorded-trace.js';
import { engineInput, runEngine } from '../engine.js';
import { probeComparison, agrees, relativeError } from '../probes.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('../recorded-trace.js').TraceRow} TraceRow */

export const FIDELITY = 'exegra.fidelity/0.1';
export const DEFAULT_MIN_HOLDOUT = 8;

/** @type {(() => string|null)|null} */
let buildProvider = null;
/**
 * Register how the build of the measured code is read now (the command line reads src/engine/lean/build-info.json).
 * Without a provider a recording's build cannot be compared, and a fidelity claim is inconclusive.
 * @param {(() => string|null)|null} fn
 */
export function setBuildProvider(fn) { buildProvider = fn; }

// ---- exact rationals ----

/** @typedef {{n: bigint, d: bigint}} Q */
const gcd = (/** @type {bigint} */ a, /** @type {bigint} */ b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
/** @param {bigint} n @param {bigint} [d] @returns {Q} */
const q = (n, d = 1n) => { if (d < 0n) { n = -n; d = -d; } const g = gcd(n, d) || 1n; return { n: n / g, d: d / g }; };
const add = (/** @type {Q} */ a, /** @type {Q} */ b) => q(a.n * b.d + b.n * a.d, a.d * b.d);
const sub = (/** @type {Q} */ a, /** @type {Q} */ b) => q(a.n * b.d - b.n * a.d, a.d * b.d);
const mul = (/** @type {Q} */ a, /** @type {Q} */ b) => q(a.n * b.n, a.d * b.d);
const div = (/** @type {Q} */ a, /** @type {Q} */ b) => q(a.n * b.d, a.d * b.n);
/** Round half away from zero to an integer. @param {Q} a */
const round = (a) => { const twice = (2n * a.n + (a.n < 0n ? -a.d : a.d)) / (2n * a.d); return twice; };
/** A decimal text with `places` places. @param {Q} a @param {number} places */
const decimal = (a, places) => {
  const s = 10n ** BigInt(places);
  const v = round(mul(a, q(s)));
  const neg = v < 0n;
  const abs = (neg ? -v : v).toString().padStart(places + 1, '0');
  return `${neg ? '-' : ''}${abs.slice(0, abs.length - places)}${places ? `.${abs.slice(abs.length - places)}` : ''}`;
};

/**
 * Solve A x = b exactly (Gaussian elimination with rational pivots); null when A is singular.
 * @param {Q[][]} A @param {Q[]} b @returns {Q[]|null}
 */
function solve(A, b) {
  const n = b.length;
  const M = A.map((row, i) => [...row, b[i]]);
  for (let c = 0; c < n; c++) {
    const p = M.findIndex((row, r) => r >= c && row[c].n !== 0n);
    if (p < 0) return null;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < n; r++) {
      if (r === c || M[r][c].n === 0n) continue;
      const f = div(M[r][c], M[c][c]);
      for (let k = c; k <= n; k++) M[r][k] = sub(M[r][k], mul(f, M[c][k]));
    }
  }
  return M.map((row, i) => div(row[n], row[i]));
}

// ---- runs ----

/**
 * A recording's runs with what the claim reads of each: the values of the input fields, by event and field, and the
 * reading `reading` (a registry reading id; the last row of the run that carries it).
 * @param {TraceRow[]} rows @param {Record<string, string[]>} inputs @param {string} reading
 */
export function recordedRuns(rows, inputs, reading) {
  return splitRuns(rows).map(({ run, rows: rs }) => {
    /** @type {Record<string, Record<string, any>>} */
    const values = {};
    /** @type {string[]} */
    const missing = [];
    for (const [event, fields] of Object.entries(inputs)) {
      const row = rs.find((r) => r.event === event);
      values[event] = {};
      for (const f of fields) {
        if (row && Object.hasOwn(row.payload, f)) values[event][f] = row.payload[f];
        else missing.push(`${event}.${f}`);
      }
    }
    const withReading = rs.filter((r) => r.measures && typeof r.measures[reading] === 'number');
    const measured = withReading.length ? /** @type {number} */ (withReading[withReading.length - 1].measures?.[reading]) : null;
    return { run, values, measured, missing };
  });
}

/**
 * The fit and hold-out runs: explicit lists of run ids, or every `every`-th run from offset `holdout` (default every
 * 2nd from offset 1, in the order the runs first appear in the recording) held out and the others fitted on.
 * @param {string[]} runIds @param {any} ev
 * @returns {{ok: true, fit: string[], holdout: string[]} | {ok: false, explanation: string}}
 */
export function splitFit(runIds, ev) {
  if (Array.isArray(ev.fit) || Array.isArray(ev.holdout)) {
    const fit = Array.isArray(ev.fit) ? ev.fit.filter((/** @type {any} */ x) => typeof x === 'string') : [];
    const holdout = Array.isArray(ev.holdout) ? ev.holdout.filter((/** @type {any} */ x) => typeof x === 'string') : [];
    const both = fit.filter((/** @type {string} */ x) => holdout.includes(x));
    if (both.length) return { ok: false, explanation: `The runs ${both.join(', ')} are listed both to fit on and to hold out: a hold-out run must never be fitted on.` };
    const unknown = [...fit, ...holdout].filter((x) => !runIds.includes(x));
    if (unknown.length) return { ok: false, explanation: `The runs ${unknown.join(', ')} are not in the recording.` };
    return { ok: true, fit, holdout };
  }
  const split = ev.split && typeof ev.split === 'object' ? ev.split : {};
  // A rule fixed before the hold-out runs exist: every run whose id contains one of the strings is held out, every
  // other run is fitted on. Runs recorded later (another system, fault variants) are then held out by construction.
  if (Array.isArray(split.holdoutMatching)) {
    const keys = split.holdoutMatching.filter((/** @type {any} */ x) => typeof x === 'string' && x.length);
    if (!keys.length) return { ok: false, explanation: 'split.holdoutMatching lists no strings.' };
    const held = (/** @type {string} */ id) => keys.some((/** @type {string} */ k) => id.includes(k));
    return { ok: true, fit: runIds.filter((id) => !held(id)), holdout: runIds.filter(held) };
  }
  const every = Number.isInteger(split.every) && split.every >= 2 ? split.every : 2;
  const off = Number.isInteger(split.holdout) && split.holdout >= 0 && split.holdout < every ? split.holdout : 1;
  return { ok: true, fit: runIds.filter((_, i) => i % every !== off), holdout: runIds.filter((_, i) => i % every === off) };
}

/**
 * The value of a parameter's feature on a run: 1 for "1", else the named input field (`<event>.<field>`, or a bare
 * field name found on any input event of the run).
 * @param {string} feature @param {Record<string, Record<string, any>>} values @returns {number|null}
 */
function featureOf(feature, values) {
  if (feature === '1') return 1;
  const dot = feature.indexOf('.');
  if (dot > 0) { const v = values[feature.slice(0, dot)]?.[feature.slice(dot + 1)]; return typeof v === 'number' ? v : null; }
  for (const fields of Object.values(values)) if (typeof fields[feature] === 'number') return fields[feature];
  return null;
}

/**
 * Fit the claim's parameters on its fit runs. Each parameter is {behavior, variable, feature, scale}: the model is
 * read as linear, prediction = Σ (variable / scale) · feature, and the variables are chosen by exact weighted least
 * squares (weights 1/m²), then rounded to integers. The fit never reads a hold-out run.
 * @param {Model} model @param {any} ev
 */
export function fitParameters(model, ev) {
  const loaded = loadRecordedTrace(ev.measurement);
  if (!loaded.ok) return { ok: false, explanation: loaded.explanation };
  const params = Array.isArray(ev.parameters) ? ev.parameters : [];
  if (!params.length) return { ok: false, explanation: 'The claim lists no parameters to fit.' };
  const probe = model.entities.get(ev.probe);
  const reads = probe?.kind === 'probe' ? /** @type {any} */ (probe.data).reads : undefined;
  if (typeof reads !== 'string') return { ok: false, explanation: `"${ev.probe}" is not a probe of the specification.` };
  const runs = recordedRuns(loaded.rows, ev.inputs ?? {}, reads);
  const split = splitFit(runs.map((r) => r.run), ev);
  if (!split.ok) return { ok: false, explanation: split.explanation };
  const fitRuns = runs.filter((r) => split.fit.includes(r.run) && typeof r.measured === 'number' && r.measured > 0);
  if (fitRuns.length < params.length) return { ok: false, explanation: `${fitRuns.length} fit runs carry a reading of ${ev.probe}; fitting ${params.length} parameters needs at least as many.` };
  const k = params.length;
  /** @type {Q[][]} */
  const AtA = Array.from({ length: k }, () => Array.from({ length: k }, () => q(0n)));
  /** @type {Q[]} */
  const Atb = Array.from({ length: k }, () => q(0n));
  for (const r of fitRuns) {
    const xs = params.map((/** @type {any} */ p) => featureOf(String(p.feature ?? '1'), r.values));
    const bad = xs.findIndex((x) => x === null || !Number.isInteger(x));
    if (bad >= 0) return { ok: false, explanation: `Run ${r.run} has no whole-number value of the feature "${params[bad].feature}".` };
    const m = BigInt(/** @type {number} */ (r.measured));
    const w = q(1n, m * m);
    for (let i = 0; i < k; i++) {
      Atb[i] = add(Atb[i], mul(w, q(BigInt(/** @type {number} */ (xs[i])) * m)));
      for (let j = 0; j < k; j++) AtA[i][j] = add(AtA[i][j], mul(w, q(BigInt(/** @type {number} */ (xs[i])) * BigInt(/** @type {number} */ (xs[j])))));
    }
  }
  const beta = solve(AtA, Atb);
  if (!beta) return { ok: false, explanation: 'The fit is singular: the features do not vary independently over the fit runs.' };
  const values = params.map((/** @type {any} */ p, /** @type {number} */ i) => {
    const scale = Number.isInteger(p.scale) && p.scale >= 1 ? p.scale : 1;
    // `also` lists further {behavior, variable} that take the same value: the same coefficient at another level of
    // the model (docs/fidelity.md, 5), so a refinement does not re-fit what its abstraction fitted.
    const also = Array.isArray(p.also) ? p.also.filter((/** @type {any} */ a) => a && typeof a.behavior === 'string' && typeof a.variable === 'string').map((/** @type {any} */ a) => ({ behavior: a.behavior, variable: a.variable })) : [];
    return { behavior: p.behavior, variable: p.variable, also, feature: String(p.feature ?? '1'), scale, coefficient: decimal(beta[i], 6), value: Number(round(mul(beta[i], q(BigInt(scale))))) };
  });
  return { ok: true, file: loaded.file, digest: loaded.digest, fitRuns: fitRuns.map((r) => r.run), holdoutRuns: split.holdout, values };
}

/**
 * The units of a resource held in a trace configuration (null when the resource is not in it).
 * @param {any} config @param {string} resource
 */
function heldIn(config, resource) {
  const st = config?.resources?.[resource];
  if (!st || !Array.isArray(st.held)) return null;
  return st.held.reduce((/** @type {number} */ a, /** @type {any} */ h) => a + (typeof h.units === 'number' ? h.units : 0), 0);
}

/**
 * The model's reading for one run: the scenario's engine input with each input step's listed fields replaced by the
 * run's recorded values, run by the Lean engine; then the held units of `resource` after the last step (held) or the
 * most held in any configuration of the trace (max-held).
 * @param {any} baseInput @param {Record<string, Record<string, any>>} values @param {string} resource @param {string} reading
 */
export function predictRun(baseInput, values, resource, reading) {
  const input = JSON.parse(JSON.stringify(baseInput));
  for (const step of input.scenario?.steps ?? []) {
    const v = values[step.event];
    if (v) step.payload = { ...(step.payload ?? {}), ...v };
  }
  const trace = runEngine(input);
  if (trace.outcome === 'error') {
    const err = (trace.steps ?? []).find((/** @type {any} */ s) => s.error)?.error?.message ?? 'the run failed';
    throw new Error(err);
  }
  const configs = [trace.initial, ...(trace.steps ?? []).map((/** @type {any} */ s) => s.config)];
  const helds = configs.map((c) => heldIn(c, resource)).filter((x) => x !== null);
  if (!helds.length) throw new Error(`Resource "${resource}" is not in the scenario's runs.`);
  return reading === 'max-held' ? Math.max(.../** @type {number[]} */ (helds)) : /** @type {number} */ (helds[helds.length - 1]);
}

/**
 * A fidelity claim. Supported (a pass, about the implementation) when every hold-out run's prediction agrees with its
 * reading; violated with the first run that does not; undecided for a missing or changed recording, a recording of
 * another build, a fit run used as a hold-out run, or too few hold-out runs.
 * @param {Model} model @param {any} ev
 */
export function evaluateFidelity(model, ev) {
  const file = typeof ev.measurement?.file === 'string' ? ev.measurement.file : '?';
  const probe = model.entities.get(ev.probe);
  const base = { evaluator: FIDELITY, selected: [ev.probe, ev.scenario].filter((x) => typeof x === 'string') };
  const scope = `Compared the model's prediction of probe ${ev.probe}, computed by the Lean engine running scenario ${ev.scenario} once per hold-out run, with the readings recorded in ${file}. This is evidence about the measured build on the measured inputs, never a proof.`;
  const undecided = (/** @type {string} */ explanation) => ({ ...base, outcome: 'undecided', scope, explanation });
  if (probe?.kind !== 'probe') return undecided(`"${ev.probe}" is not a probe of the specification.`);
  const pd = /** @type {any} */ (probe.data);
  const resource = pd.models?.resource;
  const reading = pd.models?.reading;
  const cmp = probeComparison(pd.comparison ?? 'exact');
  if (!cmp || typeof resource !== 'string') return undecided(`Probe ${probe.id} states no usable comparison or resource.`);
  const loaded = loadRecordedTrace(ev.measurement);
  if (!loaded.ok) return undecided(loaded.explanation);
  const recordedBuild = loaded.header?.build ?? null;
  const currentBuild = buildProvider ? buildProvider() : null;
  if (!recordedBuild) return undecided(`The recording ${file} does not name the build it measured.`);
  if (!currentBuild) return undecided('The build of the measured code cannot be read here, so the recording cannot be tied to it.');
  if (recordedBuild !== currentBuild) return undecided(`The recording ${file} measured build ${recordedBuild.slice(0, 12)}, but the current build is ${currentBuild.slice(0, 12)}: measure again (exegra measure) and record the new digest.`);
  // Provenance of the coefficients: the variables the claim lists must be exactly what the fit of its fit runs gives,
  // or a hold-out verdict would judge coefficients chosen with the hold-out runs in view (hand-tuned or stale).
  if (Array.isArray(ev.parameters) && ev.parameters.length) {
    const fitted = fitParameters(model, ev);
    if (!fitted.ok) return undecided(`The claim's parameters cannot be fitted: ${fitted.explanation}`);
    for (const v of fitted.values ?? []) {
      for (const t of [v, ...(v.also ?? [])]) {
        const b = model.entities.get(t.behavior);
        const vars = b?.kind === 'behavior' ? /** @type {any} */ (b.data).variables ?? [] : [];
        const now = vars.find((/** @type {any} */ x) => x && x.name === t.variable)?.initial;
        if (now !== v.value) return undecided(`${t.behavior}.${t.variable} is ${now === undefined ? 'missing' : now}, but the fit of the ${fitted.fitRuns?.length ?? 0} fit runs gives ${v.value}: the coefficients are not the fit, so the hold-out runs would not be held out. Run exegra fit on this claim and apply its operations.`);
      }
    }
  }
  // The recording keys readings by the registry's reading id; the probe binds that reading to the model.
  const runs = recordedRuns(loaded.rows, ev.inputs ?? {}, pd.reads);
  const split = splitFit(runs.map((r) => r.run), ev);
  if (!split.ok) return undecided(split.explanation);
  const minHoldout = Number.isInteger(ev.minHoldout) && ev.minHoldout >= 1 ? ev.minHoldout : DEFAULT_MIN_HOLDOUT;
  const holdout = runs.filter((r) => split.holdout.includes(r.run));
  if (holdout.length < minHoldout) return undecided(`${holdout.length} hold-out run${holdout.length === 1 ? '' : 's'}, fewer than the ${minHoldout} the claim needs.`);
  const incomplete = holdout.filter((r) => r.missing.length || typeof r.measured !== 'number');
  if (incomplete.length) return undecided(`Hold-out run ${incomplete[0].run} lacks ${incomplete[0].missing.length ? incomplete[0].missing.join(', ') : `a reading of ${ev.probe}`}.`);
  // The range of each input over the fit runs: a hold-out run outside it is an extrapolation, flagged.
  const fitRuns = runs.filter((r) => split.fit.includes(r.run));
  /** @type {Record<string, [number, number]>} */
  const ranges = {};
  for (const r of fitRuns) for (const [e, fs] of Object.entries(r.values)) for (const [f, v] of Object.entries(fs)) {
    if (typeof v !== 'number') continue;
    const k = `${e}.${f}`;
    ranges[k] = ranges[k] ? [Math.min(ranges[k][0], v), Math.max(ranges[k][1], v)] : [v, v];
  }
  let baseInput;
  try { baseInput = engineInput(model, ev.scenario, []); } catch (e) { return undecided(`Scenario ${ev.scenario} could not be lowered: ${/** @type {Error} */ (e).message}`); }
  /** @param {typeof runs[number]} r @param {boolean} flagRange */
  const judge = (r, flagRange) => {
    const predicted = predictRun(baseInput, r.values, resource, reading);
    const measured = /** @type {number} */ (r.measured);
    const extrapolated = flagRange && Object.entries(r.values).some(([e, fs]) => Object.entries(fs).some(([f, v]) => { const g = ranges[`${e}.${f}`]; return typeof v === 'number' && (!g || v < g[0] || v > g[1]); }));
    return { run: r.run, predicted, measured, relativeError: relativeError(measured, predicted), agrees: agrees(cmp, measured, predicted), extrapolated, inputs: r.values };
  };
  const results = [];
  /** @type {ReturnType<typeof judge>[]} */
  const residuals = [];
  try {
    for (const r of holdout) results.push(judge(r, true));
    // The fit runs are judged too: a model that misses the runs it was fitted on has the wrong form, and a hold-out
    // verdict alone would never show it (the fit absorbs such a run with a small weight).
    for (const r of fitRuns) if (!r.missing.length && typeof r.measured === 'number') residuals.push(judge(r, false));
  } catch (e) {
    return undecided(`The model could not be run: ${/** @type {Error} */ (e).message}`);
  }
  const worstOf = (/** @type {ReturnType<typeof judge>[]} */ xs) => xs.reduce((a, b) => (Number(b.relativeError ?? 0) > Number(a.relativeError ?? 0) ? b : a));
  const worst = worstOf(results);
  const failing = results.filter((x) => !x.agrees);
  const misfit = residuals.filter((x) => !x.agrees);
  const tol = cmp.exact ? 'exactly' : `within ${cmp.text}`;
  const fitWorst = residuals.length ? worstOf(residuals) : null;
  const fidelity = { probe: probe.id, resource, reading, comparison: cmp.exact ? 'exact' : cmp.text, file: loaded.file, digest: loaded.digest, build: recordedBuild, fitRuns: split.fit.length, holdoutRuns: results.length, ranges, worst: { run: worst.run, relativeError: worst.relativeError }, fitWorst: fitWorst && { run: fitWorst.run, relativeError: fitWorst.relativeError }, extrapolated: results.filter((x) => x.extrapolated).map((x) => x.run), runs: results, fit: residuals };
  if (failing.length || misfit.length) {
    const f = failing[0] ?? misfit[0];
    const which = failing.length ? 'Hold-out' : 'Fit';
    const parts = [];
    if (failing.length) parts.push(`${failing.length} of ${results.length} hold-out runs disagree`);
    if (misfit.length) parts.push(`${misfit.length} of ${residuals.length} fit runs disagree with the model fitted on them`);
    return {
      ...base, outcome: 'fail', scope, fidelity,
      explanation: `${parts.join('; ')}: for ${f.run} the model predicts ${f.predicted} and ${probe.id} read ${f.measured} (relative error ${f.relativeError}), not ${tol}.`,
      counterexample: { summary: `${which} run ${f.run}: predicted ${f.predicted}, measured ${f.measured}, relative error ${f.relativeError}.`, entities: [probe.id, ev.scenario] },
    };
  }
  const ex = fidelity.extrapolated.length ? ` ${fidelity.extrapolated.length} hold-out run${fidelity.extrapolated.length === 1 ? ' lies' : 's lie'} outside the range of the fit runs (extrapolated): ${fidelity.extrapolated.join(', ')}.` : '';
  return { ...base, outcome: 'pass', scope, fidelity, explanation: `All ${results.length} hold-out runs agree ${tol}: the largest relative error is ${worst.relativeError} (${worst.run}), ${Array.isArray(ev.parameters) && ev.parameters.length ? `with the parameters fitted on ${split.fit.length} other runs (checked equal to the fit), all of which agree too (largest ${fitWorst?.relativeError ?? 'none'})` : `with coefficients the claim does not fit; the ${split.fit.length} other runs agree too (largest ${fitWorst?.relativeError ?? 'none'})`}.${ex}` };
}
