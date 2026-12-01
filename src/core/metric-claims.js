// The metric-bound claim method (format 2, WG-4715; docs/simulation.md, "Claims over metrics"):
// run each scenario once per run seed in metrics mode, take one statistic per run from the trace's
// measured outputs, decide by the exact binomial test (op and bound) or the sign-test interval
// (approx), and turn the scenarios and the negatives into facts from which Lean decides the status
// (model-holds, violated or inconclusive, never verified or supported). The engine is passed in as a
// function from engine-input text to trace, so this module runs on the WebAssembly engine, the
// native binary or the Lean executable alike.

import { decideStatuses } from './verdict.js';
import { cmp, evaluateRuns, medianInterval, parseRational, rat, runSeed, toDecimal, underpowered } from './metric-stats.js';
import { nanosPerUnit } from './time-units.js';

/** @typedef {import('./metric-stats.js').Rational} Rational */
/** @typedef {import('./metric-stats.js').RunStatistic} RunStatistic */
/** @typedef {(inputText: string) => any} EngineRun */

/**
 * The quantile key of a statistic `p<q>` as the engine reports it: `p90` → `"0.9"`, `p99` →
 * `"0.99"`, `p99.9` → `"0.999"`, `p5` → `"0.05"`.
 * @param {string} st
 */
export function quantileKey(st) {
  const m = /^p(\d+)(?:\.(\d+))?$/.exec(st);
  if (!m) return st;
  const digits = (m[1].padStart(2, '0') + (m[2] ?? '')).replace(/0+$/, '');
  return digits === '100' ? '1' : `0.${digits}`;
}

/**
 * The statistic of one run: from `trace.metrics`, for a metric `{kind, of, statistic}` with kind
 * `utilisation` (statistic `ratio` or `max`), `queue-length` (`ratio`, `mean` or `max`) or
 * `waiting-time` (`mean`, `count`, `max` or `p<q>` with `q` among the input's quantiles).
 * With a windowIndex, the statistic is read from `trace.metrics.windows[windowIndex]`, the same fields over
 * that window.
 * @param {any} trace @param {{kind: string, of: string, statistic: string}} metric @param {number} [windowIndex]
 * @returns {RunStatistic}
 */
export function runStatistic(trace, metric, windowIndex) {
  if (windowIndex !== undefined) {
    const w = trace.metrics?.windows?.[windowIndex];
    if (!w) throw new Error(`The run measured no window ${windowIndex}.`);
    const { from, until, ...measured } = w;
    return runStatistic({ ...trace, metrics: { ...trace.metrics, ...measured, window: { from, until } } }, metric);
  }
  const seed = String(trace.seed);
  const truncated = trace.truncated === true;
  if (['response-time', 'outcomes', 'throughput', 'false-positives'].includes(metric.kind)) return requestStatistic(trace, metric, seed, truncated);
  if (metric.kind === 'transitions') {
    const c = trace.metrics?.transitions?.[metric.of];
    if (c === undefined) throw new Error(`The run measured no transition "${metric.of}" (write it as <behavior>.<transition>).`);
    return { seed, truncated, value: rat(BigInt(c)) };
  }
  const r = trace.metrics?.resources?.[metric.of];
  if (!r) throw new Error(`The run measured no resource "${metric.of}".`);
  const st = metric.statistic;
  if (metric.kind === 'utilisation') {
    if (st === 'ratio') return { seed, truncated, value: r.utilisation.capacityTime ? rat(BigInt(r.utilisation.busy), BigInt(r.utilisation.capacityTime)) : null };
    if (st === 'max') return { seed, truncated, value: rat(BigInt(r.utilisation.max)) };
  }
  if (metric.kind === 'queue-length') {
    if (st === 'ratio' || st === 'mean') return { seed, truncated, value: r.queueLength.window ? rat(BigInt(r.queueLength.integral), BigInt(r.queueLength.window)) : null };
    if (st === 'max') return { seed, truncated, value: rat(BigInt(r.queueLength.max)) };
  }
  if (metric.kind === 'waiting-time') {
    const w = r.waitingTime;
    const n = w.count;
    if (st === 'count') return { seed, truncated, value: rat(BigInt(n)), samples: n };
    if (st === 'max') return { seed, truncated, samples: n, infinite: w.infinite, value: w.infinite ? 'inf' : w.max === null ? null : rat(BigInt(w.max)) };
    if (st === 'mean') {
      return { seed, truncated, samples: n, infinite: w.infinite, underpowered: underpowered({ statistic: 'mean', n }),
        value: w.infinite || !n ? null : rat(BigInt(w.sum), BigInt(n)) };
    }
    const m = /^p(.+)$/.exec(st);
    if (m) {
      const key = quantileKey(st);
      const q = w.quantiles[key] ?? w.quantiles[m[1]];
      if (!q) throw new Error(`The run did not measure quantile ${key}; add it to the input's metrics.quantiles.`);
      return { seed, truncated, samples: n, infinite: w.infinite, underpowered: underpowered({ statistic: st, n }),
        value: q.empty ? null : q.infinite ? 'inf' : rat(BigInt(q.value)) };
    }
  }
  throw new Error(`Statistic "${st}" is not available for metric kind "${metric.kind}".`);
}

/**
 * The statistic of one run for a request-class metric (docs/simulation.md, "Request lifecycle"):
 * `response-time` (`mean`, `max`, `count` or `p<q>` over every measured request, +∞ for one that
 * did not end `ok`), `outcomes` (`ratio` or `count` of the measured requests with an outcome in
 * `metric.outcomes`, default `ok`), `throughput` (`ratio`: ok requests per second of the window;
 * `count`), `false-positives` (`ratio`: refused among the measured legitimate requests; `count`).
 * @param {any} trace @param {{kind: string, of: string, statistic: string, outcomes?: string[]}} metric
 * @param {string} seed @param {boolean} truncated
 * @returns {RunStatistic}
 */
function requestStatistic(trace, metric, seed, truncated) {
  const c = trace.metrics?.requests?.[metric.of];
  if (!c) throw new Error(`The run measured no request class "${metric.of}".`);
  const st = metric.statistic;
  const n = c.measured;
  // Starts refused as duplicates (a key equal to that of an unended request) make n depend on the system even for
  // an open workload, so a run with any is never left out as underpowered (metric-stats.js, evaluateRuns).
  const duplicates = typeof c.duplicate === 'number' ? c.duplicate : 0;
  if (metric.kind === 'response-time') {
    const w = c.responseTime;
    if (st === 'count') return { seed, truncated, value: rat(BigInt(n)), samples: n };
    if (st === 'max') return { seed, truncated, samples: n, infinite: w.infinite, value: w.infinite ? 'inf' : w.max === null ? null : rat(BigInt(w.max)) };
    if (st === 'mean') {
      return { seed, truncated, samples: n, infinite: w.infinite, underpowered: underpowered({ statistic: 'mean', n }), duplicates,
        value: w.infinite || !n ? null : rat(BigInt(w.sum), BigInt(n)) };
    }
    const m = /^p(.+)$/.exec(st);
    if (m) {
      const key = quantileKey(st);
      const q = w.quantiles[key] ?? w.quantiles[m[1]];
      if (!q) throw new Error(`The run did not measure quantile ${key}; add it to the input's metrics.quantiles.`);
      return { seed, truncated, samples: n, infinite: w.infinite, underpowered: underpowered({ statistic: st, n }), duplicates,
        value: q.empty ? null : q.infinite ? 'inf' : rat(BigInt(q.value)) };
    }
  }
  if (metric.kind === 'outcomes') {
    const set = metric.outcomes ?? ['ok'];
    const k = set.reduce((a, o) => a + (o === 'censored' ? c.outcomes.censored : (c.outcomes[o] ?? 0)), 0);
    if (st === 'count') return { seed, truncated, value: rat(BigInt(k)), samples: n };
    if (st === 'ratio') return { seed, truncated, samples: n, value: n ? rat(BigInt(k), BigInt(n)) : null };
  }
  if (metric.kind === 'throughput') {
    if (st === 'count') return { seed, truncated, value: rat(BigInt(c.outcomes.ok)) };
    const per = { s: 1n, ms: 1000n, us: 1000000n, ns: 1000000000n }[/** @type {string} */ (trace.timeUnit)];
    if (per === undefined) throw new Error(`Throughput needs a time unit with a rate, not "${trace.timeUnit}".`);
    if (st === 'ratio') return { seed, truncated, value: c.window ? rat(BigInt(c.outcomes.ok) * per, BigInt(c.window)) : null };
  }
  if (metric.kind === 'false-positives') {
    const l = c.legitimate;
    if (st === 'count') return { seed, truncated, value: rat(BigInt(l.refused)) };
    if (st === 'ratio') return { seed, truncated, samples: l.measured, value: l.measured ? rat(BigInt(l.refused), BigInt(l.measured)) : null };
  }
  throw new Error(`Statistic "${st}" is not available for metric kind "${metric.kind}".`);
}

/**
 * Whether the metric's request class is open-started in this engine input (docs/simulation.md, "Request
 * lifecycle"): every start entry of the class comes from an open workload, so its sample count depends only on
 * the arrivals. Decided from the declarations, conservatively: the class's named workload is open; or, with no
 * workload named, at least one open workload issues the start event and nothing else can put it in the queue (no
 * closed or population workload issues it, no behavior emits it or names it as a `then`, no scenario step and no
 * fault injects it). Anything else, a metric that is not over a request class included, is not open-started, and
 * an underpowered run of it then counts as not satisfying the bound.
 * @param {any} input a version-2 engine input
 * @param {{kind?: string, of?: string}} metric
 * @returns {boolean}
 */
export function openStartedClass(input, metric) {
  if (!['response-time', 'outcomes', 'throughput', 'false-positives'].includes(String(metric?.kind))) return false;
  const cls = (Array.isArray(input?.requests) ? input.requests : []).find((/** @type {any} */ c) => c?.id === metric.of);
  const event = cls?.start?.event;
  if (typeof event !== 'string') return false;
  const workloads = Array.isArray(input?.workloads) ? input.workloads : [];
  if (typeof cls.start.workload === 'string') {
    const w = workloads.find((/** @type {any} */ x) => x?.id === cls.start.workload);
    return w?.kind === 'open';
  }
  /** @param {any} w */
  const issues = (w) => (w?.kind === 'population' ? w?.start?.event === event : w?.event === event);
  const issuing = workloads.filter(issues);
  if (!issuing.length || issuing.some((/** @type {any} */ w) => w.kind !== 'open')) return false;
  /** Whether any object under `v` has `emit` or `then` equal to the event. @param {any} v @returns {boolean} */
  const emits = (v) => {
    if (Array.isArray(v)) return v.some(emits);
    if (!v || typeof v !== 'object') return false;
    if (v.emit === event || v.then === event || v.then?.event === event) return true;
    return Object.values(v).some(emits);
  };
  if (emits(input.behaviors)) return false;
  if ((Array.isArray(input?.scenario?.steps) ? input.scenario.steps : []).some((/** @type {any} */ s) => s?.event === event)) return false;
  if ((Array.isArray(input?.faults) ? input.faults : []).some((/** @type {any} */ f) => f?.kind === 'inject-event' && f?.event === event)) return false;
  return true;
}

/**
 * Run one scenario input N times with the run seeds of the base seed and evaluate the statistic. Whether the
 * class is open-started is computed from the input (openStartedClass) unless the claim states it.
 * @param {EngineRun} run
 * @param {any} input a version-2 engine input
 * @param {{metric: any, op?: string, bound?: any, approx?: {value: any, tolerance: any},
 *   runs: number, fraction: any, confidence: any, seed: string, openStarted?: boolean, windowIndex?: number,
 *   relativeTo?: {metric: any, windowIndex?: number}}} claim
 */
export function evaluateScenario(run, input, claim) {
  /** @type {RunStatistic[]} */
  const stats = [];
  for (let r = 0; r < claim.runs; r++) {
    const seeded = { ...input, scenario: { ...input.scenario, seed: runSeed(claim.seed, r), output: 'metrics' } };
    const trace = run(JSON.stringify(seeded));
    const stat = runStatistic(trace, claim.metric, claim.windowIndex);
    stats.push(claim.relativeTo ? ratioStatistic(stat, runStatistic(trace, claim.relativeTo.metric, claim.relativeTo.windowIndex)) : stat);
  }
  const spec = {
    op: claim.op,
    bound: claim.bound === undefined ? undefined : parseRational(claim.bound),
    approx: claim.approx ? { value: parseRational(claim.approx.value), tolerance: parseRational(claim.approx.tolerance) } : undefined,
    fraction: parseRational(claim.fraction ?? '0.95'),
    confidence: parseRational(claim.confidence ?? '0.95'),
    openStarted: typeof claim.openStarted === 'boolean' ? claim.openStarted : openStartedClass(input, claim.metric),
  };
  const res = evaluateRuns(stats, spec);
  const summary = res.spread ? { kept: res.kept, min: toDecimal(res.spread.min, 4), median: toDecimal(res.spread.median, 4), max: toDecimal(res.spread.max, 4) } : null;
  return { ...res, summary, openStarted: spec.openStarted, seeds: stats.map((s) => s.seed), statistics: stats };
}

/**
 * The exact ratio of a run's statistic to another of the same run (relativeTo). Undefined, infinite or a zero
 * denominator gives no value, and an underpowered side makes the run underpowered.
 * @param {RunStatistic} a @param {RunStatistic} b
 * @returns {RunStatistic}
 */
function ratioStatistic(a, b) {
  const defined = (/** @type {any} */ v) => v !== null && v !== 'inf';
  const ok = defined(a.value) && defined(b.value) && /** @type {Rational} */ (b.value).n !== 0n;
  const value = ok ? rat(/** @type {Rational} */ (a.value).n * /** @type {Rational} */ (b.value).d, /** @type {Rational} */ (a.value).d * /** @type {Rational} */ (b.value).n) : null;
  return { ...a, value, truncated: a.truncated || b.truncated, underpowered: !!(a.underpowered || b.underpowered), duplicates: a.duplicates || b.duplicates };
}

/**
 * Evaluate a metric-bound claim: run every scenario, negative and control negative and test each. The claim's
 * status is not decided here: it is decided in Lean from the facts these results make (metricVerdictInput), the
 * claim holding only when every scenario holds, every negative fails and every control negative holds.
 * @param {EngineRun} run
 * @param {{scenarios: any[], negatives?: any[], controlNegatives?: any[]}} inputs engine inputs
 * @param {Parameters<typeof evaluateScenario>[2]} claim
 */
export function evaluateMetricClaim(run, inputs, claim) {
  const scenarios = inputs.scenarios.map((i) => evaluateScenario(run, i, claim));
  const negatives = (inputs.negatives ?? []).map((i) => evaluateScenario(run, i, claim));
  const controlNegatives = (inputs.controlNegatives ?? []).map((i) => evaluateScenario(run, i, claim));
  return { scope: 'model only; parameters as stated', runs: claim.runs, fraction: String(claim.fraction ?? '0.95'), confidence: String(claim.confidence ?? '0.95'), scenarios, negatives, controlNegatives };
}

/**
 * @typedef {{id?: string, measurement: string, digest?: string, select?: string, unit?: string, samples?: boolean,
 *   tolerance: string|number, scenario?: string}} Calibration
 *   measurement: the benchmark JSON file; digest: "sha256:<hex>" of the content the calibration was recorded against;
 *   select: a dot path into it ("*" maps over a list or an object's values) giving one number or a list; unit: the
 *   duration unit of the numbers (none: plain numbers); samples: the numbers are per-request samples, from which the
 *   claim's statistic is taken, rather than repeated measurements of that statistic
 * @typedef {{digest: string, value: any} | {missing: string}} MeasurementFile  the file as the shell read it now
 * @typedef {{id: string, outcome: 'pass'|'out-of-tolerance'|'stale'|'unusable', detail: string,
 *   band?: {lo: Rational, hi: Rational}, interval?: {lo: Rational|'inf', hi: Rational|'inf'}, measured?: Rational[]}} CalibrationResult
 */

/** The numbers a dot path selects ("*" maps over a list or an object's values). @param {any} value @param {string} select */
function selectNumbers(value, select) {
  /** @type {any[]} */
  let at = [value];
  for (const seg of select ? select.split('.') : []) {
    at = at.flatMap((v) => (seg === '*' ? (Array.isArray(v) ? v : v && typeof v === 'object' ? Object.values(v) : []) : v && typeof v === 'object' && Object.hasOwn(v, seg) ? [v[seg]] : []));
  }
  return at.flatMap((v) => (Array.isArray(v) ? v : [v]));
}

/**
 * Compare a metric claim's model runs with a recorded measurement (docs/simulation.md, "Calibration against a
 * measurement"). The measured band is [min m · (1 − tol), max m · (1 + tol)] over the selected repeats m (one
 * measurement is one repeat; samples give one m, the claim's statistic of them). The calibration passes when the
 * sign-test interval of the model's median per-run statistic lies inside the band. A missing file, a digest other
 * than the recorded one, or a measurement that cannot be read never passes.
 * @param {RunStatistic[]} stats the per-run statistics of the calibration's scenario
 * @param {Calibration} cal @param {MeasurementFile|undefined} file
 * @param {{statistic: string, confidence: Rational, openStarted: boolean, unit: string}} opts unit: the scenario's base unit
 * @returns {CalibrationResult}
 */
export function calibrate(stats, cal, file, opts) {
  const id = String(cal.id ?? cal.measurement);
  const out = (/** @type {CalibrationResult['outcome']} */ outcome, /** @type {string} */ detail, extra = {}) => ({ id, outcome, detail, ...extra });
  if (!file || 'missing' in file) return out('stale', `the measurement ${cal.measurement} cannot be read${file && 'missing' in file ? ` (${file.missing})` : ''}`);
  if (typeof cal.digest !== 'string' || cal.digest !== file.digest) {
    return out('stale', cal.digest ? `${cal.measurement} changed since the calibration was recorded (digest ${file.digest}, recorded ${cal.digest})` : `the calibration records no digest of ${cal.measurement}; its content now is ${file.digest}`);
  }
  /** @type {Rational[]} */
  let numbers;
  try {
    numbers = selectNumbers(file.value, cal.select ?? '').map((v) => parseRational(typeof v === 'number' ? String(v) : v));
  } catch (e) {
    return out('unusable', `${cal.measurement}${cal.select ? ` at "${cal.select}"` : ''} holds a value that is not an exact decimal: ${/** @type {Error} */ (e).message}`);
  }
  if (!numbers.length) return out('unusable', `${cal.measurement}${cal.select ? ` at "${cal.select}"` : ''} selects no number`);
  if (cal.unit !== undefined) {
    const from = nanosPerUnit(cal.unit);
    const to = nanosPerUnit(opts.unit);
    if (from === null || to === null) return out('unusable', `the measurement's unit "${cal.unit}" cannot be converted to the scenario's unit "${opts.unit}"`);
    numbers = numbers.map((m) => rat(m.n * from, m.d * to));
  }
  let measured = numbers;
  if (cal.samples === true) {
    const m = sampleStatistic(numbers, opts.statistic);
    if (!m) return out('unusable', `the claim's statistic "${opts.statistic}" cannot be taken from samples`);
    measured = [m];
  }
  const tol = parseRational(cal.tolerance);
  const sorted = [...measured].sort(cmp);
  const lo = sorted[0];
  const hi = sorted[sorted.length - 1];
  const band = { lo: rat(lo.n * (tol.d - tol.n), lo.d * tol.d), hi: rat(hi.n * (tol.d + tol.n), hi.d * tol.d) };
  const iv = medianInterval(stats, opts.confidence, opts.openStarted);
  if (!iv.interval) return out('unusable', `the model side has no median interval: ${iv.reason}`, { band, measured });
  const { lo: mlo, hi: mhi } = iv.interval;
  const inside = mlo !== 'inf' && mhi !== 'inf' && cmp(mlo, band.lo) >= 0 && cmp(mhi, band.hi) <= 0;
  const show = (/** @type {Rational|'inf'} */ x) => (x === 'inf' ? '+inf' : toDecimal(x, 3));
  const text = `model median in [${show(mlo)}, ${show(mhi)}] over ${iv.kept} runs, measured band [${show(band.lo)}, ${show(band.hi)}] (${measured.length} measurement${measured.length === 1 ? '' : 's'}, tolerance ${toDecimal(tol, 3)})`;
  return out(inside ? 'pass' : 'out-of-tolerance', text, { band, interval: { lo: mlo, hi: mhi }, measured });
}

/** A statistic of per-request samples: p<q> (nearest rank), mean, min or max; null for any other. @param {Rational[]} xs @param {string} st */
function sampleStatistic(xs, st) {
  const s = [...xs].sort(cmp);
  if (st === 'max') return s[s.length - 1];
  if (st === 'min') return s[0];
  if (st === 'mean') {
    const sum = s.reduce((a, x) => rat(a.n * x.d + x.n * a.d, a.d * x.d), rat(0n));
    return rat(sum.n, sum.d * BigInt(s.length));
  }
  if (/^p\d/.test(st)) {
    const q = parseRational(quantileKey(st));
    // Nearest rank: the smallest sample with at least q of the samples at or below it.
    const k = (q.n * BigInt(s.length) + q.d - 1n) / q.d;
    return s[Math.max(0, Number(k) - 1)];
  }
  return null;
}

/**
 * The facts a metric claim's results make, for the Lean verdict (src/core/verdict.js): the claim is the
 * conjunction of one part per scenario (its statistical test passed, failed or could not decide), per negative
 * (passed when the negative fails, as it must; undecided otherwise) and per control negative (passed when it
 * holds). The first part is named after the claim, so that facts about the claim as a whole can target it.
 * @param {{scenarios: {verdict: string}[], negatives: {verdict: string}[], controlNegatives: {verdict: string}[], calibrations?: {outcome: string}[]}} result
 * @param {string} claimId @param {string[]} [assumptions] @param {string} [stamp] the model's semantic hash
 * @returns {{claim: import('./verdict.js').VerdictClaim, facts: import('./verdict.js').Fact[], parts: {id: string, role: string, index: number}[]}}
 */
export function metricVerdictInput(result, claimId, assumptions = [], stamp = 'model') {
  /** @type {{id: string, role: string, index: number, outcome: import('./verdict.js').FactOutcome}[]} */
  const parts = [];
  const outcome = (/** @type {string} */ v, /** @type {string} */ wanted) => (v === wanted ? 'pass' : v === 'fails' && wanted === 'holds' ? 'fail' : 'undecided');
  result.scenarios.forEach((s, i) => parts.push({ id: i === 0 ? claimId : `${claimId}#scenario-${i}`, role: 'scenario', index: i, outcome: outcome(s.verdict, 'holds') }));
  result.negatives.forEach((s, i) => parts.push({ id: `${claimId}#negative-${i}`, role: 'negative', index: i, outcome: s.verdict === 'fails' ? 'pass' : 'undecided' }));
  result.controlNegatives.forEach((s, i) => parts.push({ id: `${claimId}#control-${i}`, role: 'control', index: i, outcome: s.verdict === 'holds' ? 'pass' : 'undecided' }));
  // A calibration that does not pass leaves the claim undecided, never violated: the model may still hold.
  (result.calibrations ?? []).forEach((c, i) => parts.push({ id: `${claimId}#calibration-${i}`, role: 'calibration', index: i, outcome: c.outcome === 'pass' ? 'pass' : 'undecided' }));
  if (!parts.length) parts.push({ id: claimId, role: 'scenario', index: 0, outcome: 'undecided' });
  return {
    claim: { all: parts.map((p) => ({ part: p.id, subject: /** @type {const} */ ('model'), assumptions })) },
    facts: parts.map((p) => ({ kind: /** @type {const} */ ('statistical'), subject: /** @type {const} */ ('model'), target: { part: p.id }, stamps: { recorded: stamp, current: stamp }, outcome: p.outcome })),
    parts: parts.map(({ id, role, index }) => ({ id, role, index })),
  };
}

/**
 * The Lean verdict of a metric claim's results on their own (no evidence, no assumptions): what the fixtures check.
 * @param {Parameters<typeof metricVerdictInput>[0]} result
 */
export function metricVerdict(result) {
  const input = metricVerdictInput(result, 'metric-claim');
  return decideStatuses([{ claim: input.claim, facts: input.facts }])[0];
}
