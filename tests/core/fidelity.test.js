// Fidelity (docs/fidelity.md): probes and their validation, recordings with runs and readings, the measure
// divergence of a replay, exact fitting on fit runs, and fidelity claims judged on hold-out runs through the Lean
// engine. The recordings here are synthetic (generated from a known model with a stated perturbation) so that the
// tests check the method; the recordings of the real Lean core are evidence of the self-specification's claims.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { analyzeSpec } from '../../src/core/analyze.js';
import { parseRecordedTrace, splitRuns, setTraceReader, traceDigest } from '../../src/core/recorded-trace.js';
import { checkProbes, agrees, probeComparison, PROBE_READINGS } from '../../src/core/probes.js';
import { replayRecordedTrace, replayRuns } from '../../src/core/replay.js';
import { fitParameters, evaluateFidelity, setBuildProvider, splitFit, predictRun } from '../../src/core/claims/fidelity.js';
import { engineInput } from '../../src/core/engine.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { measureRuns, measureHeader, jsonShape } from '../../tools/measure.js';

const SPEC = fs.readFileSync(new URL('../fixtures/fidelity/spec.jsonc', import.meta.url), 'utf8');
const { model } = analyzeSpec(SPEC);
assert.ok(model);

/** The model of heap-flow as numbers: base + floor(in·perIn/1000) + 1 + floor(out·perOut/1000). */
const truth = (/** @type {number} */ inB, /** @type {number} */ outB) => 1300000 + Math.floor((inB * 18843) / 1000) + 1 + Math.floor((outB * 9344) / 1000);

/**
 * A synthetic recording of `n` runs in the format exegra measure writes: sizes spread over a range, the reading the
 * true model gives perturbed by a deterministic ±`noise` (a fraction), and run `bad` (if any) off by `badBy`.
 * @param {{n?: number, noise?: number, bad?: number, badBy?: number, build?: string}} [o]
 */
function recording(o = {}) {
  const n = o.n ?? 24;
  const lines = [JSON.stringify({ header: { tool: 'exegra-measure', version: 1, build: o.build ?? 'test-build', date: '2026-12-05', repeat: 3 } })];
  for (let i = 0; i < n; i++) {
    const inB = 5000 + ((i * 7919) % 60000);
    const outB = 3000 + ((i * 104729) % 130000);
    const sign = i % 2 ? 1 : -1;
    const wobble = 1 + sign * (o.noise ?? 0.01) * ((i % 5) / 4);
    let m = Math.round(truth(inB, outB) * wobble);
    if (i === o.bad) m = Math.round(m * (1 + (o.badBy ?? 0.2)));
    const run = `fixture/run-${String(i).padStart(2, '0')}`;
    lines.push(JSON.stringify({ run, time: 0, event: 'engine-call-started', payload: { inputBytes: inB } }));
    lines.push(JSON.stringify({ run, time: 1, event: 'engine-call-replied', payload: { outputBytes: outB, steps: 1 } }));
    lines.push(JSON.stringify({ run, time: 2, event: 'engine-call-finished', measures: { 'lean-heap-peak': m } }));
  }
  return lines.join('\n') + '\n';
}

/** A fidelity claim's evaluation over a recording text, with the reader and build registered. */
function withRecording(/** @type {string} */ text, /** @type {(ev: any) => any} */ fn, build = 'test-build') {
  setTraceReader((f) => (f === 'heap.jsonl' ? text : null));
  setBuildProvider(() => build);
  try {
    return fn({
      method: 'fidelity', probe: 'heap-peak', scenario: 'one-call',
      measurement: { file: 'heap.jsonl', digest: traceDigest(text) },
      inputs: { 'engine-call-started': ['inputBytes'], 'engine-call-replied': ['outputBytes'] },
      parameters: [
        { behavior: 'heap-flow', variable: 'base', feature: '1', scale: 1 },
        { behavior: 'heap-flow', variable: 'perInput', feature: 'inputBytes', scale: 1000 },
        { behavior: 'heap-flow', variable: 'perOutput', feature: 'outputBytes', scale: 1000 },
      ],
    });
  } finally {
    setTraceReader(null);
    setBuildProvider(null);
  }
}

/** The fixture model with heap-flow's coefficients replaced. */
function withCoefficients(/** @type {Record<string, number>} */ vals) {
  const spec = JSON.parse(SPEC.replace(/^\s*\/\/.*$/gm, ''));
  const b = spec.behaviors.find((/** @type {any} */ x) => x.id === 'heap-flow');
  for (const v of b.variables) if (v.name in vals) v.initial = vals[v.name];
  const m = analyzeSpec(JSON.stringify(spec)).model;
  assert.ok(m);
  return m;
}

test('a recording carries a header, runs and probe readings, and splits into runs', () => {
  const p = parseRecordedTrace(recording({ n: 3 }));
  assert.deepEqual(p.problems, []);
  assert.equal(p.header?.tool, 'exegra-measure');
  assert.equal(p.rows.length, 9);
  assert.equal(typeof p.rows[2].measures?.['lean-heap-peak'], 'number');
  const runs = splitRuns(p.rows);
  assert.deepEqual(runs.map((r) => r.run), ['fixture/run-00', 'fixture/run-01', 'fixture/run-02']);
  assert.deepEqual(runs[1].rows.map((r) => r.index), [0, 1, 2]);
  assert.match(parseRecordedTrace('{"event":"x","measures":{"p":"a"}}').problems[0], /measures is not an object of numbers/);
  assert.match(parseRecordedTrace('{"header":{}}\n{"header":{}}').problems[0], /second header/);
});

// @evidence probes-validated
test('probes are validated against the registry and the model', () => {
  assert.deepEqual(checkProbes(model), []);
  const bad = analyzeSpec(SPEC.replace('"reads": "lean-heap-peak"', '"reads": "no-such-reading"')
    .replace('"resource": "heap", "reading": "max-held"', '"resource": "nope", "reading": "peak"')
    .replace('"comparison": { "tolerance": "0.05" }', '"comparison": { "tolerance": "five percent" }')).model;
  assert.ok(bad);
  const codes = checkProbes(bad).map((d) => d.code).sort();
  assert.deepEqual(codes, ['probe.comparison', 'probe.reading-unknown', 'probe.reads-unknown', 'probe.resource-unknown']);
  const nondet = analyzeSpec(SPEC.replace('"reads": "lean-heap-peak"', '"reads": "js-heap-used"')).model;
  assert.ok(nondet);
  assert.deepEqual(checkProbes(nondet).map((d) => d.code), ['probe.deterministic']);
  assert.equal(PROBE_READINGS['lean-heap-peak'].deterministic, true);
  assert.equal(PROBE_READINGS['process-rss'].deterministic, false);
});

// exegra measure runs each engine call alone on a fresh instance of the Lean core, repeats it, and records the sizes it
// read and wrote and the probe readings; the deterministic readings repeat exactly.
// @evidence measure-records-fresh-engine-calls
test('measuring runs each engine call on a fresh Lean instance and records repeatable readings', () => {
  const m = measureRuns(model, [{ id: 'fixture/one-literal-call', scenario: 'one-literal-call' }], { repeat: 2 });
  assert.deepEqual(m.skipped, []);
  assert.deepEqual(m.rows.map((r) => r.event), ['engine-call-started', 'engine-call-replied', 'engine-call-finished']);
  assert.ok(m.rows[0].payload.inputBytes > 0);
  assert.ok(m.rows[1].payload.outputBytes > 0);
  assert.equal(m.rows[1].payload.steps, 3); // the two input steps and the heap-granted delivery
  // The reply's shape: its JSON values and the bytes of its strings and keys.
  assert.ok(m.rows[1].payload.values > 0 && m.rows[1].payload.stringBytes > 0);
  assert.deepEqual(jsonShape({ a: 'bc', d: [1, null] }), { values: 5, stringBytes: 4 });
  const peak = m.rows[2].measures['lean-heap-peak'];
  assert.ok(peak > 0);
  // Fresh instances: both repeats read the same peak, and measuring again reads it again.
  assert.equal(new Set(m.repeats['fixture/one-literal-call']['lean-heap-peak']).size, 1);
  assert.equal(measureRuns(model, [{ id: 'x', scenario: 'one-literal-call' }], { repeat: 1 }).rows[2].measures['lean-heap-peak'], peak);
  // A scenario the lowering refuses is skipped with the reason, not recorded.
  const skipped = measureRuns(model, [{ id: 'x', scenario: 'no-such-scenario' }], { repeat: 1 });
  assert.equal(skipped.rows.length, 0);
  assert.equal(skipped.skipped[0].reason, 'not-lowered');
  assert.equal(measureHeader({ build: 'b', date: 'd', repeat: 2, projects: ['p'], node: 'v' }).header.tool, 'exegra-measure');
});

// @evidence measure-records-fresh-engine-calls
test('appending to a recording keeps one build and one repeat count under its header', () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-measure-'));
  const out = path.join(dir, 'heap.jsonl');
  const spec = fileURLToPath(new URL('../fixtures/fidelity/spec.jsonc', import.meta.url));
  const cli = fileURLToPath(new URL('../../cli/exegra.js', import.meta.url));
  const run = (/** @type {string[]} */ extra) => spawnSync(process.execPath, [cli, 'measure', '--spec', spec, '--scenarios', 'one-literal-call', '--repeat', '1', '--probes', 'lean-heap-peak', '--out', out, ...extra], { encoding: 'utf8' });
  assert.equal(run([]).status, 0);
  assert.equal(run(['--append']).status, 0);
  const lines = fs.readFileSync(out, 'utf8').trim().split('\n');
  assert.equal(lines.filter((l) => l.includes('"header"')).length, 1);
  assert.equal(lines.length, 7);
  // Another repeat count, or a header naming another build, refuses the append and leaves the file as it was.
  const before = fs.readFileSync(out, 'utf8');
  const r1 = spawnSync(process.execPath, [cli, 'measure', '--spec', spec, '--scenarios', 'one-literal-call', '--repeat', '2', '--probes', 'lean-heap-peak', '--out', out, '--append'], { encoding: 'utf8' });
  assert.notEqual(r1.status, 0);
  assert.match(r1.stdout + r1.stderr, /measure\.append/);
  fs.writeFileSync(out, before.replace(/"build":"[^"]*"/, '"build":"another-build"'));
  const r2 = run(['--append']);
  assert.notEqual(r2.status, 0);
  assert.match(r2.stdout + r2.stderr, /another-build/);
  fs.rmSync(dir, { recursive: true, force: true });
});

test('a comparison is exact or a relative tolerance, decided in integer arithmetic', () => {
  const tol = /** @type {any} */ (probeComparison({ tolerance: '0.05' }));
  assert.equal(agrees(tol, 1000, 950), true);
  assert.equal(agrees(tol, 1000, 949), false);
  assert.equal(agrees(tol, 1000, 1050), true);
  assert.equal(agrees(tol, 1000, 1051), false);
  assert.equal(agrees({ exact: true }, 7, 7), true);
  assert.equal(agrees({ exact: true }, 7, 8), false);
  assert.equal(probeComparison({ tolerance: '1e-3' }), null);
  assert.equal(probeComparison('roughly'), null);
});

// A recorded reading outside the probe's comparison is the divergence measure, at the row that carries it; a reading
// within it is listed as agreeing; a reading the registry does not know is a divergence too.
// @evidence replay-reports-measure-divergence
test('a replay compares recorded probe readings with the model and reports the measure divergence', () => {
  const rows = (/** @type {number} */ m, probe = 'lean-heap-peak') => parseRecordedTrace([
    '{"time":0,"event":"engine-call-started","payload":{"inputBytes":1}}',
    `{"time":2,"event":"engine-call-finished","measures":{"${probe}":${m}}}`,
  ].join('\n')).rows;
  // lit-flow holds 5 units; the probe compares max-held within 5%.
  const ok = replayRecordedTrace(model, { behaviors: ['lit-flow'] }, rows(5), { untimed: true });
  assert.deepEqual(ok.divergences, []);
  assert.equal(ok.measures.length, 1);
  assert.deepEqual({ predicted: ok.measures[0].predicted, measured: ok.measures[0].measured, agrees: ok.measures[0].agrees }, { predicted: 5, measured: 5, agrees: true });
  const off = replayRecordedTrace(model, { behaviors: ['lit-flow'] }, rows(9), { untimed: true });
  assert.equal(off.divergences.length, 1);
  assert.equal(off.divergences[0].kind, 'measure');
  assert.equal(off.divergences[0].stepIndex, 1);
  assert.equal(off.divergences[0].predicted, 5);
  assert.match(off.divergences[0].explanation, /outside the tolerance 0\.05/);
  // The recording names readings, not probes: the probe heap-peak binds the reading lean-heap-peak. A reading
  // named by the probe's id is not a registry reading, and a registry reading no probe reads is not compared.
  const byProbeId = replayRecordedTrace(model, { behaviors: ['lit-flow'] }, rows(5, 'heap-peak'), { untimed: true });
  assert.equal(byProbeId.divergences[0].kind, 'measure');
  assert.equal(byProbeId.divergences[0].reason, 'unknown-reading');
  const unbound = replayRecordedTrace(model, { behaviors: ['lit-flow'] }, rows(123, 'js-heap-used'), { untimed: true });
  assert.deepEqual(unbound.divergences, []);
  assert.equal(unbound.measures.length, 0);
});

test('a recording of several runs replays run by run from the initial configuration', () => {
  const text = recording({ n: 4, noise: 0 });
  const rows = parseRecordedTrace(text).rows;
  const r = replayRuns(model, { behaviors: ['heap-flow'] }, rows, { untimed: true });
  assert.equal(r.runs.length, 4);
  // heap-flow's held units are computed from each run's own sizes, so each run is compared on its own.
  assert.equal(r.measures.length, 4);
  for (const m of r.measures) assert.equal(m.agrees, true, `${m.run}: ${m.predicted} vs ${m.measured}`);
  assert.deepEqual(r.divergences, []);
});

test('fit and hold-out runs are disjoint, and explicit lists are checked', () => {
  const ids = ['a', 'b', 'c', 'd', 'e'];
  const s = /** @type {any} */ (splitFit(ids, {}));
  assert.deepEqual(s.fit, ['a', 'c', 'e']);
  assert.deepEqual(s.holdout, ['b', 'd']);
  const over = /** @type {any} */ (splitFit(ids, { fit: ['a', 'b'], holdout: ['b'] }));
  assert.equal(over.ok, false);
  assert.match(over.explanation, /never be fitted on/);
  // A matching rule holds out every run whose id contains one of its strings, in whatever order they were recorded.
  const byRule = splitFit(['a/x', 'b/y', 'a/x--none', 'c/z'], { split: { holdoutMatching: ['b/', '--'] } });
  assert.deepEqual(byRule, { ok: true, fit: ['a/x', 'c/z'], holdout: ['b/y', 'a/x--none'] });
  assert.equal(splitFit(['a'], { split: { holdoutMatching: [] } }).ok, false);
});

// exegra fit recovers the coefficients of a known model from synthetic fit runs, in exact arithmetic, without reading
// a hold-out run.
// @evidence fidelity-fit-on-fit-runs
test('the fit recovers the model coefficients from the fit runs only', () => {
  const f = withRecording(recording({ noise: 0 }), (ev) => fitParameters(model, ev));
  assert.equal(f.ok, true);
  const v = Object.fromEntries(f.values.map((/** @type {any} */ x) => [x.variable, x.value]));
  // Floors in the true model make it not exactly linear: the coefficients come back within a fraction of a unit.
  assert.ok(Math.abs(v.base - 1300001) < 40, `base ${v.base}`);
  assert.ok(Math.abs(v.perInput - 18843) <= 2, `perInput ${v.perInput}`);
  assert.ok(Math.abs(v.perOutput - 9344) <= 2, `perOutput ${v.perOutput}`);
  assert.equal(f.fitRuns.length, 12);
  assert.ok(f.fitRuns.every((/** @type {string} */ r) => !f.holdoutRuns.includes(r)));
  // A hold-out run's reading has no effect on the fit.
  const g = withRecording(recording({ noise: 0, bad: 1, badBy: 5 }), (ev) => fitParameters(model, ev));
  assert.deepEqual(g.values, f.values);
});

test('the engine predicts the most heap held for one run from its recorded sizes', () => {
  const m = withCoefficients({ base: 1300000, perInput: 18843, perOutput: 9344 });
  const input = engineInput(m, 'one-call', []);
  assert.equal(predictRun(input, { 'engine-call-started': { inputBytes: 33294 }, 'engine-call-replied': { outputBytes: 77878 } }, 'heap', 'max-held'), truth(33294, 77878));
  assert.equal(predictRun(input, { 'engine-call-started': { inputBytes: 33294 }, 'engine-call-replied': { outputBytes: 77878 } }, 'heap', 'held'), 0);
});

// A fidelity claim is supported when every hold-out run agrees within the probe's tolerance, violated with the first
// that does not, and undecided for a recording of another build, a changed recording or too few hold-out runs.
// @evidence fidelity-judged-on-holdout
test('a fidelity claim is judged on the hold-out runs through the Lean engine', () => {
  const fitted = withRecording(recording(), (ev) => fitParameters(model, ev));
  const m = withCoefficients(Object.fromEntries(fitted.values.map((/** @type {any} */ x) => [x.variable, x.value])));
  const pass = withRecording(recording(), (ev) => evaluateFidelity(m, ev));
  assert.equal(pass.outcome, 'pass', pass.explanation);
  assert.equal(pass.fidelity.holdoutRuns, 12);
  assert.ok(Number(pass.fidelity.worst.relativeError) < 0.05);
  // A seeded defect: one hold-out run 20% above the model.
  const fail = withRecording(recording({ bad: 3, badBy: 0.2 }), (ev) => evaluateFidelity(m, ev));
  assert.equal(fail.outcome, 'fail');
  assert.match(fail.counterexample.summary, /run-03/);
  // A seeded defect in a fit run: the model, judged on the run it was fitted on, misses it by far more than the
  // tolerance (a demand the model's form does not have), and the claim fails although every hold-out run agrees.
  const misfitText = recording({ bad: 4, badBy: 20 });
  const refit = withRecording(misfitText, (ev) => fitParameters(model, ev));
  const mm = withCoefficients(Object.fromEntries(refit.values.map((/** @type {any} */ x) => [x.variable, x.value])));
  const misfit = withRecording(misfitText, (ev) => evaluateFidelity(mm, ev));
  assert.equal(misfit.outcome, 'fail', misfit.explanation);
  assert.ok(misfit.fidelity.runs.every((/** @type {any} */ r) => r.agrees), 'every hold-out run agrees');
  assert.match(misfit.counterexample.summary, /^Fit run fixture\/run-04:/);
  // Coefficients that are not the fit of the fit runs (hand-tuned, or stale after a new recording) are refused as
  // inconclusive: a hold-out verdict on them would not be a hold-out verdict. Off by one is enough.
  const wrong = withCoefficients({ base: 1300001, perInput: 9000, perOutput: 9344 });
  const notFit = withRecording(recording(), (ev) => evaluateFidelity(wrong, ev));
  assert.equal(notFit.outcome, 'undecided');
  assert.match(notFit.explanation, /heap-flow\.base is 1300001, but the fit of the 12 fit runs gives/);
  const offByOne = withCoefficients(Object.fromEntries(fitted.values.map((/** @type {any} */ x) => [x.variable, x.variable === 'base' ? x.value + 1 : x.value])));
  assert.equal(withRecording(recording(), (ev) => evaluateFidelity(offByOne, ev)).outcome, 'undecided');
  // Without parameters the claim judges the coefficients as they are, and a wrong one fails on the hold-out runs.
  assert.equal(withRecording(recording(), (ev) => evaluateFidelity(wrong, { ...ev, parameters: [] })).outcome, 'fail');
  // Undecided: another build, a changed recording, too few hold-out runs.
  assert.equal(withRecording(recording(), (ev) => evaluateFidelity(m, ev), 'other-build').outcome, 'undecided');
  const changed = withRecording(recording(), (ev) => evaluateFidelity(m, { ...ev, measurement: { ...ev.measurement, digest: 'sha256:00' } }));
  assert.equal(changed.outcome, 'undecided');
  assert.equal(withRecording(recording({ n: 10 }), (ev) => evaluateFidelity(m, ev)).outcome, 'undecided');
});

test('a fidelity claim evaluates to supported, violated or inconclusive', () => {
  const fitted = withRecording(recording(), (ev) => fitParameters(model, ev));
  const vals = Object.fromEntries(fitted.values.map((/** @type {any} */ x) => [x.variable, x.value]));
  const status = (/** @type {string} */ text, /** @type {Record<string, number>} */ coeffs) => withRecording(text, (ev) => {
    const spec = JSON.parse(SPEC.replace(/^\s*\/\/.*$/gm, ''));
    for (const v of spec.behaviors.find((/** @type {any} */ x) => x.id === 'heap-flow').variables) if (v.name in coeffs) v.initial = coeffs[v.name];
    spec.claims = [{ id: 'heap-model-fits', kind: 'measured', statement: 'The heap model predicts the heap peak within 5%.', evaluate: ev }];
    const m = analyzeSpec(JSON.stringify(spec)).model;
    assert.ok(m);
    return evaluateClaim(m, 'heap-model-fits');
  });
  assert.equal(status(recording(), vals).status, 'supported');
  assert.equal(status(recording({ bad: 5 }), vals).status, 'violated');
  assert.equal(status(recording({ n: 10 }), vals).status, 'inconclusive');
});

/**
 * `text` with run `i`'s reading moved by `by` (bytes), or with runs appended: each [id, inputBytes, outputBytes, reading].
 * @param {string} text @param {{move?: [number, number], add?: [string, number, number, number][]}} o
 */
function edited(text, o) {
  const lines = text.trim().split('\n');
  if (o.move) {
    const [i, by] = o.move;
    const k = 3 + 3 * i;
    const row = JSON.parse(lines[k]);
    row.measures['lean-heap-peak'] += by;
    lines[k] = JSON.stringify(row);
  }
  for (const [run, inB, outB, m] of o.add ?? []) {
    lines.push(JSON.stringify({ run, time: 0, event: 'engine-call-started', payload: { inputBytes: inB } }));
    lines.push(JSON.stringify({ run, time: 1, event: 'engine-call-replied', payload: { outputBytes: outB, steps: 1 } }));
    lines.push(JSON.stringify({ run, time: 2, event: 'engine-call-finished', measures: { 'lean-heap-peak': m } }));
  }
  return lines.join('\n') + '\n';
}

/** The fixture model fitted on `text`'s fit runs. @param {string} text */
const fittedOn = (text) => withCoefficients(Object.fromEntries(withRecording(text, (ev) => fitParameters(model, ev)).values.map((/** @type {any} */ x) => [x.variable, x.value])));

// The excess criterion judges the part of a reading above the baseline, only on runs whose excess is large enough to
// tell a model from a constant, and every verdict reports how a constant fitted on the fit runs does.
// @evidence fidelity-criterion-judges-discriminating-runs
test('the excess criterion judges only discriminating runs, on the part above the baseline, next to a constant', () => {
  const text = recording({ noise: 0 });
  const m = fittedOn(text);
  const criterion = { on: 'excess', baseline: 1300000, minExcess: 1000000, tolerance: '0.10' };
  const ev = (/** @type {any} */ e) => ({ ...e, criterion, minHoldout: 3 });
  // Hold-out runs are the odd ones; inside the range of the fit runs, their excess decides whether they are judged.
  const pass = withRecording(text, (e) => evaluateFidelity(m, ev(e)));
  assert.equal(pass.outcome, 'pass', pass.explanation);
  const index = (/** @type {string} */ run) => Number(run.slice(-2));
  const excess = (/** @type {number} */ i) => truth(5000 + ((i * 7919) % 60000), 3000 + ((i * 104729) % 130000)) - 1300000;
  const inRange = pass.fidelity.runs.filter((/** @type {any} */ x) => !x.extrapolated).map((/** @type {any} */ x) => index(x.run));
  const small = inRange.find((/** @type {number} */ i) => excess(i) < 800000);
  const large = inRange.filter((/** @type {number} */ i) => excess(i) >= 1000000);
  assert.ok(small !== undefined && large.length >= 3, 'the recording has runs on both sides of minExcess');
  assert.equal(pass.fidelity.judgedRuns, large.length);
  assert.equal(pass.fidelity.notDiscriminating, inRange.length - large.length);
  assert.deepEqual(pass.fidelity.criterion, { on: 'excess', baseline: 1300000, minExcess: 1000000, tolerance: '0.10' });
  // The constant is reported on the same judged runs, and it does not pass them: the excess is what it cannot predict.
  const [c] = pass.fidelity.baselines;
  assert.equal(c.of, large.length);
  assert.ok(c.agrees < large.length, `the constant agrees on ${c.agrees} of ${c.of}`);
  assert.match(pass.explanation, /A constant fitted on the fit runs \(\d+\) agrees on \d+ of the \d+ judged hold-out runs\./);
  // A run below minExcess is not judged, however far off (here by more than 15% of its excess, and still below):
  // it cannot tell a model from a constant.
  const offSmall = withRecording(edited(text, { move: [/** @type {number} */ (small), 150000] }), (e) => evaluateFidelity(m, ev(e)));
  assert.equal(offSmall.outcome, 'pass', offSmall.explanation);
  // Seeded defects: a judged run off by 15% of its excess fails; by 5%, it agrees (the error is on the excess).
  const i = large[0];
  const off = withRecording(edited(text, { move: [i, Math.round(excess(i) * 0.15)] }), (e) => evaluateFidelity(m, ev(e)));
  assert.equal(off.outcome, 'fail');
  assert.match(off.counterexample.summary, new RegExp(`run-${String(i).padStart(2, '0')}.*error on the excess 0\\.1`));
  assert.equal(withRecording(edited(text, { move: [i, Math.round(excess(i) * 0.05)] }), (e) => evaluateFidelity(m, ev(e))).outcome, 'pass');
  // Fewer judged runs than minHoldout: undecided, with the counts.
  const few = withRecording(text, (e) => evaluateFidelity(m, { ...ev(e), minHoldout: large.length + 1 }));
  assert.equal(few.outcome, 'undecided');
  assert.match(few.explanation, new RegExp(`^${large.length} hold-out runs are judged, fewer than the ${large.length + 1}`));
  // A malformed criterion is refused.
  assert.equal(withRecording(text, (e) => evaluateFidelity(m, { ...e, criterion: { on: 'excess', baseline: 1300000, minExcess: 0, tolerance: '0.10' } })).outcome, 'undecided');
});

// A hold-out run outside the range of the fit runs is reported, not judged.
// @evidence fidelity-extrapolation-undecided
test('a hold-out run outside the range of the fit runs is reported with its error and not judged', () => {
  // Run 24 is a fit run inside the range; run 25, a hold-out run, has a request ten times the largest and a reading
  // 50% above the model: an extrapolation, so it neither fails nor supports the claim.
  const text = edited(recording(), { add: [['fixture/run-24', 30000, 60000, truth(30000, 60000)], ['fixture/run-25', 650000, 60000, Math.round(truth(650000, 60000) * 1.5)]] });
  const m = fittedOn(text);
  const r = withRecording(text, (e) => evaluateFidelity(m, e));
  assert.equal(r.outcome, 'pass', r.explanation);
  const m0 = fittedOn(recording());
  const before = withRecording(recording(), (e) => evaluateFidelity(m0, e));
  assert.deepEqual(r.fidelity.extrapolated, [...before.fidelity.extrapolated, 'fixture/run-25']);
  assert.equal(r.fidelity.judgedRuns, before.fidelity.judgedRuns);
  assert.equal(r.fidelity.judgedRuns + r.fidelity.extrapolated.length, 13);
  const big = r.fidelity.runs.find((/** @type {any} */ x) => x.run === 'fixture/run-25');
  assert.equal(big.judged, false);
  assert.equal(big.agrees, false);
  assert.match(r.explanation, /hold-out runs lie outside the range of the fit runs and are not judged \(\d+ would agree\): .*fixture\/run-25\./);
  // Inside the range, the same miss fails the claim.
  const inside = edited(recording(), { add: [['fixture/run-24', 30000, 60000, truth(30000, 60000)], ['fixture/run-25', 40000, 60000, Math.round(truth(40000, 60000) * 1.5)]] });
  const mi = fittedOn(inside);
  assert.equal(withRecording(inside, (e) => evaluateFidelity(mi, e)).outcome, 'fail');
  // Only extrapolations left to judge: undecided.
  const fitIds = Array.from({ length: 25 }, (_, i) => `fixture/run-${String(i).padStart(2, '0')}`);
  const allOut = withRecording(text, (e) => evaluateFidelity(m, { ...e, parameters: [], fit: fitIds, holdout: ['fixture/run-25'], minHoldout: 1 }));
  assert.equal(allOut.outcome, 'undecided');
  assert.match(allOut.explanation, /^0 hold-out runs are judged, fewer than the 1 the claim needs\. 1 hold-out run lies outside/);
});

// A stored pre-registration is checked on every evaluation: the model form, the fit runs and the hold-out runs must be
// the registered ones, and fitting alone changes no digest.
// @evidence fidelity-preregistration-enforced
test('a pre-registered fidelity claim is undecided when its form, fit runs or hold-out runs drift, and fitting changes nothing', async () => {
  const { preregistrationOf } = await import('../../src/core/claims/fidelity.js');
  const text = recording();
  const m = fittedOn(text);
  const ids = splitFit(Array.from({ length: 24 }, (_, i) => `fixture/run-${String(i).padStart(2, '0')}`), {});
  assert.ok(ids.ok);
  const reg = withRecording(text, (e) => preregistrationOf(model, e, ids.fit, ids.holdout));
  // Fitting changes no digest: the fitted values are left out of the form.
  assert.deepEqual(withRecording(text, (e) => preregistrationOf(m, e, ids.fit, ids.holdout)), reg);
  const ok = withRecording(text, (e) => evaluateFidelity(m, { ...e, preregistration: reg }));
  assert.equal(ok.outcome, 'pass', ok.explanation);
  assert.equal(ok.fidelity.preregistered, true);
  assert.match(ok.explanation, /Pre-registered: the form and the runs are the ones registered\.$/);
  assert.match(withRecording(text, (e) => evaluateFidelity(m, e)).explanation, /Not pre-registered\.$/);
  // Seeded drifts, each refused: the form (a stricter minimum, a criterion, another split), the fit runs (a run
  // added to the recording joins them), the hold-out runs (one dropped from the recording).
  const drifted = (/** @type {string} */ t, /** @type {(e: any) => any} */ change) => withRecording(t, (e) => evaluateFidelity(m, { ...change(e), preregistration: reg }));
  for (const change of [(/** @type {any} */ e) => ({ ...e, minHoldout: 9 }), (/** @type {any} */ e) => ({ ...e, criterion: { on: 'excess', baseline: 1300000, minExcess: 1, tolerance: '0.10' } }), (/** @type {any} */ e) => ({ ...e, split: { every: 3 } })]) {
    const r = drifted(text, change);
    assert.equal(r.outcome, 'undecided');
    assert.match(r.explanation, /^The (model form|set of fit runs|set of hold-out runs) is not the one pre-registered/);
  }
  assert.match(drifted(text, (e) => ({ ...e, minHoldout: 9 })).explanation, /^The model form is not/);
  const more = edited(text, { add: [['fixture/run-24', 30000, 60000, truth(30000, 60000)]] });
  assert.match(drifted(more, (e) => e).explanation, /^The set of fit runs is not/);
  const fewer = text.trim().split('\n').slice(0, -3).join('\n') + '\n';
  assert.match(drifted(fewer, (e) => e).explanation, /^The set of hold-out runs is not/);
  // A behaviour's form, not its fitted value, is in the digest: a variable the fit does not set changes it.
  const spec = JSON.parse(SPEC.replace(/^\s*\/\/.*$/gm, ''));
  spec.behaviors.find((/** @type {any} */ x) => x.id === 'heap-flow').variables.push({ name: 'extra', type: 'number', initial: 0 });
  const changedForm = analyzeSpec(JSON.stringify(spec)).model;
  assert.ok(changedForm);
  assert.notEqual(withRecording(text, (e) => preregistrationOf(changedForm, e, ids.fit, ids.holdout)).form, reg.form);
});
