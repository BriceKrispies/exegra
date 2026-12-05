// A run whose output is metrics only folds its measured outputs as it goes instead of keeping every step
// (formal/Exegra/V2/Stream.lean, StreamRun.lean; docs/fidelity-worked-example.md, round 3). Its metrics are the
// metrics of the same run with its trace, which are computed from the whole trace, and its heap no longer grows
// with the size of each step's configuration. A step that fires thousands of instances runs to completion without
// a stack that grows with them.
// Both paths are run: an input with a workload runs the legacy interpreter, one with explicit steps the calculus.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { analyzeSpec } from '../../src/core/analyze.js';
import { initEngine, scenarioInputText } from '../../src/core/engine.js';
import { initLean, resetLean, callText } from '../../src/core/lean.js';
import { measureInput } from '../../tools/measure.js';

const FIXTURE = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', 'fixtures', 'cli', 'metrics-scenario.jsonc');

/**
 * The fixture's input with one CPU core held 20 ms per request, arriving 100 per second for `seconds`, so the queue
 * grows by about 50 requests a second. `steps` replaces the workload by explicit arrivals (the calculus path).
 * @param {number} seconds @param {{steps?: boolean, output?: string}} [o]
 */
function queueInput(seconds, o = {}) {
  initEngine();
  const text = fs.readFileSync(FIXTURE, 'utf8').replace('"capacity": 2', '"capacity": 1').replace('"2 ms"', '"20 ms"');
  const model = analyzeSpec(text).model;
  assert.ok(model);
  const r = scenarioInputText(model, 'steady-metrics');
  assert.ok(r.ok, r.ok ? '' : r.error);
  const j = JSON.parse(r.text);
  j.scenario.horizon = seconds * 1000000;
  for (const w of j.workloads) for (const ph of w.phases) ph.until = seconds * 1000000;
  j.scenario.warmup = 100000;
  j.scenario.stepLimit = 1000000;
  j.scenario.output = o.output ?? 'metrics';
  j.metrics = { series: { bucket: 100000 }, windows: [{ from: 0, until: 500000 }, { from: 300000, until: seconds * 1000000 }] };
  if (o.steps) {
    j.workloads = [];
    j.scenario.steps = Array.from({ length: seconds * 100 }, (_, k) => ({ at: k * 10000, event: 'request', payload: { request: `r${k}` } }));
  }
  return JSON.stringify(j);
}

/** @param {string} text */
function run(text) {
  resetLean();
  initLean();
  const r = callText('engine.run', text);
  assert.ok(r.ok, r.ok ? '' : r.error);
  return JSON.parse(r.text);
}

/** @param {string} text */
const peak = (text) => {
  const m = measureInput(text, 1, () => process.memoryUsage());
  assert.ok(m.ok, m.ok ? '' : m.explanation);
  return /** @type {number} */ (m.readings['lean-heap-peak']);
};

for (const steps of [false, true]) {
  const where = steps ? 'the calculus' : 'the legacy interpreter';

  test(`a metrics-only run on ${where} reports exactly the measured outputs of the same run with its trace`, () => {
    const folded = run(queueInput(2, { steps }));
    const traced = run(queueInput(2, { steps, output: 'trace' }));
    assert.equal(folded.semantics, steps ? undefined : 'legacy');
    assert.equal(folded.steps, undefined);
    assert.ok(traced.steps.length > 300);
    assert.equal(folded.stepsTaken, traced.steps.length);
    assert.ok(folded.metrics.series.buckets.length > 0 && folded.metrics.windows.length === 2);
    for (const k of ['stepsTaken', 'outcome', 'truncated', 'final', 'metrics', 'initialDraws', 'faults']) {
      assert.deepEqual(folded[k], traced[k], k);
    }
  });

  // @evidence metrics-run-memory-independent-of-state-size # the heap of a metrics-only run on
  test(`the heap of a metrics-only run on ${where} grows with its steps and not with the queue each step holds`, () => {
    // The queue grows linearly, so a run that kept each step's configuration grows faster than its length: from
    // 1 s to 5 s the growth is 2.6 (legacy) and 3.0 (calculus) times the growth from 1 s to 3 s on the engine that
    // kept them (round 2). A run that keeps a bounded amount per step grows linearly: twice.
    const [p1, p3, p5] = [1, 3, 5].map((s) => peak(queueInput(s, { steps })));
    assert.ok(p3 > p1 && p5 > p3, `${p1} ${p3} ${p5}`);
    const ratio = (p5 - p1) / (p3 - p1);
    assert.ok(ratio < 2.3, `growth 1 s to 5 s is ${ratio.toFixed(2)} times growth 1 s to 3 s (${p1} ${p3} ${p5})`);
    // The positive control: the same runs with their trace keep every step, and grow faster than their length.
    const [q1, q3, q5] = [1, 3, 5].map((s) => peak(queueInput(s, { steps, output: 'trace' })));
    const traced = (q5 - q1) / (q3 - q1);
    assert.ok(traced > 2.5, `with the trace, growth 1 s to 5 s is ${traced.toFixed(2)} times growth 1 s to 3 s (${q1} ${q3} ${q5})`);
  });
}

/**
 * Run a step that fires a transition in `n` instances at once, in a child process whose stack is a tenth of
 * Node's default: an evaluation that recurses once per instance then traps at a few hundred instances instead of a
 * few thousand, so 3000 instances find it quickly. Returns the trace, or the trap.
 * @param {number} n @param {boolean} legacy
 */
function fanOut(n, legacy) {
  const input = {
    format: 'exegra-sim-input', version: 2, time: { unit: 'us', perSecond: 1000000 },
    scenario: { id: 'fan-out', steps: [{ at: 0, event: 'ping', payload: {} }], faults: [], stepLimit: 10, seed: '1', horizon: 1000, warmup: null, stopAt: null, output: 'metrics' },
    behaviors: [{ id: 'cell', subject: 'c', initial: 's', variables: [], states: ['s'], instances: { count: n }, transitions: [
      { id: 'hit', from: 's', to: 's', on: 'ping', guard: null, effects: [], faultOnly: false }] }],
    events: [{ id: 'ping' }, { id: 'idle' }], faults: [], routes: [], resources: [], links: [],
    // A workload puts the input outside the calculus, on the legacy interpreter; this one arrives once, at 0.
    workloads: legacy ? [{ id: 'once', kind: 'open', event: 'idle', process: 'constant', phases: [{ from: 0, until: 1, rate: { num: 1, den: 1 } }] }] : [],
    requests: [],
  };
  const lean = new URL('../../src/core/lean.js', import.meta.url).href;
  const code = `import { initLean, callText } from ${JSON.stringify(lean)};
    initLean(); process.stdout.write(JSON.stringify(callText('engine.run', ${JSON.stringify(JSON.stringify(input))})));`;
  const r = spawnSync(process.execPath, ['--stack-size=100', '--input-type=module', '-e', code], { encoding: 'utf8', maxBuffer: 1 << 26 });
  assert.equal(r.status, 0, r.stderr);
  const out = JSON.parse(r.stdout);
  assert.ok(out.ok, out.ok ? '' : out.error);
  return JSON.parse(out.text);
}

// @evidence simultaneous-firings-bounded-stack
test('a step that fires a transition in 3000 instances at once runs to completion on a tenth of the stack, on both paths', () => {
  for (const legacy of [false, true]) {
    const t = fanOut(3000, legacy);
    assert.equal(t.semantics, legacy ? 'legacy' : undefined);
    assert.equal(t.outcome, 'quiescent');
    assert.equal(t.metrics.transitions['cell.hit'], 3000);
  }
});

/**
 * A run of `n` instances that each fire on every arrival of a constant workload (1000 a second for `seconds`), on the
 * legacy interpreter: the steps grow with `seconds` and each fires `n` transitions, while the input stays the same size.
 * @param {number} n @param {number} seconds @param {string} output
 */
function fanRun(n, seconds, output) {
  return JSON.stringify({
    format: 'exegra-sim-input', version: 2, time: { unit: 'us', perSecond: 1000000 },
    scenario: { id: 'fan-heap', steps: [], faults: [], stepLimit: 100000, seed: '1', horizon: seconds * 1000000, warmup: null, stopAt: null, output },
    behaviors: [{ id: 'cell', subject: 'c', initial: 's', variables: [], states: ['s'], instances: { count: n }, transitions: [
      { id: 'hit', from: 's', to: 's', on: 'ping', guard: null, effects: [], faultOnly: false }] }],
    events: [{ id: 'ping' }], faults: [], routes: [], resources: [], links: [],
    workloads: [{ id: 'pings', kind: 'open', event: 'ping', process: 'constant', phases: [{ from: 0, until: seconds * 1000000, rate: { num: 1000, den: 1 } }] }],
    requests: [],
  });
}

// @evidence metrics-run-memory-independent-of-state-size # the heap of a metrics-only run does not grow with its firings
test('the heap of a metrics-only run does not grow with its firings, where the same run with its trace does', () => {
  // 50 and 400 steps of 200 firings each. The trace run is the positive control: it keeps every step, so its heap
  // grows by tens of megabytes. The metrics run counts each transition's firings per window, so its heap grows by
  // far less; the round-3 engine kept every step's firings and grew 12.4 MB here (10% of the trace run's growth).
  const hits = run(fanRun(200, 0.4, 'metrics')).metrics.transitions['cell.hit'];
  assert.equal(hits, 80000);
  const [m1, m2, t1, t2] = [['metrics', 0.05], ['metrics', 0.4], ['trace', 0.05], ['trace', 0.4]].map(([o, s]) => peak(fanRun(200, /** @type {number} */ (s), /** @type {string} */ (o))));
  const traceGrowth = t2 - t1;
  const metricsGrowth = m2 - m1;
  assert.ok(traceGrowth > 50_000_000, `the trace run grows ${traceGrowth} B`);
  assert.ok(metricsGrowth < traceGrowth / 50, `the metrics run grows ${metricsGrowth} B, ${(100 * metricsGrowth / traceGrowth).toFixed(1)}% of the trace run's ${traceGrowth} B`);
});
