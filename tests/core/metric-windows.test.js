// Claim-level metric windows, relativeTo and per-run summaries (docs/simulation.md, "Claims over
// metrics"): the engine reports extra windows of the same run as metrics.windows, a metric claim
// reads one of them, and a relativeTo claim takes the exact ratio of two statistics of one run.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { analyzeSpec } from '../../src/core/analyze.js';
import { engineInput, initEngine, runEngineText } from '../../src/core/engine.js';
import { evaluateScenario, runStatistic } from '../../src/core/metric-claims.js';
import { rat, runSeed } from '../../src/core/metric-stats.js';

initEngine();

const SPEC = `{
  "exegra": "0.1",
  "system": { "id": "queue", "name": "Queue" },
  "components": [{ "id": "c-server", "name": "Server", "category": "computational" }],
  "events": [{ "id": "job", "name": "Job" }, { "id": "served", "name": "Served" }],
  "behaviors": [{
    "id": "station", "name": "Station", "subject": "c-server", "initial": "idle",
    "states": [{ "id": "idle", "name": "Idle" }],
    "transitions": [
      { "id": "take", "from": "idle", "to": "idle", "on": "job",
        "effects": [{ "use": "server", "demand": { "exponential": { "mean": "1 ms" } }, "then": "served", "payload": { "request": "event.request" } }] },
      { "id": "done", "from": "idle", "to": "idle", "on": "served" }
    ]
  }],
  "resources": [{ "id": "server", "kind": "cpu", "capacity": 1, "source": { "kind": "assumed" } }],
  "workloads": [{ "id": "jobs", "kind": "open", "event": "job", "process": "poisson", "rate": "200/s", "source": { "kind": "assumed" } }],
  "requestClasses": [{ "id": "job-time", "start": { "event": "job" }, "key": "request", "ends": [{ "event": "served", "outcome": "ok" }] }],
  "scenarios": [{ "id": "steady", "name": "Steady", "behaviors": ["station"], "steps": [], "workloads": ["jobs"],
    "seed": "4729", "warmup": "1 s", "horizon": "3 s", "stopAt": "4 s", "maxSteps": 100000 }],
  "claims": []
}`;

/** The engine input of the steady scenario, with the given metrics.windows (base units, microseconds). @param {{from: number, until: number}[]} [windows] */
function steadyInput(windows = []) {
  const { model, errorCount, diagnostics } = analyzeSpec(SPEC);
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((d) => d.severity === 'error'), null, 1));
  const input = /** @type {any} */ (engineInput(model, 'steady', []));
  if (windows.length) input.metrics = { ...(input.metrics ?? {}), windows };
  return input;
}

/** @param {any} input @param {number} r run index @param {string} output */
const seeded = (input, r, output) => ({ ...input, scenario: { ...input.scenario, seed: runSeed('4729', r), output } });

// The second half of the run [2 s, 3 s) reports fewer firings than the whole window [1 s, 3 s), and the run
// itself is the same: its steps are identical with and without the window.
// @evidence metric-claim-window
test('a window over the second half reports fewer firings and leaves the run unchanged', () => {
  const plain = JSON.parse(runEngineText(JSON.stringify(seeded(steadyInput(), 0, 'trace'))));
  const withWindow = JSON.parse(runEngineText(JSON.stringify(seeded(steadyInput([{ from: 2000000, until: 3000000 }]), 0, 'trace'))));
  const whole = plain.metrics.transitions['station.take'];
  const half = withWindow.metrics.windows[0].transitions['station.take'];
  assert.ok(half > 0, 'the second half fires the transition');
  assert.ok(half < whole, `second half ${half} below the whole window ${whole}`);
  assert.equal(withWindow.metrics.windows[0].from, 2000000);
  assert.equal(withWindow.metrics.windows[0].until, 3000000);
  assert.deepEqual(withWindow.steps, plain.steps);
  assert.equal(withWindow.stepsTaken, plain.stepsTaken);
});

// relativeTo: the per-run statistic is the exact ratio of the busiest window to a baseline window of the
// same run, computed here from the engine's own traces.
// @evidence metric-claim-relative-to
test('relativeTo gives the exact ratio of two windows of each run', async () => {
  const input = steadyInput([{ from: 2000000, until: 3000000 }, { from: 1000000, until: 2000000 }]);
  const metric = { kind: 'transitions', of: 'station.take', statistic: 'count' };
  const claim = { metric, windowIndex: 0, relativeTo: { metric, windowIndex: 1 }, runs: 3, fraction: '0.5', confidence: '0.9', seed: '4729', op: '>=', bound: '0' };
  const run = (/** @type {string} */ text) => JSON.parse(runEngineText(text));
  const res = evaluateScenario(run, input, claim);
  for (let r = 0; r < 3; r++) {
    const trace = run(JSON.stringify(seeded(input, r, 'metrics')));
    const busy = BigInt(trace.metrics.windows[0].transitions['station.take']);
    const base = BigInt(trace.metrics.windows[1].transitions['station.take']);
    assert.ok(base > 0n, 'the baseline window fires the transition');
    assert.deepEqual(res.statistics[r].value, rat(busy, base));
    assert.deepEqual(runStatistic(trace, metric, 0).value, rat(busy));
  }
});

// The per-run summary: min <= median <= max over the kept runs, as decimals.
// @evidence metric-claim-run-summary
test('the per-run summary orders min and median and max', () => {
  const input = steadyInput();
  const claim = { metric: { kind: 'response-time', of: 'job-time', statistic: 'p90' }, op: '<=', bound: '20000',
    runs: 8, fraction: '0.5', confidence: '0.9', seed: '4729' };
  const res = evaluateScenario((/** @type {string} */ text) => JSON.parse(runEngineText(text)), input, claim);
  assert.ok(res.summary, 'a summary when the runs have finite values');
  const { min, median, max } = res.summary;
  assert.ok(Number(min) <= Number(median), `${min} <= ${median}`);
  assert.ok(Number(median) <= Number(max), `${median} <= ${max}`);
});

test('the engine refuses an empty window and a window past the horizon', () => {
  assert.throws(() => runEngineText(JSON.stringify(seeded(steadyInput([{ from: 2000000, until: 2000000 }]), 0, 'metrics'))), /Metrics window 0 is empty\./);
  assert.throws(() => runEngineText(JSON.stringify(seeded(steadyInput([{ from: 2000000, until: 4000000 }]), 0, 'metrics'))), /Metrics window 0 ends after the horizon\./);
});
