// Calibration of a metric-bound claim against a recorded benchmark file (calibratedBy; docs/simulation.md,
// "Calibration against a measurement"): the model's median per-run statistic must lie in the band the measured
// numbers give; a stale, missing, unreadable or disagreeing measurement makes the claim inconclusive, never
// violated or verified. The measurement numbers are generic fixtures, not taken from any system.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { initEngine } from '../../src/core/engine.js';
import { calibrate } from '../../src/core/metric-claims.js';
import { parseRational, rat } from '../../src/core/metric-stats.js';
import { runCommand } from '../../cli/commands.js';

initEngine();

/** sha256 of a measurement text as the shell digests it (LF line ends). @param {string} text */
const digestOf = (text) => `sha256:${createHash('sha256').update(text.replace(/\r\n/g, '\n')).digest('hex')}`;

/** Two repeated benchmark runs of the p90 response time, in microseconds: an M/M/1 queue at 20% load has p90 near 2.88 ms. */
const BENCH = JSON.stringify({ tool: 'bench', runs: [{ p90_us: 2800 }, { p90_us: 2950 }] }, null, 1);

/** @param {any[]} calibratedBy */
const SPEC = (calibratedBy) => JSON.stringify({
  exegra: '0.1',
  system: { id: 'queue', name: 'Queue' },
  components: [{ id: 'c-server', name: 'Server', category: 'computational' }],
  events: [{ id: 'job', name: 'Job' }, { id: 'served', name: 'Served' }],
  behaviors: [{
    id: 'station', name: 'Station', subject: 'c-server', initial: 'idle',
    states: [{ id: 'idle', name: 'Idle' }],
    transitions: [
      { id: 'take', from: 'idle', to: 'idle', on: 'job',
        effects: [{ use: 'server', demand: { exponential: { mean: '1 ms' } }, then: 'served', payload: { request: 'event.request' } }] },
      { id: 'done', from: 'idle', to: 'idle', on: 'served' },
    ],
  }],
  resources: [{ id: 'server', kind: 'cpu', capacity: 1, source: { kind: 'assumed' } }],
  workloads: [{ id: 'jobs', kind: 'open', event: 'job', process: 'poisson', rate: '200/s', source: { kind: 'assumed' } }],
  requestClasses: [{ id: 'job-time', start: { event: 'job' }, key: 'request', ends: [{ event: 'served', outcome: 'ok' }] }],
  scenarios: [{ id: 'steady', name: 'Steady', behaviors: ['station'], steps: [], workloads: ['jobs'],
    seed: '4729', warmup: '1 s', horizon: '3 s', stopAt: '4 s', maxSteps: 100000 }],
  claims: [{ id: 'job-p90-bounded', kind: 'measured', statement: 'The p90 response time of a job stays within the bound.',
    evaluate: { method: 'metric-bound', scenarios: ['steady'], metric: { kind: 'response-time', of: 'job-time', statistic: 'p90' },
      op: '<=', bound: '20 ms', fraction: '0.5', confidence: '0.9', runs: 8, seed: '4729', calibratedBy } }],
}, null, 1);

/** @param {string} text */
function load(text) {
  const { model, errorCount, diagnostics } = analyzeSpec(text);
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((d) => d.severity === 'error'), null, 1));
  return /** @type {any} */ (model);
}

const CAL = { id: 'bench-p90', measurement: 'bench.json', digest: digestOf(BENCH), select: 'runs.*.p90_us', unit: 'us', tolerance: '0.2' };

/** @param {any[]} cals @param {Record<string, any>} measurements */
const statusOf = (cals, measurements) => evaluateClaim(load(SPEC(cals)), 'job-p90-bounded', { recorded: { measurements } });
const FILE = { 'bench.json': { digest: digestOf(BENCH), value: JSON.parse(BENCH) } };

// @evidence metric-claims-calibrated-against-measurement
test('calibration: the model median inside the measured band reads model-holds - calibrated against the measurement', () => {
  const r = statusOf([CAL], FILE);
  assert.equal(r.status, 'model-holds', r.explanation);
  assert.match(r.explanation, /calibrated against "bench-p90"/);
  assert.match(r.explanation, /calibration "bench-p90": passes, model median in \[/);
});

// @evidence metric-claims-calibrated-against-measurement
test('calibration: out of tolerance or a changed or missing file or an unusable selection make the claim inconclusive and never violated', () => {
  const narrow = { ...CAL, tolerance: '0.01' };
  const out = statusOf([narrow], FILE);
  assert.equal(out.status, 'inconclusive', out.explanation);
  assert.match(out.explanation, /calibration against a measurement does not pass/);
  assert.match(out.explanation, /out-of-tolerance/);
  const changed = statusOf([CAL], { 'bench.json': { digest: digestOf(`${BENCH} `), value: JSON.parse(BENCH) } });
  assert.equal(changed.status, 'inconclusive');
  assert.match(changed.explanation, /changed since the calibration was recorded/);
  assert.equal(statusOf([CAL], { 'bench.json': { missing: 'no such file' } }).status, 'inconclusive');
  assert.equal(statusOf([CAL], {}).status, 'inconclusive');
  const unpinned = statusOf([{ ...CAL, digest: undefined }], FILE);
  assert.equal(unpinned.status, 'inconclusive');
  assert.match(unpinned.explanation, /records no digest/);
  assert.equal(statusOf([{ ...CAL, select: 'runs.*.p99_us' }], FILE).status, 'inconclusive');
  assert.equal(statusOf([{ ...CAL, scenario: 'elsewhere' }], FILE).status, 'inconclusive');
  // Without calibratedBy the claim is as before: model-holds, parameters assumed.
  assert.match(statusOf([], {}).explanation, /parameters assumed, unvalidated/);
});

test('calibrate: the band widens over repeats, converts units, and takes the statistic of samples by nearest rank', () => {
  const runs = [2700, 2800, 2850, 2900, 2950, 3000, 3100, 3200].map((v, i) => ({ seed: String(i), value: rat(BigInt(v)) }));
  const opts = { statistic: 'p90', confidence: parseRational('0.9'), openStarted: true, unit: 'us' };
  const file = (/** @type {any} */ value) => ({ digest: 'sha256:x', value });
  const ms = calibrate(runs, { measurement: 'm', digest: 'sha256:x', select: 'p90', unit: 'ms', tolerance: '0.1' }, file({ p90: [2.8, 3.0] }), opts);
  assert.equal(ms.outcome, 'pass', ms.detail);
  assert.deepEqual(ms.band, { lo: rat(2520n), hi: rat(3300n) });
  // 100 samples 30, 60, ..., 3000 us: the p90 is the 90th, 2700 us; with 10% tolerance the band is [2430, 2970].
  const samples = Array.from({ length: 100 }, (_, i) => (i + 1) * 30);
  const s = calibrate(runs, { measurement: 'm', digest: 'sha256:x', samples: true, unit: 'us', tolerance: '0.1' }, file(samples), opts);
  assert.deepEqual(s.measured, [rat(2700n)]);
  assert.equal(s.outcome, 'out-of-tolerance');
  // Too few kept runs for the confidence: the model side has no interval.
  assert.equal(calibrate(runs.slice(0, 3), { measurement: 'm', digest: 'sha256:x', unit: 'us', tolerance: '0.5' }, file(2900), opts).outcome, 'unusable');
  assert.equal(calibrate(runs, { measurement: 'm', digest: 'sha256:x', unit: 'tick', tolerance: '0.5' }, file(2900), opts).outcome, 'unusable');
});

test('calibration through the command line: claims reads the file beside the specification, and an edit after the calibration makes the claim inconclusive', async () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-cal-'));
  try {
    const dir = path.join(tmp, 'specs', 'q');
    fs.mkdirSync(dir, { recursive: true });
    fs.writeFileSync(path.join(dir, 'spec.jsonc'), SPEC([CAL]));
    fs.writeFileSync(path.join(dir, 'bench.json'), BENCH.replace(/\n/g, '\r\n'));
    const specs = path.join(tmp, 'specs');
    const first = await runCommand('evaluate', ['job-p90-bounded'], { specs, project: 'q' });
    assert.equal(first.result.results[0].status, 'model-holds', first.result.results[0].explanation);
    fs.writeFileSync(path.join(dir, 'bench.json'), BENCH.replace('2950', '2990'));
    const second = await runCommand('evaluate', ['job-p90-bounded'], { specs, project: 'q' });
    assert.equal(second.result.results[0].status, 'inconclusive');
    assert.match(second.result.results[0].explanation, /changed since the calibration was recorded/);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});
