// simulate and trace on a scenario whose output is metrics (its trace holds no steps), and trace with
// a project given inline (--spec). Fixture: tests/fixtures/cli/metrics-scenario.jsonc.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runCommand } from '../../cli/commands.js';

const SPEC = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', 'fixtures', 'cli', 'metrics-scenario.jsonc');

// simulate reports the outcome, the steps taken and the measured outputs of a metrics scenario.
// @evidence cli-runs-metrics-scenarios
test('simulate reports the measured outputs of a scenario whose output is metrics', async () => {
  const out = await runCommand('simulate', ['steady-metrics', '--spec', SPEC], {});
  assert.equal(out.ok, true, JSON.stringify(out));
  assert.equal(out.result.outcome, 'quiescent');
  assert.ok(out.result.stepCount > 0);
  const service = out.result.metrics.requests.service;
  assert.equal(service.outcomes.ok, 100, 'one request every 10 ms for 1 s');
  assert.equal(service.responseTime.quantiles['0.5'].value, 2000, 'each request is served in 2 ms with no wait');
  assert.equal(out.result.diagnostics[0].code, 'simulate.metrics-only');
});

// trace takes --spec, returns the metrics trace, and writes it with --out reporting the steps taken.
// @evidence cli-runs-metrics-scenarios
test('trace takes --spec and writes a metrics trace', async () => {
  const shown = await runCommand('trace', ['steady-metrics', '--spec', SPEC], {});
  assert.equal(shown.ok, true, JSON.stringify(shown));
  assert.equal(shown.result.steps, undefined);
  assert.equal(shown.result.metrics.requests.service.outcomes.ok, 100);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-trace-'));
  try {
    const written = await runCommand('trace', ['steady-metrics', '--spec', SPEC, '--out', path.join(dir, 't.json')], {});
    assert.equal(written.ok, true, JSON.stringify(written));
    assert.equal(written.result.stepCount, shown.result.stepsTaken);
    assert.ok(fs.existsSync(path.join(dir, 't.json')));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
