import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { analyzeSpec } from '../../src/core/analyze.js';
import { realityParameters, uncalibratedParameters } from '../../src/core/parameter-sources.js';
import { runCommand } from '../../cli/commands.js';

// A shop whose capacity is measured, whose arrivals are assumed and read by a metric claim, and whose delays and
// contract timeout name no source.
const spec = () => ({
  exegra: '0.1',
  system: { id: 'shop-system', name: 'Shop' },
  components: [{ id: 'shop-service', name: 'Shop service', category: 'computational' }, { id: 'db', name: 'Database', category: 'storage' }],
  events: [{ id: 'order', name: 'Order' }, { id: 'done', name: 'Done' }, { id: 'reminder', name: 'Reminder' }],
  resources: [{ id: 'cpu', name: 'CPU', capacity: 2, source: { kind: 'measurement', ref: 'bench/cpu.json' } }],
  links: [{ id: 'shop-db', from: 'shop-service', to: 'db', latency: '2 ms' }],
  workloads: [{ id: 'orders', name: 'Orders', kind: 'open', event: 'order', rate: '10/s', source: { kind: 'assumed' } }],
  contracts: [{ id: 'place-order', name: 'Place order', timeoutMs: 3000 }],
  behaviors: [{ id: 'shop', name: 'Shop', subject: 'shop-service', initial: 'idle', states: [{ id: 'idle', name: 'Idle' }],
    transitions: [
      { id: 'serve', from: 'idle', to: 'idle', on: 'order', effects: [{ use: 'cpu', demand: { kind: 'fixed', value: 3, source: { kind: 'to-be-measured' } }, then: 'done' }] },
      { id: 'remind', from: 'idle', to: 'idle', on: 'done', effects: [{ emit: 'reminder', after: '5 ms' }] },
    ] }],
  scenarios: [{ id: 'load', name: 'Load', behaviors: ['shop'], workloads: ['orders'], seed: '1', horizon: '1 s', timeUnit: 'us', steps: [] }],
  claims: /** @type {any[]} */ ([]),
});

/** @param {any} d */
const analyze = (d) => {
  const r = analyzeSpec(JSON.stringify(d));
  assert.equal(r.errorCount, 0, JSON.stringify(r.diagnostics.filter((x) => x.severity === 'error'), null, 1));
  return r;
};
const metric = { id: 'fast', kind: 'measured', statement: 'Orders are fast.', evaluate: { method: 'metric-bound', scenarios: ['load'], metric: { kind: 'response-time', of: 'x', statistic: 'p95' }, op: '<=', bound: '30 ms' } };

// @evidence reality-parameters-sourced-gaps
test('every reality parameter is listed with its source, and the unsourced and uncalibrated ones are info gaps', () => {
  const d = spec();
  d.claims.push(metric);
  const { model, diagnostics } = analyze(d);
  const params = realityParameters(/** @type {any} */ (model));
  const by = Object.fromEntries(params.map((p) => [`${p.entity}:${p.kind}`, p.source?.kind ?? null]));
  assert.deepEqual(by, { 'cpu:resource': 'measurement', 'shop-db:link': null, 'orders:workload': 'assumed', 'serve:demand': 'to-be-measured', 'remind:delay': null, 'place-order:contract-timeout': null });
  const gaps = diagnostics.filter((x) => x.code === 'gap.parameter-unsourced' || x.code === 'gap.parameter-uncalibrated');
  assert.ok(gaps.every((g) => g.severity === 'info'));
  assert.deepEqual(gaps.filter((g) => g.code === 'gap.parameter-unsourced').map((g) => g.entityId).sort(), ['place-order', 'remind', 'shop-db']);
  // The metric claim's scenario reads the assumed workload and the to-be-measured demand.
  assert.deepEqual(gaps.filter((g) => g.code === 'gap.parameter-uncalibrated').map((g) => g.entityId).sort(), ['orders', 'serve']);
  assert.deepEqual(uncalibratedParameters(/** @type {any} */ (model)).map((u) => u.claims), [['fast'], ['fast']]);
  // A calibration clears the uncalibrated gap, not the source of the number.
  const c = spec();
  c.claims.push({ ...metric, evaluate: { ...metric.evaluate, calibratedBy: [{ id: 'm', measurement: 'bench/run.json', digest: 'sha256:0', select: 'p95', tolerance: '0.1' }] } });
  assert.equal(analyze(c).diagnostics.filter((x) => x.code === 'gap.parameter-uncalibrated').length, 0);
  // A contract timeout names its source with timeoutSource.
  const t = spec();
  /** @type {any} */ (t.contracts[0]).timeoutSource = { kind: 'requirement', ref: 'sla' };
  assert.equal(analyze(t).diagnostics.some((x) => x.code === 'gap.parameter-unsourced' && x.entityId === 'place-order'), false);
});

// @evidence reality-parameters-sourced-gaps
test('exegra parameters lists the parameters per entity, filtered to the unsourced or uncalibrated ones', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-params-'));
  try {
    const d = spec();
    d.claims.push(metric);
    const file = path.join(dir, 'spec.jsonc');
    fs.writeFileSync(file, JSON.stringify(d));
    const all = await runCommand('parameters', ['--spec', file], {});
    assert.ok(all.ok, JSON.stringify(all.error));
    assert.deepEqual([all.result.total, all.result.unsourced, all.result.assumed, all.result.uncalibrated], [6, 3, 2, 2]);
    const un = await runCommand('parameters', ['--spec', file, '--unsourced'], {});
    assert.deepEqual(un.result.entities.map((/** @type {any} */ e) => e.id).sort(), ['place-order', 'remind', 'shop-db']);
    const cal = await runCommand('parameters', ['--spec', file, '--uncalibrated'], {});
    assert.deepEqual(cal.result.entities.map((/** @type {any} */ e) => [e.id, e.parameters[0].uncalibratedFor]), [['orders', ['fast']], ['serve', ['fast']]]);
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
});

// @evidence effect-source-names-delay-source
test('a timer or emit effect names its delay source with source; it counts as sourced and is not engine input', async () => {
  const d = spec();
  /** @type {any} */ (d.behaviors[0].transitions[1].effects[0]).source = { kind: 'assumed', ref: 'tick' };
  const { model, diagnostics } = analyze(d);
  assert.equal(diagnostics.some((x) => x.code === 'gap.parameter-unsourced' && x.entityId === 'remind'), false);
  const p = realityParameters(/** @type {any} */ (model)).find((x) => x.entity === 'remind');
  assert.equal(p?.source?.kind, 'assumed');
  const { initEngine, engineInput } = await import('../../src/core/engine.js');
  await initEngine();
  const input = JSON.stringify(engineInput(/** @type {any} */ (model), 'load'));
  assert.equal(input.includes('"tick"'), false);
});
