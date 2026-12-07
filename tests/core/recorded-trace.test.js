import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { initEngine, runScenario } from '../../src/core/engine.js';
import { setTraceReader, traceDigest, parseRecordedTrace, mutateTrace } from '../../src/core/recorded-trace.js';
import { replayRecordedTrace } from '../../src/core/replay.js';
import { runCommand } from '../../cli/commands.js';

initEngine();

// A shop takes an order, answers that it accepted it, and is done once the order ships.
const ROWS = [
  { time: 0, event: 'order-placed', payload: { order: 'o1' } },
  { time: 5, event: 'order-accepted', payload: { order: 'o1' } },
  { time: 9, event: 'order-shipped', payload: { order: 'o1' }, states: { shop: 'done' } },
];
const jsonl = (/** @type {any[]} */ rows) => `${rows.map((r) => JSON.stringify(r)).join('\n')}\n`;
const TEXT = jsonl(ROWS);

/** @type {Record<string, string>} */
let files = {};
// The command line registers its own reader when it loads a project, so each test registers this one again.
const reader = (/** @type {string} */ file) => (Object.hasOwn(files, file) ? files[file] : null);
/** @param {Record<string, string>} f */
const use = (f) => { files = f; setTraceReader(reader); };

const base = () => ({
  exegra: '0.1',
  system: { id: 'shop-system', name: 'Shop' },
  components: [{ id: 'shop-service', name: 'Shop service', category: 'computational' }],
  events: [
    { id: 'order-placed', name: 'Order placed', payload: [{ name: 'order', type: 'string' }, { name: 'request', type: 'string', optional: true }] },
    { id: 'order-accepted', name: 'Order accepted', payload: [{ name: 'order', type: 'string', optional: true }, { name: 'request', type: 'string', optional: true }] },
    { id: 'order-shipped', name: 'Order shipped', payload: [{ name: 'order', type: 'string' }] },
  ],
  behaviors: [
    { id: 'shop', name: 'Shop', subject: 'shop-service', initial: 'idle',
      states: [{ id: 'idle', name: 'Idle' }, { id: 'accepted', name: 'Accepted' }, { id: 'done', name: 'Done' }],
      transitions: [
        { id: 'take', from: 'idle', to: 'accepted', on: 'order-placed', effects: [{ emit: 'order-accepted', after: 5, payload: { order: 'event.order' } }] },
        { id: 'ship', from: 'accepted', to: 'done', on: 'order-shipped' },
      ] },
    { id: 'counter', name: 'Counter', subject: 'shop-service', initial: 'open',
      states: [{ id: 'open', name: 'Open' }],
      transitions: [{ id: 'count', from: 'open', to: 'open', on: 'order-placed', effects: [{ emit: 'order-accepted', payload: { request: 'event.request' } }] }] },
  ],
  scenarios: [{ id: 'shop-run', name: 'Shop run', behaviors: ['shop'], steps: [] }],
  workloads: /** @type {any[]} */ ([]),
  requestClasses: /** @type {any[]} */ ([]),
  claims: /** @type {any[]} */ ([]),
});

/** @param {any} d */
function load(d) {
  const { model, errorCount, diagnostics } = analyzeSpec(JSON.stringify(d));
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((x) => x.severity === 'error'), null, 1));
  return /** @type {any} */ (model);
}

/** @param {any} evaluate */
function claimModel(evaluate) {
  const d = base();
  d.claims.push({ id: 'r', kind: 'temporal', statement: 'The recorded shop run replays through the shop.', evaluate });
  return load(d);
}

const GOOD = {
  method: 'replays', trace: { file: 'runs/shop.jsonl', digest: traceDigest(TEXT) }, scenario: 'shop-run',
  negatives: [{ mutate: { drop: 1 } }, { mutate: { swap: [0, 2] } }],
};

// @evidence recorded-trace-replays
test('a recorded trace replays through the behaviours, and each changed recording diverges', () => {
  use({ 'runs/shop.jsonl': TEXT });
  const r = evaluateClaim(claimModel(GOOD), 'r');
  assert.equal(r.status, 'verified', r.explanation);
  assert.equal(r.evaluator, 'exegra.replay/0.1');
  assert.equal(r.negatives?.length, 2);
  assert.match(r.negatives?.[0].explanation ?? '', /missing/);
  assert.match(r.negatives?.[1].explanation ?? '', /not-allowed/);
  // The behaviours can be named instead of a scenario.
  const { scenario: _s, ...rest } = GOOD;
  assert.equal(evaluateClaim(claimModel({ ...rest, behaviors: ['shop'] }), 'r').status, 'verified');
});

// @evidence recorded-trace-replays
test('the first divergence names the event, its index and why: not enabled, wrong next state, missing output', () => {
  const m = load(base());
  const target = { scenario: 'shop-run' };
  const rows = parseRecordedTrace(TEXT).rows;
  assert.equal(replayRecordedTrace(m, target, rows).first, null);
  const notEnabled = replayRecordedTrace(m, target, /** @type {any} */ (mutateTrace(rows, { insert: { index: 0, event: 'order-shipped' } })).rows).first;
  assert.deepEqual([notEnabled?.kind, notEnabled?.stepIndex, notEnabled?.event], ['not-allowed', 0, 'order-shipped']);
  const wrongState = replayRecordedTrace(m, target, rows.map((r) => (r.index === 2 ? { ...r, states: { shop: 'accepted' } } : r))).first;
  assert.deepEqual([wrongState?.kind, wrongState?.stepIndex, wrongState?.behavior], ['state', 2, 'shop']);
  const missing = replayRecordedTrace(m, target, rows.slice(0, 1)).first;
  assert.deepEqual([missing?.kind, missing?.stepIndex, missing?.event], ['missing', 0, 'order-accepted']);
  // An open recording may stop before the output.
  assert.equal(replayRecordedTrace(m, target, rows.slice(0, 1), { open: true }).first, null);
  // A violated claim reports the first divergence.
  use({ 'runs/shop.jsonl': jsonl([ROWS[0], ROWS[2]]) });
  const bad = evaluateClaim(claimModel({ ...GOOD, trace: { file: 'runs/shop.jsonl', digest: traceDigest(files['runs/shop.jsonl']) } }), 'r');
  assert.equal(bad.status, 'violated');
  assert.match(bad.explanation, /recorded event 0 \(order-placed at 0\): missing/);
});

// @evidence recorded-trace-replays
test('a recording that is missing, changed, or replayed with no negative that diverges decides nothing', () => {
  use({});
  const missing = evaluateClaim(claimModel(GOOD), 'r');
  assert.equal(missing.status, 'inconclusive');
  assert.match(missing.explanation, /does not exist/);
  use({ 'runs/shop.jsonl': `${TEXT}\n{"time": 12, "event": "order-placed", "payload": {"order": "o2"}}\n` });
  const changed = evaluateClaim(claimModel(GOOD), 'r');
  assert.equal(changed.status, 'inconclusive');
  assert.match(changed.explanation, /has changed/);
  use({ 'runs/shop.jsonl': TEXT });
  assert.equal(evaluateClaim(claimModel({ ...GOOD, negatives: undefined }), 'r').status, 'inconclusive');
  // Replacing the shipped row's order changes nothing the shop checks, so that negative does not diverge.
  const weak = evaluateClaim(claimModel({ ...GOOD, negatives: [{ mutate: { replace: { index: 2, payload: { order: 'o9' } } } }] }), 'r');
  assert.equal(weak.status, 'inconclusive');
  assert.match(weak.explanation, /did not diverge/);
  // Line endings do not change the digest.
  assert.equal(traceDigest(TEXT.replace(/\n/g, '\r\n')), traceDigest(TEXT));
});

/** The shop with a defect behind an enable-transition fault: it ships an order at once, without accepting it. */
function defectModel(/** @type {any} */ evaluate, /** @type {any[]} */ extraFaults = []) {
  const d = /** @type {any} */ (base());
  d.behaviors[0].transitions.unshift({ id: 'ship-at-once', from: 'idle', to: 'done', on: 'order-placed', faultOnly: true });
  d.behaviors[0].transitions.push({ id: 'reship', from: 'done', to: 'done', on: 'order-placed', faultOnly: true });
  d.faults = [
    { id: 'ships-at-once', name: 'Ships at once', kind: 'enable-transition', transition: 'ship-at-once' },
    { id: 'reships', name: 'Ships again', kind: 'enable-transition', transition: 'reship' },
    ...extraFaults,
  ];
  d.claims.push({ id: 'r', kind: 'temporal', statement: 'The recorded shop run replays through the shop.', evaluate });
  return d;
}

// @evidence recorded-trace-replays
test('a wrong variant of the model named by its faults must be refuted by the recording as it is', () => {
  use({ 'runs/shop.jsonl': TEXT });
  const good = evaluateClaim(load(defectModel({ ...GOOD, negatives: [{ faults: ['ships-at-once'] }] })), 'r');
  assert.equal(good.status, 'verified', good.explanation);
  assert.deepEqual(good.negatives?.map((n) => [n.faults, n.violated]), [[['ships-at-once'], true]]);
  assert.match(String(good.negatives?.[0].explanation), /the model with "ships-at-once": diverges/);
  // A defect the recording never reaches is not refuted, so the claim decides nothing.
  const weak = evaluateClaim(load(defectModel({ ...GOOD, negatives: [{ faults: ['reships'] }] })), 'r');
  assert.equal(weak.status, 'inconclusive');
  // Only enable-transition faults name a wrong variant, and a negative is a mutation or a variant, not both.
  const d = defectModel({ ...GOOD, negatives: [{ faults: ['lost'] }, { faults: ['nope'] }, { faults: [] }, { faults: ['ships-at-once'], mutate: { drop: 0 } }] }, [{ id: 'lost', name: 'Lost', kind: 'drop-event', event: 'order-shipped' }]);
  const errors = analyzeSpec(JSON.stringify(d)).diagnostics.filter((x) => x.severity === 'error');
  assert.deepEqual(errors.map((x) => [x.code, x.path?.[x.path.indexOf('negatives') + 1]]), [['claim.negative.faults', 0], ['claim.negative.faults', 1], ['claim.negative.faults', 2], ['claim.negative.mutate', 3]]);
});

// @evidence recorded-trace-replays
test('the parameters of a replays claim are checked', () => {
  const d = base();
  d.claims.push({ id: 'r', kind: 'temporal', statement: 'x', evaluate: { method: 'replays', trace: { file: 'a.jsonl' }, scenario: 'shop-run', behaviors: ['shop'], negatives: [{ mutate: { shuffle: 1 } }] } });
  const codes = analyzeSpec(JSON.stringify(d)).diagnostics.filter((x) => x.severity === 'error').map((x) => x.code);
  for (const c of ['claim.replays.trace', 'claim.replays.target', 'claim.negative.mutate']) assert.ok(codes.includes(c), codes.join());
});

// @evidence recorded-trace-replays
test('exegra replay prints the digest and the first divergence of a recording', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-replay-'));
  try {
    const spec = path.join(dir, 'spec.jsonc');
    fs.writeFileSync(spec, JSON.stringify(base()));
    fs.writeFileSync(path.join(dir, 'ok.jsonl'), TEXT);
    fs.writeFileSync(path.join(dir, 'bad.jsonl'), jsonl([ROWS[2]]));
    const ok = await runCommand('replay', ['shop-run', '--trace', path.join(dir, 'ok.jsonl'), '--spec', spec], {});
    assert.ok(ok.ok, JSON.stringify(ok.error));
    assert.equal(ok.result.verdict, 'replays');
    assert.equal(ok.result.trace.digest, traceDigest(TEXT));
    const bad = await runCommand('replay', ['shop', '--trace', path.join(dir, 'bad.jsonl'), '--spec', spec], {});
    assert.equal(bad.result.verdict, 'diverges');
    assert.deepEqual([bad.result.first.index, bad.result.first.kind], [0, 'not-allowed']);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

// A trace workload: recorded rows (milliseconds, other event names, one row the map leaves out, one after the
// horizon) become the scenario's arrivals.
const LOAD = jsonl([
  { t: 100, event: 'placed', payload: { id: 'a' } },
  { t: 105, event: 'noise' },
  { t: 130, event: 'placed', payload: { id: 'b' } },
  { t: 2100, event: 'placed', payload: { id: 'c' } },
]);

/** @param {any} [over] */
function workloadModel(over = {}) {
  const d = base();
  d.workloads.push({ id: 'recorded', kind: 'trace', file: 'runs/load.jsonl', digest: traceDigest(LOAD), unit: 'ms', origin: 100,
    eventMap: { placed: { event: 'order-placed', fields: { order: 'id' } } }, source: { kind: 'measurement' }, ...over });
  d.requestClasses.push({ id: 'orders', start: { event: 'order-placed' }, key: 'request', ends: [{ event: 'order-accepted', outcome: 'ok' }] });
  d.scenarios.push(/** @type {any} */ ({ id: 'replayed-load', name: 'Recorded load', behaviors: ['counter'], steps: [], workloads: ['recorded'], timeUnit: 'us', horizon: '2 s' }));
  return load(d);
}

// @evidence trace-workload-arrivals
test('a trace workload delivers the recorded rows as arrivals, mapped, in the scenario unit, before the horizon', () => {
  use({ 'runs/load.jsonl': LOAD });
  const trace = runScenario(workloadModel(), 'replayed-load');
  const placed = trace.steps.filter((s) => s.event.id === 'order-placed');
  assert.deepEqual(placed.map((s) => [s.time, s.event.payload.order, s.event.payload.request]), [[0, 'a', 'recorded#0'], [30000, 'b', 'recorded#1']]);
  assert.equal(/** @type {any} */ (trace).metrics?.requests?.orders?.outcomes?.ok, 2);
});

// @evidence trace-workload-arrivals
test('a trace workload whose recording changed, or is missing, is refused before the engine runs', () => {
  use({ 'runs/load.jsonl': `${LOAD}{"t": 140, "event": "placed", "payload": {"id": "d"}}\n` });
  assert.throws(() => runScenario(workloadModel(), 'replayed-load'), /has changed/);
  use({});
  assert.throws(() => runScenario(workloadModel(), 'replayed-load'), /does not exist/);
  const d = base();
  d.workloads.push({ id: 'recorded', kind: 'trace', file: 'runs/load.jsonl', eventMap: { placed: 'nothing' } });
  d.scenarios.push(/** @type {any} */ ({ id: 'no-horizon', name: 'x', behaviors: ['counter'], steps: [], workloads: ['recorded'] }));
  const codes = analyzeSpec(JSON.stringify(d)).diagnostics.filter((x) => x.severity === 'error').map((x) => x.code);
  assert.ok(codes.includes('workload.trace') && codes.includes('scenario.trace-horizon'), codes.join());
});
