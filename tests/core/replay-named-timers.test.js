import { test } from 'node:test';
import assert from 'node:assert/strict';
import { analyzeSpec } from '../../src/core/analyze.js';
import { initEngine } from '../../src/core/engine.js';
import { parseRecordedTrace } from '../../src/core/recorded-trace.js';
import { replayRecordedTrace } from '../../src/core/replay.js';

initEngine();

// An implementation-level ticker whose period comes in the start event ({expr, simulate}), sets its timer again on
// every beat, and cancels it on stop. A replay evaluates the delay on the recorded event, as the implementation does,
// and keeps one pending beat per timer name: setting the timer again replaces it, and a cancel drops it.
const SPEC = {
  exegra: '0.1',
  system: { id: 'ticker', name: 'Ticker', version: '0.1.0', illustrative: true },
  components: [{ id: 'clock', name: 'Clock', category: 'computational', purpose: 'Beats at the period it is started with.', illustrative: true }],
  events: [
    { id: 'start', name: 'Started', payload: [{ name: 'ms', type: 'int' }] },
    { id: 'beat', name: 'A beat' },
    { id: 'stop', name: 'Stopped' },
  ],
  behaviors: [{
    id: 'ticker-impl', name: 'Ticker', subject: 'clock', level: 'implementation', initial: 'idle',
    variables: [{ name: 'period', type: 'int', initial: 5 }],
    states: [{ id: 'idle', name: 'Idle', ignores: ['beat', 'stop'] }, { id: 'running', name: 'Running' }],
    transitions: [
      { id: 'tk-start', from: 'idle', to: 'running', on: 'start', otherwise: true, effects: [
        { set: 'period', to: 'event.ms' },
        { timer: 'beat', after: { expr: 'event.ms', simulate: 5 }, emit: 'beat' }] },
      { id: 'tk-beat', from: 'running', to: 'running', on: 'beat', otherwise: true, effects: [{ timer: 'beat', after: { expr: 'period', simulate: 5 }, emit: 'beat' }] },
      { id: 'tk-restart', from: 'running', to: 'running', on: 'start', otherwise: true, effects: [
        { set: 'period', to: 'event.ms' },
        { timer: 'beat', after: { expr: 'event.ms', simulate: 5 }, emit: 'beat' }] },
      { id: 'tk-stop', from: 'running', to: 'idle', on: 'stop', otherwise: true, effects: [{ cancel: 'beat' }] },
    ],
  }],
  scenarios: [{ id: 'tick-run', name: 'Ticking', behaviors: ['ticker-impl'], steps: [{ at: 0, event: 'start', payload: { ms: 5 } }] }],
};
const model = () => {
  // Only the replay reads it: the storage, transaction and repr an implementation-level machine needs for code
  // generation are left out.
  const { model: m } = analyzeSpec(JSON.stringify(SPEC));
  return /** @type {any} */ (m);
};
const rows = (/** @type {any[]} */ events) => parseRecordedTrace(events.map((e) => JSON.stringify(e)).join('\n')).rows;
const TARGET = { behaviors: ['ticker-impl'] };

// @evidence replay-checks-time
test('a computed timer delay is evaluated on the recorded event and not the simulated stand-in', () => {
  const m = model();
  const faithful = rows([{ time: 0, event: 'start', payload: { ms: 7 } }, { time: 7, event: 'beat' }, { time: 14, event: 'beat' }]);
  const r = replayRecordedTrace(m, TARGET, faithful, { open: true });
  assert.equal(r.first, null, JSON.stringify(r.divergences));
  const early = replayRecordedTrace(m, TARGET, rows([{ time: 0, event: 'start', payload: { ms: 7 } }, { time: 5, event: 'beat' }]), { open: true }).first;
  assert.deepEqual([early?.kind, early?.direction, early?.expected], ['time', 'early', { earliest: 7, latest: 7 }]);
});

// @evidence replay-checks-time
test('a timer set again replaces its pending beat and a cancel drops it', () => {
  const m = model();
  // Restarted at 3 with 10: the beat of the first start (at 7) is gone, the next comes at 13; stopped at 15, no more.
  const trace = rows([
    { time: 0, event: 'start', payload: { ms: 7 } },
    { time: 3, event: 'start', payload: { ms: 10 } },
    { time: 13, event: 'beat' },
    { time: 15, event: 'stop' },
  ]);
  const r = replayRecordedTrace(m, TARGET, trace, { closed: true });
  assert.equal(r.first, null, JSON.stringify(r.divergences));
  // The beat the first start set, recorded anyway, is not predicted: the restart replaced it.
  const stale = replayRecordedTrace(m, TARGET, rows([
    { time: 0, event: 'start', payload: { ms: 7 } },
    { time: 3, event: 'start', payload: { ms: 10 } },
    { time: 7, event: 'beat' },
  ]), { open: true });
  assert.notEqual(stale.first, null);
});
