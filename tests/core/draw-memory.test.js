// The Lean core's heap does not grow with the number of values a draw can take (docs/fidelity-worked-example.md,
// round 2). Deciding whether a draw is allowed used to build the distribution's whole support as a list, so one
// delay drawn uniformly from a million values peaked at 41 MB; membership is now decided by the range
// (Dist.supportMem, Dist.drawMem, proved equal to list membership). The readings are the allocator's peak on a fresh
// instance, which is deterministic for a build, so the comparison is exact.
import test from 'node:test';
import assert from 'node:assert/strict';
import { measureInput } from '../../tools/measure.js';

/** One behaviour that, on `go`, emits `done` after a delay drawn uniformly from `0..hi`, seeded. */
function input(/** @type {number} */ hi, /** @type {any} */ dist = { kind: 'uniform', lo: 0, hi }) {
  return JSON.stringify({
    format: 'exegra-sim-input', version: 2, time: { unit: 'us', perSecond: 1000000 },
    scenario: { id: 'draw', steps: [{ at: 0, event: 'go', payload: {} }], faults: [], stepLimit: 1000, seed: '42', horizon: null, warmup: null, stopAt: null, output: 'trace' },
    behaviors: [{ id: 'drawer', subject: 'pair', initial: 's', variables: [], states: ['s'], transitions: [
      { id: 't', from: 's', to: 's', on: 'go', guard: null, effects: [{ emit: 'done', after: dist }], faultOnly: false }] }],
    events: [{ id: 'go' }, { id: 'done' }], faults: [], routes: [], resources: [], links: [], workloads: [], requests: [],
  });
}
const peak = (/** @type {string} */ text) => {
  const m = measureInput(text, 1, () => process.memoryUsage());
  assert.ok(m.ok, m.ok ? '' : m.explanation);
  return m.readings['lean-heap-peak'];
};

// @evidence draw-memory-independent-of-support
test('the heap of a run with a uniform draw is the same for ten values and for a million', () => {
  const small = peak(input(10));
  assert.equal(peak(input(1000000)), small);
  assert.equal(peak(input(100000000)), small);
  // A table spanning a million values, likewise.
  const table = (/** @type {number} */ hi) => peak(input(0, { kind: 'table', points: [[0, 0], [4294967296, hi]] }));
  assert.equal(table(1000000), table(10));
});
