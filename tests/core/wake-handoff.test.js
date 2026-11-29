// Wake handoff on resources (docs/simulation.md, "Resources"): a release frees the units and wakes
// the oldest sleeping waiter after a drawn wake-up delay; a request made while units are free takes
// them at once (barging); a woken waiter that finds the units taken sleeps again at the end of the
// queue; a waiter removed from the queue leaves no wake step behind.
//
// The fixture tests/fixtures/resources/wake-barge.json: four workers share a lock of capacity 1 with
// a fixed wake-up delay of 50 us and hold it while they use a CPU for 100 us. Workers 0, 1 and 2 ask
// at 0; worker 3 asks at 120, while worker 1, woken by the release at 100, has not yet run.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { REPO_ROOT } from '../../tools/conformance.js';
import { initEngine, runEngineText } from '../../src/core/engine.js';

const FIXTURE = path.join(REPO_ROOT, 'tests', 'fixtures', 'resources', 'wake-barge.json');

/** @returns {any} */
function fixture() {
  return JSON.parse(fs.readFileSync(FIXTURE, 'utf8'));
}

/** @param {any} input @returns {any} */
function run(input) {
  initEngine();
  return JSON.parse(runEngineText(JSON.stringify(input)));
}

/** The instances that received `got` (the lock granted), in order, with the time. @param {any} trace */
function grants(trace) {
  return trace.steps
    .filter((/** @type {any} */ st) => st.kind === 'deliver' && st.event?.id === 'got')
    .map((/** @type {any} */ st) => [st.event.target.instance, st.time]);
}

/** The lock's resource records as `action@time`. @param {any} trace */
function lockActions(trace) {
  return trace.steps.flatMap((/** @type {any} */ st) =>
    (st.resources ?? []).filter((/** @type {any} */ r) => r.resource === 'lock').map((/** @type {any} */ r) => `${r.action}@${st.time}`));
}

// A release wakes and grants nothing; the request made at 120 takes the free lock ahead of the woken waiter, which requeues at its wake step behind worker 2.
// @evidence wake-handoff-lets-running-requesters-barge
test('wake handoff: a running requester barges past a woken waiter, which requeues at the end', () => {
  const trace = run(fixture());
  assert.equal(trace.outcome, 'quiescent');
  assert.equal(trace.semantics, 'legacy', 'wake handoff runs on the legacy interpreter (outside the calculus)');
  assert.deepEqual(grants(trace), [[0, 0], [3, 120], [2, 270], [1, 420]]);
  const actions = lockActions(trace);
  // A release only wakes: no grant at 100, 220 or 370.
  for (const t of [100, 220, 370]) {
    assert.ok(actions.includes(`released@${t}`) && actions.includes(`woken@${t}`), `release and wake at ${t}`);
    assert.ok(!actions.includes(`granted@${t}`), `no grant at the release at ${t}`);
  }
  assert.ok(actions.includes('requeued@150'), 'worker 1 finds the lock taken at its wake step and requeues');
  const wakes = trace.steps.filter((/** @type {any} */ st) => st.kind === 'wake').map((/** @type {any} */ st) => st.time);
  assert.deepEqual(wakes, [150, 270, 420], 'each wake step comes 50 us after the release that woke it');
});

// The same input with immediate handoff serves the workers in arrival order with no wake step.
// @evidence wake-handoff-lets-running-requesters-barge
test('immediate handoff grants the oldest waiter at the release, with no wake step', () => {
  const input = fixture();
  delete input.resources[0].handoff;
  const trace = run(input);
  assert.deepEqual(grants(trace), [[0, 0], [1, 100], [2, 200], [3, 300]]);
  assert.ok(!trace.steps.some((/** @type {any} */ st) => st.kind === 'wake'));
});

// A waiter that times out while being woken leaves no wake step, and the freed promise wakes the next sleeper.
// @evidence wake-handoff-lets-running-requesters-barge
test('a waiter removed while being woken leaves no wake step behind', () => {
  const input = fixture();
  // worker 1 (asked at 0) is woken at 100 for 150 and times out at 120; worker 2 asks at 60, so its
  // own timeout would be at 180.
  input.resources[0].classes = [{ id: 'default', priority: 0, reserved: 0, limit: null, queueBound: null, maxWait: 120 }];
  input.scenario.steps = input.scenario.steps.slice(0, 3);
  input.scenario.steps[2].at = 60;
  const trace = run(input);
  const actions = lockActions(trace);
  assert.ok(actions.includes('timed-out@120'), 'worker 1 times out while being woken');
  assert.ok(!trace.steps.some((/** @type {any} */ st) => st.kind === 'wake' && st.time === 150), 'its wake step is gone');
  assert.ok(actions.includes('woken@120'), 'the units it was promised wake the next sleeper at once');
  assert.deepEqual(grants(trace), [[0, 0], [2, 170]], 'worker 2, woken at 120, is granted at its wake step');
  assert.deepEqual(trace.steps.filter((/** @type {any} */ st) => st.kind === 'wake').map((/** @type {any} */ st) => st.time), [170]);
});

// Wake handoff is refused on a priority resource.
// @evidence wake-handoff-lets-running-requesters-barge
test('wake handoff needs fifo discipline', () => {
  const input = fixture();
  input.resources[0].discipline = 'priority';
  initEngine();
  assert.throws(() => runEngineText(JSON.stringify(input)), /resources\[0\]: "handoff\.wake" needs discipline fifo\./);
});
