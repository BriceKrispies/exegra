// crash-instance (docs/simulation.md, "crash-instance"): an instance stops at a time, loses its timers,
// its waiting requests and the units it holds or is served, restarts in its initial state after a delay at
// a new incarnation, and entries made for the old incarnation never reach the new one.
//
// tests/fixtures/crash/crash-server.json: a client sends three requests (at 0, 50 and 150) with a 30 us
// timeout, routed round-robin over two servers that serve each with 20 us of CPU and set a 50 us timer;
// server 0 crashes at 10 while serving the first, broadcasts server-down, and restarts at 110.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { REPO_ROOT } from '../../tools/conformance.js';
import { initEngine, runEngineText, runScenario } from '../../src/core/engine.js';
import { parseSpec } from '../../src/core/parse.js';
import { validateModel } from '../../src/core/validate.js';

/** @returns {any} */
const fixture = () => JSON.parse(fs.readFileSync(path.join(REPO_ROOT, 'tests', 'fixtures', 'crash', 'crash-server.json'), 'utf8'));
/** @param {any} input @returns {any} */
function run(input) { initEngine(); return JSON.parse(runEngineText(JSON.stringify(input))); }
/** @param {any} st */
const label = (st) => `${st.time}:${st.kind}:${st.event?.id ?? st.event?.kind ?? ''}`;

// The crash removes the server's work, a broadcast skips it, routes avoid it, and it restarts fresh.
// @evidence crash-instance-stops-and-restarts
test('a crashed server loses its work and is avoided until it restarts at a new incarnation', () => {
  const t = run(fixture());
  assert.equal(t.outcome, 'quiescent');
  assert.equal(t.semantics, 'legacy', 'a crash is outside the behaviour calculus');
  const crash = t.steps.find((/** @type {any} */ s) => s.time === 10 && s.kind === 'fault-edge');
  assert.deepEqual(crash.faults, [{ fault: 'crash-0', effect: 'crashed' }]);
  assert.deepEqual(crash.resources.map((/** @type {any} */ r) => [r.action, r.reason]), [['released', 'crash']], 'its CPU units are released');
  const down = t.steps.find((/** @type {any} */ s) => s.event?.id === 'server-down');
  assert.equal(down.ignored.length, 1, 'the broadcast skips the down instance');
  assert.ok(t.steps.some((/** @type {any} */ s) => s.time === 30 && s.event?.id === 'gaveup'), 'the first request times out');
  assert.ok(!t.steps.some((/** @type {any} */ s) => s.time === 50 && s.event?.id === 'tick'), 'its timer was removed');
  const served = t.steps.filter((/** @type {any} */ s) => s.event?.id === 'served').map((/** @type {any} */ s) => [s.time, s.event.target.instance, s.event.target.incarnation]);
  assert.deepEqual(served, [[70, 1, 0], [170, 0, 1]], 'the up server serves the second; the restarted one, at incarnation 1, the third');
  assert.ok(t.steps.some((/** @type {any} */ s) => s.time === 110 && s.faults?.some((/** @type {any} */ f) => f.effect === 'restarted')));
  assert.deepEqual(t.final.incarnations, { client: 0, 'server#0': 1, 'server#1': 0 });
  assert.deepEqual(t.final.down, []);
  assert.deepEqual(t.final.machines.client.vars, { ok: 2, failed: 1, downs: 1 });
});

// A reply made for the incarnation that crashed is dropped as stale at the new one.
// @evidence crash-instance-stops-and-restarts
test('a reply to an earlier incarnation is dropped as stale', () => {
  const input = fixture();
  // the server answers the requester directly, 40 us later; the client crashes at 10 and is back at 20
  const server = input.behaviors.find((/** @type {any} */ b) => b.id === 'server');
  server.transitions[0].effects = [{ emit: 'resp', after: 40, target: 'reply' }];
  input.faults = [{ id: 'crash-client', kind: 'crash-instance', behavior: 'client', instance: 0, at: 10, restartAfter: { kind: 'fixed', value: 10 } }];
  input.scenario.faults = ['crash-client'];
  input.scenario.steps = [{ at: 0, event: 'go' }];
  const t = run(input);
  const resp = t.steps.find((/** @type {any} */ s) => s.event?.id === 'resp');
  assert.equal(resp.kind, 'drop');
  assert.deepEqual(resp.faults, [{ fault: 'crash-client', effect: 'stale' }]);
  assert.deepEqual(t.final.machines.client, { state: 'idle', vars: { ok: 0, failed: 0, downs: 0 } }, 'the client restarted in its initial state and never got the reply');
});

// A targeted entry to an instance that is down is dropped as crashed; a crash of a missing or down instance does nothing.
// @evidence crash-instance-stops-and-restarts
test('entries to a down instance are dropped and a crash of a missing instance does nothing', () => {
  const input = fixture();
  input.faults[0].restartAfter = null;
  input.faults.push({ id: 'crash-missing', kind: 'crash-instance', behavior: 'server', instance: 9, at: 5 });
  input.scenario.faults = ['crash-0', 'crash-missing'];
  input.scenario.steps.push({ at: 60, event: 'tick', target: { behavior: 'server', instance: 0 } });
  const t = run(input);
  assert.ok(t.steps.some((/** @type {any} */ s) => s.time === 5 && s.faults?.[0]?.fault === 'crash-missing' && !s.resources?.length));
  const tick = t.steps.find((/** @type {any} */ s) => s.time === 60 && s.event?.id === 'tick');
  assert.equal(tick.kind, 'drop');
  assert.deepEqual(tick.faults, [{ fault: 'crash-0', effect: 'crashed' }]);
  assert.deepEqual(t.final.down, ['server#0']);
});

/** @param {any} fault @param {string} [timeUnit] */
function spec(fault, timeUnit = 'ms') {
  return JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' }, components: [{ id: 'c', name: 'C', category: 'computational' }],
    events: [{ id: 'go', name: 'Go' }, { id: 'beat', name: 'Beat' }, { id: 'down', name: 'Down', payload: [{ name: 'behavior', type: 'string' }, { name: 'instance', type: 'number' }] }],
    behaviors: [
      { id: 'node', name: 'Node', subject: 'c', initial: 'up', instances: { count: 2 }, variables: [{ name: 'beats', type: 'number', initial: 0 }], states: [{ id: 'up', name: 'Up' }],
        transitions: [{ id: 'node-go', from: 'up', to: 'up', on: 'go', effects: [{ timer: 'hb', after: '30 ms', emit: 'beat' }] },
                      { id: 'node-beat', from: 'up', to: 'up', on: 'beat', effects: [{ set: 'beats', to: 'beats + 1' }, { timer: 'hb', after: '30 ms', emit: 'beat' }] }] },
      { id: 'watcher', name: 'Watcher', subject: 'c', initial: 'w', variables: [{ name: 'downs', type: 'number', initial: 0 }], states: [{ id: 'w', name: 'W' }],
        transitions: [{ id: 'watcher-down', from: 'w', to: 'w', on: 'down', effects: [{ set: 'downs', to: 'downs + 1' }] }] },
    ],
    faults: [{ id: 'node-crash', name: 'Node 1 crashes', ...fault }],
    scenarios: [{ id: 'sc', name: 'Sc', behaviors: ['node', 'watcher'], timeUnit, stopAt: '200 ms', steps: [{ at: 0, event: 'go' }], faults: ['node-crash'] }],
  });
}
/** @param {string} text */
const errors = (text) => validateModel(/** @type {any} */ (parseSpec(text).model)).filter((d) => d.severity === 'error').map((d) => d.code);

// In a specification: durations in units, a heartbeat that stops while the node is down and starts over after.
// @evidence crash-instance-stops-and-restarts
test('a specification crashes an instance with durations and restarts it in its initial state', () => {
  const text = spec({ kind: 'crash-instance', behavior: 'node', instance: 1, at: '45 ms', restartAfter: '50 ms', notify: 'down' });
  assert.deepEqual(errors(text), []);
  initEngine();
  const t = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
  const beats = (/** @type {number} */ i) => t.steps.filter((/** @type {any} */ s) => s.event?.id === 'beat' && s.fired?.some((/** @type {any} */ f) => f.instance === i)).map((/** @type {any} */ s) => s.time);
  assert.deepEqual(beats(0), [30, 60, 90, 120, 150, 180], 'node 0 beats every 30 ms');
  assert.deepEqual(beats(1), [30], 'node 1 beats once, crashes at 45 and restarts at 95 with no timer');
  assert.equal(t.final.machines['node#1'].vars.beats, 0, 'its state was lost');
  assert.equal(t.final.machines.watcher.vars.downs, 1);
});

// Validation: a crash names a behavior, an instance it has and a time, and takes no window.
// @evidence crash-instance-stops-and-restarts
test('validation of crash-instance faults', () => {
  assert.ok(errors(spec({ kind: 'crash-instance', behavior: 'node', at: '1 ms' })).includes('fault.missing'));
  assert.ok(errors(spec({ kind: 'crash-instance', behavior: 'node', instance: 2, at: '1 ms' })).includes('fault.value'));
  assert.ok(errors(spec({ kind: 'crash-instance', behavior: 'node', instance: 0, at: '1 ms', window: { at: '1 ms' } })).includes('fault.value'));
});

/** A deployment: hosts a and b; service one on a (with a worker, its logical child), service two on b.
 * @param {any} fault */
function deployment(fault) {
  const beh = (/** @type {string} */ id, /** @type {string} */ subject) => ({ id, name: id, subject, initial: 'up', instances: { count: 2 },
    variables: [{ name: 'beats', type: 'number', initial: 0 }], states: [{ id: `${id}-up`, name: 'Up' }],
    transitions: [{ id: `${id}-go`, from: `${id}-up`, to: `${id}-up`, on: 'go', effects: [{ timer: 'hb', after: '30 ms', emit: 'beat' }] },
                  { id: `${id}-beat`, from: `${id}-up`, to: `${id}-up`, on: 'beat', effects: [{ set: 'beats', to: 'beats + 1' }, { timer: 'hb', after: '30 ms', emit: 'beat' }] }] });
  const behaviors = [beh('one', 'svc-one'), beh('worker', 'svc-one-worker'), beh('two', 'svc-two')].map((b) => ({ ...b, initial: `${b.id}-up` }));
  return JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' },
    components: [{ id: 'host-a', name: 'Host A', category: 'computational' }, { id: 'host-b', name: 'Host B', category: 'computational' },
                 { id: 'svc-one', name: 'One', category: 'computational' }, { id: 'svc-one-worker', name: 'Worker', category: 'computational', parent: 'svc-one' },
                 { id: 'svc-two', name: 'Two', category: 'computational' }],
    hierarchies: [{ id: 'deployment', name: 'Deployment', groups: [{ parent: 'host-a', members: ['svc-one'] }, { parent: 'host-b', members: ['svc-two'] }] }],
    events: [{ id: 'go', name: 'Go' }, { id: 'beat', name: 'Beat' }, { id: 'node-down', name: 'Node down', payload: [{ name: 'node', type: 'string' }] }],
    behaviors,
    faults: [{ id: 'host-down', name: 'Host down', ...fault }],
    scenarios: [{ id: 'sc', name: 'Sc', behaviors: ['one', 'worker', 'two'], timeUnit: 'ms', stopAt: '100 ms', steps: [{ at: 0, event: 'go' }], faults: ['host-down'] }],
  });
}

// A node going down stops every instance placed on it, through its logical children, and nothing else.
// @evidence crash-node-stops-its-instances
test('a host that goes down stops the services placed on it and their logical children', () => {
  const text = deployment({ kind: 'crash-node', node: 'host-a', hierarchy: 'deployment', at: '45 ms', restartAfter: '20 ms', notify: 'node-down' });
  assert.deepEqual(errors(text), []);
  initEngine();
  const t = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
  assert.equal(t.outcome, 'stopped', 'the heartbeats run until stopAt');
  const crash = t.steps.find((/** @type {any} */ s) => s.faults?.some((/** @type {any} */ f) => f.effect === 'crashed'));
  assert.equal(crash.time, 45);
  assert.deepEqual(t.final.incarnations, { 'one#0': 1, 'one#1': 1, 'worker#0': 1, 'worker#1': 1, 'two#0': 0, 'two#1': 0 });
  assert.deepEqual(['one#0', 'worker#1', 'two#0'].map((k) => t.final.machines[k].vars.beats), [0, 0, 3], 'host b kept beating; host a restarted with nothing');
  const restarts = t.steps.filter((/** @type {any} */ s) => s.faults?.some((/** @type {any} */ f) => f.effect === 'restarted')).map((/** @type {any} */ s) => s.time);
  assert.deepEqual(restarts, [65, 65, 65, 65]);
  const down = t.steps.find((/** @type {any} */ s) => s.event?.id === 'node-down');
  assert.deepEqual(down.event.payload, { node: 'host-a' });
});

// A node with nothing of the scenario on it is refused when the scenario is lowered, not run as a silent no-op.
// @evidence crash-node-stops-its-instances
test('a crash of a node on which nothing runs is an error', () => {
  const text = deployment({ kind: 'crash-node', node: 'host-b', at: '45 ms' });
  initEngine();
  assert.throws(() => runScenario(/** @type {any} */ (parseSpec(text).model), 'sc'), /crashes node "host-b", on which no behavior of the scenario runs/);
  assert.ok(errors(deployment({ kind: 'crash-node', at: '1 ms' })).includes('fault.missing'));
});

// A paused server holds what reaches it until the pause ends, and answers late: the client has given up.
// tests/fixtures/crash/pause-server.json: server 1 is paused from 40 to 100 us; the request at 50 is routed to it.
// @evidence pause-instance-defers-delivery
test('a paused server handles a request only after the pause and after its client gave up', () => {
  const t = run(JSON.parse(fs.readFileSync(path.join(REPO_ROOT, 'tests', 'fixtures', 'crash', 'pause-server.json'), 'utf8')));
  assert.equal(t.outcome, 'quiescent');
  const req = t.steps.find((/** @type {any} */ s) => s.time === 50 && s.event?.id === 'req');
  assert.deepEqual(req.faults, [{ fault: 'pause-1', effect: 'paused' }], 'the routed request is deferred');
  assert.equal(req.fired.length, 0);
  assert.ok(t.steps.some((/** @type {any} */ s) => s.time === 80 && s.event?.id === 'gaveup'), 'the client times out');
  const late = t.steps.find((/** @type {any} */ s) => s.time === 100 && s.event?.id === 'req');
  assert.deepEqual([late.event.target.instance, late.fired.map((/** @type {any} */ f) => f.transition)], [1, ['serve']], 'the server serves it at the end of the pause');
  const resp = t.steps.find((/** @type {any} */ s) => s.time === 120 && s.event?.id === 'resp');
  assert.equal(resp.fired.length, 0, 'its answer comes when nobody waits for it');
  assert.deepEqual(t.final.machines['server#1'].vars, { served: 1, ticks: 1 }, 'the server kept its state');
});

// In a specification: the heartbeat timer that falls in the pause fires at its end, and the beats go on from there.
// @evidence pause-instance-defers-delivery
test('a specification pauses an instance: its timer fires at the end of the pause and its state is kept', () => {
  const text = spec({ kind: 'pause-instance', behavior: 'node', instance: 1, window: { at: '40 ms', until: '100 ms' } });
  assert.deepEqual(errors(text), []);
  initEngine();
  const t = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
  const beats = t.steps.filter((/** @type {any} */ s) => s.event?.id === 'beat' && s.fired?.some((/** @type {any} */ f) => f.instance === 1)).map((/** @type {any} */ s) => s.time);
  assert.deepEqual(beats, [30, 100, 130, 160, 190]);
  assert.equal(t.final.machines['node#1'].vars.beats, 5);
  assert.ok(errors(spec({ kind: 'pause-instance', behavior: 'node', instance: 1, window: { at: '40 ms' } })).includes('fault.value'));
});

// A clock that runs fast fires its timers early, and an offset clock reads time ahead.
// @evidence clock-skew-shifts-time-and-timers
test('a skewed clock: timers on a fast clock fire early', () => {
  const text = spec({ kind: 'clock-skew', behavior: 'node', instance: 1, rate: { num: 3, den: 2 }, offset: '100 ms' });
  assert.deepEqual(errors(text), []);
  initEngine();
  const t = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
  const beats = (/** @type {number} */ i) => t.steps.filter((/** @type {any} */ s) => s.event?.id === 'beat' && s.fired?.some((/** @type {any} */ f) => f.instance === i)).map((/** @type {any} */ s) => s.time);
  assert.deepEqual(beats(0), [30, 60, 90, 120, 150, 180], 'the other node keeps time');
  assert.deepEqual(beats(1), [20, 40, 60, 80, 100, 120, 140, 160, 180, 200], 'a 30 ms timer on a clock 1.5 times fast fires every 20 ms');
  assert.ok(errors(spec({ kind: 'clock-skew', behavior: 'node', instance: 1, rate: { num: 0, den: 1 } })).includes('fault.value'));
});

// time read by a skewed instance, in an expression
// @evidence clock-skew-shifts-time-and-timers
test('an expression on a skewed instance reads its clock', () => {
  const text = JSON.stringify({
    exegra: '0.1', system: { id: 's', name: 'S' }, components: [{ id: 'c', name: 'C', category: 'computational' }],
    events: [{ id: 'go', name: 'Go' }],
    behaviors: [{ id: 'node', name: 'Node', subject: 'c', initial: 'up', instances: { count: 2 }, variables: [{ name: 'stamp', type: 'number', initial: 0 }], states: [{ id: 'up', name: 'Up' }],
      transitions: [{ id: 'node-go', from: 'up', to: 'up', on: 'go', effects: [{ set: 'stamp', to: 'time' }] }] }],
    faults: [{ id: 'skew', name: 'Skew', kind: 'clock-skew', behavior: 'node', instance: 1, rate: { num: 3, den: 2 }, offset: '-10 ms' }],
    scenarios: [{ id: 'sc', name: 'Sc', behaviors: ['node'], timeUnit: 'ms', steps: [{ at: 60, event: 'go' }], faults: ['skew'] }],
  });
  assert.deepEqual(errors(text), []);
  initEngine();
  const t = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
  assert.deepEqual([t.final.machines['node#0'].vars.stamp, t.final.machines['node#1'].vars.stamp], [60, 80], '60 * 3 / 2 - 10 = 80');
});

// A model with request classes: a timed scenario that measures nothing runs without a horizon.
// @evidence request-classes-only-where-measured
test('a timed scenario in a model with request classes needs no horizon unless it measures', () => {
  const text = spec({ kind: 'crash-instance', behavior: 'node', instance: 1, at: '45 ms' }).replace('"scenarios":', '"requestClasses":[{"id":"rq","start":{"event":"go"},"ends":[{"event":"beat","outcome":"ok"}]}],"scenarios":');
  assert.deepEqual(errors(text), []);
  initEngine();
  const t = runScenario(/** @type {any} */ (parseSpec(text).model), 'sc');
  assert.equal(t.outcome, 'stopped');
  assert.equal(t.metrics, undefined, 'nothing is measured');
});
