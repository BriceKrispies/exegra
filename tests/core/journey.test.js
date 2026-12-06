import { test } from 'node:test';
import assert from 'node:assert/strict';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { initEngine } from '../../src/core/engine.js';
import { lowerJourney } from '../../src/core/journey.js';

initEngine();

// A thread page with an optimistic reaction: pressing the reaction marks it pending at once, and the reply settles
// or reverts it. A link machine stands for the page's live connection.
const base = () => ({
  exegra: '0.1',
  system: { id: 'comments', name: 'Comments' },
  components: [
    { id: 'web', name: 'Web page', category: 'client' },
    { id: 'api', name: 'API', category: 'computational' },
  ],
  contracts: [
    { id: 'view-thread', name: 'Thread view', outputs: [{ name: 'count', type: 'number' }] },
    { id: 'react', name: 'React', inputs: [{ name: 'kind', type: 'string', optional: true }], outputs: [{ name: 'ok', type: 'boolean' }], errors: [{ name: 'refused' }] },
  ],
  events: [
    { id: 'thread-req', name: 'Thread requested', contract: 'view-thread', role: 'request' },
    { id: 'react-req', name: 'Reaction requested', contract: 'react', role: 'request', payload: [{ name: 'kind', type: 'string' }] },
    { id: 'react-ok', name: 'Reaction accepted', contract: 'react', role: 'response', payload: [{ name: 'ok', type: 'boolean' }] },
    { id: 'react-err', name: 'Reaction refused', contract: 'react', role: 'error', payload: [{ name: 'code', type: "'refused'" }] },
    { id: 'link-down', name: 'Link down' },
    { id: 'link-up', name: 'Link up' },
  ],
  behaviors: [
    { id: 'reaction', name: 'Reaction mark', subject: 'web', initial: 'idle',
      variables: [{ name: 'count', type: 'number', initial: 0 }],
      states: [{ id: 'idle', name: 'Idle' }, { id: 'pending', name: 'Pending' }, { id: 'settled', name: 'Settled' }, { id: 'reverted', name: 'Reverted' }],
      transitions: [
        { id: 'rx-press', from: 'idle', to: 'pending', on: 'react-req', effects: [{ set: 'count', to: 'count + 1' }] },
        { id: 'rx-ok', from: 'pending', to: 'settled', on: 'react-ok' },
        { id: 'rx-err', from: 'pending', to: 'reverted', on: 'react-err', effects: [{ set: 'count', to: 'count - 1' }] },
      ] },
    { id: 'server', name: 'Server', subject: 'api', initial: 'up',
      states: [{ id: 'up', name: 'Up' }],
      transitions: [
        { id: 'sv-refuse', from: 'up', to: 'up', on: 'react-req', faultOnly: true, effects: [{ emit: 'react-err', after: 5, payload: { code: "'refused'" } }] },
        { id: 'sv-react', from: 'up', to: 'up', on: 'react-req', effects: [{ emit: 'react-ok', after: 5, payload: { ok: 'true' } }] },
      ] },
    { id: 'live', name: 'Live link', subject: 'web', initial: 'open',
      states: [{ id: 'open', name: 'Open' }, { id: 'down', name: 'Down' }],
      transitions: [
        { id: 'lk-down', from: 'open', to: 'down', on: 'link-down' },
        { id: 'lk-up', from: 'down', to: 'open', on: 'link-up' },
      ] },
  ],
  faults: [
    { id: 'refuse-reaction', name: 'The server refuses the reaction', kind: 'enable-transition', transition: 'sv-refuse' },
    { id: 'lose-reply', name: 'The reply is lost', kind: 'drop-event', event: 'react-ok' },
  ],
  screens: [
    { id: 'thread', name: 'Thread', route: '/thread', viewModel: 'view-thread', kind: 'thread' },
    { id: 'done', name: 'Done', route: '/done', kind: 'done' },
  ],
  actions: [
    { id: 'act-like', screen: 'thread', label: 'Like', contract: 'react', arguments: {}, onSuccess: { navigate: { screen: 'done' } } },
  ],
  uiScenarios: [
    { id: 'ui-react', name: 'React to a comment', steps: [
      { goto: { screen: 'thread' } },
      { clickAction: { action: 'act-like' } },
      { expectRole: { role: 'button', name: 'Like', state: 'checked' } },
      { expectText: { text: 'Liked' } },
      { expectScreen: 'done' },
      { goOffline: true },
      { expectText: { text: 'Offline' } },
      { expectNoOverflow: true },
    ] },
  ],
  claims: [],
});

/** @param {any} evaluate @param {(d: any) => void} [mutate] */
function spec(evaluate, mutate = () => {}) {
  const d = base();
  /** @type {any[]} */ (d.claims).push({ id: 'j', kind: 'temporal', statement: 'A reaction shows as pending, then settles.', evaluate });
  mutate(d);
  return JSON.stringify(d);
}

const GOOD = {
  method: 'journey', journey: 'ui-react', behaviors: ['reaction', 'server', 'live'],
  link: { offline: 'link-down', online: 'link-up' },
  expect: [
    { step: 2, expr: "reaction.state == 'pending'" },
    { step: 3, expr: "reaction.state == 'settled' && reaction.count == 1" },
    { step: 6, expr: "live.state == 'down'" },
  ],
  negatives: [{ faults: ['refuse-reaction'] }, { faults: ['lose-reply'] }],
};

/** @param {string} text */
function load(text) {
  const { model, errorCount, diagnostics } = analyzeSpec(text);
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((d) => d.severity === 'error'), null, 1));
  return /** @type {any} */ (model);
}

// @evidence journey-claim-evaluated
test('a journey runs against the client behaviours: pending and settled and a navigation and the link with refusals as negatives', () => {
  const r = evaluateClaim(load(spec(GOOD)), 'j');
  assert.equal(r.status, 'verified', r.explanation);
  assert.equal(r.evaluator, 'exegra.journey/0.1');
  assert.equal(r.negatives?.length, 2);
  assert.ok(r.negatives?.every((n) => n.violated));
  // Text and layout steps are listed as not modelled, never counted.
  assert.deepEqual(r.notModelled?.map((n) => n.index), [7]);
  assert.match(r.scope, /step 7 \(expectNoOverflow\)/);
});

// @evidence journey-claim-evaluated
test('a journey whose expectation the model does not reach is violated at that step', () => {
  const bad = { ...GOOD, expect: [{ step: 2, expr: "reaction.state == 'settled'" }, { step: 3, expr: "reaction.state == 'pending'" }] };
  const r = evaluateClaim(load(spec(bad)), 'j');
  assert.equal(r.status, 'violated');
  assert.match(r.explanation, /journey step 3 \(expectText\)/);
});

// @evidence journey-claim-evaluated
test('a journey with no negative or a negative that does not break it is not verified', () => {
  const none = evaluateClaim(load(spec({ ...GOOD, negatives: undefined })), 'j');
  assert.equal(none.status, 'inconclusive', none.explanation);
  assert.match(none.explanation, /no negative/);
  // A refused reaction changes neither the link nor (without the navigation check) anything else the claim reads.
  const weak = evaluateClaim(load(spec({ ...GOOD, expect: [{ step: 6, expr: "live.state == 'down'" }], negatives: [{ faults: ['refuse-reaction'] }] }, (x) => { x.uiScenarios[0].steps[4] = { expectTitle: { text: 'Thread' } }; })), 'j');
  assert.notEqual(weak.status, 'verified');
  assert.match(weak.explanation, /did not violate it/);
});

// @evidence journey-claim-evaluated
test('without a link event going offline is not modelled - without any modelled expectation nothing is decided', () => {
  const d = JSON.parse(spec(GOOD));
  const low = lowerJourney(load(JSON.stringify(d)), { ...GOOD, link: undefined });
  assert.ok(low.notModelled.some((n) => n.kind === 'goOffline'));
  const only = { method: 'journey', journey: 'ui-react', behaviors: ['reaction', 'server', 'live'], expect: [], negatives: [{ faults: ['lose-reply'] }] };
  const s = spec(only, (x) => { x.uiScenarios[0].steps = x.uiScenarios[0].steps.filter((/** @type {any} */ st) => !('expectScreen' in st)); });
  const r = evaluateClaim(load(s), 'j');
  assert.equal(r.status, 'inconclusive');
  assert.match(r.explanation, /No expectation/);
});

// @evidence journey-claim-evaluated
test('the parameters of a journey claim are checked', () => {
  const bad = { ...GOOD, expect: [{ step: 1, expr: "reaction.state == 'pending'" }, { step: 2, expr: 'nobody.state == 1' }], acts: [{ step: 2, event: 'link-up' }], negatives: [{ scenario: 'x', faults: ['lose-reply'] }] };
  const { diagnostics } = analyzeSpec(spec(bad));
  const codes = diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
  assert.ok(codes.includes('claim.journey.expect'), codes.join());
  assert.ok(codes.includes('claim.journey.acts'), codes.join());
  assert.ok(codes.includes('claim.negative.scenario'), codes.join());
  assert.ok(codes.includes('expr.reference'), codes.join());
});
