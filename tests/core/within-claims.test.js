import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { initEngine } from '../../src/core/engine.js';

initEngine();

const text = readFileSync(new URL('../fixtures/within/spec.jsonc', import.meta.url), 'utf8');
const { model, errorCount, diagnostics } = analyzeSpec(text);
assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((d) => d.severity === 'error'), null, 1));
assert.ok(model);

const claim = (/** @type {string} */ id) => evaluateClaim(model, id);

// @evidence claims-within-bounded-response
test('within: a refresh inside the bound is verified - a slow origin past it violates', () => {
  const ok = claim('within-ok');
  assert.equal(ok.status, 'verified');
  assert.equal(ok.counterexample, undefined);
  const slow = claim('within-slow');
  assert.equal(slow.status, 'violated');
  assert.equal(slow.counterexample.scenario, 'slow');
});

// @evidence claims-within-bounded-response
test('within: a trigger still unanswered when the run ends violates', () => {
  const lost = claim('within-lost');
  assert.equal(lost.status, 'violated');
  assert.equal(lost.counterexample.scenario, 'lost');
});

// @evidence claims-within-bounded-response
test('within whose trigger never occurs is vacuous so inconclusive', () => {
  assert.equal(claim('within-vacuous').status, 'inconclusive');
});

// @evidence claims-quiet-after-bound
test('quiet-after: no stale serve after the bound is verified - a slow origin violates', () => {
  const ok = claim('quiet-ok');
  assert.equal(ok.status, 'verified');
  assert.match(ok.scope, /happy/);
  const slow = claim('quiet-slow');
  assert.equal(slow.status, 'violated');
  assert.equal(slow.counterexample.scenario, 'slow');
});
