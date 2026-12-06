import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { initEngine } from '../../src/core/engine.js';
import { exploreClaims } from '../../tools/claim-explorer.js';

initEngine();

/** @param {string} name */
function load(name) {
  const text = readFileSync(new URL(`../fixtures/false-greens/${name}`, import.meta.url), 'utf8');
  const { model, errorCount, diagnostics } = analyzeSpec(text);
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((d) => d.severity === 'error'), null, 1));
  assert.ok(model);
  return model;
}

// @evidence claims-explore-nondeterministic-scenarios
test('a lost update that only one draw of a random delay causes is found by exploration', async () => {
  const model = load('lost-update-draw.jsonc');
  const explorations = await exploreClaims(model);
  const r = evaluateClaim(model, 'store-no-lost-write', { explorations });
  assert.equal(r.status, 'violated');
  assert.match(r.explanation, /explor/i);
});

// @evidence claims-vacuous-not-verified
test('an implication whose antecedent is never true is not verified and says vacuous', () => {
  const model = load('vacuous-invariant.jsonc');
  const r = evaluateClaim(model, 'alarm-acknowledged-when-raised');
  assert.equal(r.status, 'inconclusive');
  assert.match(r.explanation, /vacuous/i);
});

// @evidence claims-sole-writer-negatives-weak
test('a claim whose only negative enables the sole-writer defect is not verified', () => {
  const model = load('sole-writer-defect.jsonc');
  const r = evaluateClaim(model, 'ledger-no-drift');
  assert.equal(r.status, 'inconclusive');
  assert.match(r.explanation, /Weak: every negative|Vacuous:/);
});

// @evidence never-trigger-judges-vacuity
test('a never claim that names its trigger is judged on the attempt and not on an upstream-gated producer', () => {
  const model = load('never-gated.jsonc');
  const plain = evaluateClaim(model, 'disabled-never-writes-untriggered');
  assert.equal(plain.status, 'inconclusive');
  assert.match(plain.explanation, /vacuous/i);
  const named = evaluateClaim(model, 'disabled-never-writes');
  assert.doesNotMatch(named.explanation, /vacuous/i);
  assert.equal(named.status, 'verified', named.explanation);
});
