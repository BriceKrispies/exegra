// Write contention (docs/simulation.md, "Contention: one version key versus per-entity keys"): the
// same optimistic-concurrency writers against one shared version key and against a version per
// entity. The conflict-ratio claim must be violated for the shared key and hold per entity.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { fileURLToPath } from 'node:url';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { initEngine } from '../../src/core/engine.js';

initEngine();

const FIXTURE = fileURLToPath(new URL('../fixtures/contention/spec.jsonc', import.meta.url));

/** @returns {any} */
function load() {
  const { model, errorCount, diagnostics } = analyzeSpec(fs.readFileSync(FIXTURE, 'utf8'));
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((d) => d.severity === 'error'), null, 1));
  assert.ok(model);
  return model;
}

// @evidence metric-contention-discriminates
test('the conflict-ratio claim is violated for one shared version key and holds per entity, at the same seeds', () => {
  const model = load();
  const shared = evaluateClaim(model, 'conflict-ratio-bounded-shared');
  const perEntity = evaluateClaim(model, 'conflict-ratio-bounded-per-entity');
  assert.equal(shared.status, 'violated', shared.explanation);
  assert.equal(perEntity.status, 'model-holds', perEntity.explanation);
  assert.match(shared.explanation, /59 runs/);
  assert.match(perEntity.explanation, /59 runs/);
});
