// The evaluation descriptor of every claim method (src/core/claim-methods.js): the method lists the evaluator,
// the strength analysis and the proof export dispatch on are derived from it, so each method must have one.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { CLAIM_METHODS, methodEvaluation, methodNeedsLean, methodsOf } from '../../src/core/claim-methods.js';
import { STRUCTURAL_EVALUATORS } from '../../src/core/claims/structural.js';

const FAMILIES = ['structural', 'data-model', 'trace', 'journey', 'replay', 'data-cases', 'refinement', 'composition', 'metric', 'liveness', 'lean', 'conformance', 'evidence', 'fidelity'];
const MODEL_FAMILIES = ['structural', 'data-model', 'trace', 'journey', 'replay', 'data-cases', 'refinement', 'composition'];

// @evidence claim-methods-described
test('every claim method has a complete evaluation descriptor', () => {
  for (const [method, def] of Object.entries(CLAIM_METHODS)) {
    const d = def.evaluation;
    assert.ok(d && typeof d === 'object', `${method}: no evaluation descriptor`);
    assert.ok(FAMILIES.includes(d.family), `${method}: family ${d.family}`);
    assert.ok(['modelCheck', 'traceCheck', 'statistical', 'leanTheorem', 'test', null].includes(d.factKind), `${method}: factKind ${d.factKind}`);
    assert.ok(d.footprint === 'graph' || d.footprint === 'all' || (Array.isArray(d.footprint) && d.footprint.length > 0), `${method}: footprint`);
    for (const k of /** @type {const} */ (['needsLean', 'theorem', 'basis'])) assert.equal(typeof d[k], 'boolean', `${method}: ${k}`);
    if (MODEL_FAMILIES.includes(d.family)) assert.ok(d.factKind === 'modelCheck' || d.factKind === 'traceCheck', `${method}: a model check gives a model or trace fact`);
    if (d.needsLean) assert.ok(d.theorem && d.factKind === 'leanTheorem', `${method}: needsLean names a theorem`);
    if (d.basis) assert.equal(d.footprint, 'graph', `${method}: basis is read from the relationship graph`);
    assert.deepEqual(methodEvaluation(method), d);
  }
});

// @evidence claim-methods-described
test('every structural and data-model method has an evaluator, and no other method does', () => {
  assert.deepEqual(Object.keys(STRUCTURAL_EVALUATORS).sort(), methodsOf('structural', 'data-model').sort());
});

// @evidence claim-methods-described
test('the derived method lists keep their members', () => {
  assert.deepEqual(methodsOf('trace'), ['state-invariant', 'precedes', 'within', 'quiet-after', 'eventually', 'never']);
  assert.deepEqual(Object.keys(CLAIM_METHODS).filter((m) => CLAIM_METHODS[m].evaluation.footprint === 'graph'), ['no-relationship', 'reachable', 'only-via', 'acyclic']);
  assert.deepEqual(methodsOf('composition').filter((m) => CLAIM_METHODS[m].evaluation.factKind === 'traceCheck'), ['refines-composition', 'environment-assumed', 'order-independent', 'transfers']);
  assert.deepEqual(Object.keys(CLAIM_METHODS).filter(methodNeedsLean), ['lean-theorem', 'conformance-verified-refinement']);
  assert.deepEqual(Object.keys(CLAIM_METHODS).filter((m) => CLAIM_METHODS[m].evaluation.theorem), ['state-invariant', 'lean-theorem', 'conformance-verified-refinement']);
  assert.equal(methodNeedsLean('no-such-method'), false);
  assert.equal(methodEvaluation(null), null);
});
