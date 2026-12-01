import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { engineInput, initEngine } from '../../src/core/engine.js';
import { applyPremises, proofPlan } from '../../src/core/proof-export.js';

initEngine();

const text = readFileSync(new URL('../fixtures/premises/spec.jsonc', import.meta.url), 'utf8');

/** @param {string} src */
function analyse(src) {
  return analyzeSpec(src);
}

/** @param {{diagnostics: any[]}} r */
function premiseErrors(r) {
  return r.diagnostics.filter((d) => d.code === 'scenario.premise' && d.severity === 'error');
}

// @evidence scenario-premises-active-in-exploration
test('a premise must be one of the scenario faults, and must enable or disable a transition', () => {
  const valid = analyse(text);
  assert.equal(valid.errorCount, 0, JSON.stringify(valid.diagnostics.filter((d) => d.severity === 'error'), null, 1));

  const notListed = analyse(text.replace('"faults": ["validation-fails", "submit-dropped"]', '"faults": ["submit-dropped"]'));
  assert.equal(premiseErrors(notListed).length, 1);
  assert.match(premiseErrors(notListed)[0].message, /not one of its faults/);

  const dropEvent = analyse(text.replace('"premises": ["validation-fails"]', '"premises": ["submit-dropped"]'));
  assert.equal(premiseErrors(dropEvent).length, 1);
  assert.match(premiseErrors(dropEvent)[0].message, /enable-transition or disable-transition/);
});

// @evidence scenario-premises-active-in-exploration
test('applyPremises makes the faultOnly transition ordinary and removes the premise fault from the input', () => {
  const r = analyse(text);
  assert.ok(r.model);
  const model = r.model;
  const input = engineInput(model, 'rejected');
  const reject = input.behaviors.find((b) => b.id === 'validator-flow')?.transitions.find((t) => t.id === 'v-reject');
  assert.equal(reject?.faultOnly, true);
  assert.ok(input.faults.some((f) => f.id === 'validation-fails'));

  applyPremises(model, 'rejected', input);

  assert.equal(reject?.faultOnly, false);
  assert.equal(input.faults.some((f) => f.id === 'validation-fails'), false);
  assert.deepEqual(input.scenario.faults, ['submit-dropped']);
  assert.ok(input.faults.some((f) => f.id === 'submit-dropped'));
});

// @evidence scenario-premises-active-in-exploration
test('the exploration plan keeps the premise active and names it apart from the optional faults', () => {
  const r = analyse(text);
  assert.ok(r.model);
  const plan = proofPlan(r.model, 'rejected');
  assert.deepEqual(plan.premises, ['validation-fails']);
  assert.deepEqual(plan.faults, ['submit-dropped']);
  assert.equal(plan.input.behaviors.find((b) => b.id === 'validator-flow')?.transitions.find((t) => t.id === 'v-reject')?.faultOnly, false);
});
