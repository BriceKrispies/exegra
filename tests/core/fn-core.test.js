// The business-language core (docs/business-language.md, section 9): the Lean evaluator (fn.run,
// formal/Exegra/Fn) is normative and the JavaScript evaluator (src/core/function.js) is held to it. The shared case
// table tests/fixtures/fn-cases.json takes its expected outcomes from Lean (node tools/fn-cases.js --write); every
// function example of the fixture specifications runs on both evaluators. Needs `npm run build:formal-wasm`.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { analyzeSpec } from '../../src/core/analyze.js';
import { initLean } from '../../src/core/lean.js';
import { caseTableSpec, elaborateProgram, runSurfaceCase, runCoreCase, compareExamples, ratText, agree } from '../../src/core/function-core.js';
import { spec as functionsSpec } from '../fixtures/functions/fixtures.js';
import { spec as derivationsSpec } from '../fixtures/derivations/fixtures.js';
import { spec as formatGapsSpec } from '../fixtures/format-gaps/fixtures.js';

const TABLE = JSON.parse(readFileSync(fileURLToPath(new URL('../fixtures/fn-cases.json', import.meta.url)), 'utf8'));
const { model } = analyzeSpec(caseTableSpec(TABLE));
const program = elaborateProgram(model);

test('the case table is well formed', () => {
  assert.equal(TABLE.format, 'exegra-fn-cases');
  assert.ok(TABLE.cases.length >= 60 && TABLE.core.length >= 20);
  for (const c of [...TABLE.cases, ...TABLE.core]) assert.ok(c.expect && typeof c.name === 'string', c.name);
  for (const c of TABLE.cases) assert.ok(!c.jsDiffers || (c.jsDiffers.reason && /^EX-\d+$/.test(c.jsDiffers.task)), c.name);
});

for (const [i, c] of TABLE.cases.entries()) {
  // One test per surface case on the JavaScript evaluator; a recorded difference must still differ.
  test(`fn case on the JavaScript evaluator: ${c.name}`, () => {
    const { js } = runSurfaceCase(program, model, c, i);
    // A fault agrees when it is of the same kind: the core tells an operand or a conversion out of range from an overflow.
    if (c.jsDiffers) assert.ok(!agree(js, c.expect), `${c.name} now agrees with Lean: remove jsDiffers`);
    else assert.ok(agree(js, c.expect), `JavaScript ${JSON.stringify(js)} but Lean ${JSON.stringify(c.expect)}`);
  });
}

// Every surface case elaborated and run on the Lean core gives the outcome the table records.
// @evidence fn-core-examples-agree
test('fn cases on the Lean core: every surface case gives the expected outcome', () => {
  initLean();
  for (const [i, c] of TABLE.cases.entries()) assert.deepEqual(runSurfaceCase(program, model, c, i).lean, c.expect, c.name);
});

// Core programs run on the Lean core alone: decimal rounding in every mode and the core's own checks.
// @evidence fn-core-examples-agree
test('fn core cases: decimals and the checks of the core give the expected outcome', () => {
  for (const c of TABLE.core) assert.deepEqual(runCoreCase(c), c.expect, c.name);
});

/** Functions outside the core, by fixture, with the start of the reason. */
const REFUSED = {
  functions: ['policy-step: eval', 'authorize: it calls', 'holds-role: eval', 'role-declared: check', 'print-rule: print', 'request-text: format', 'debug-texts: format', 'json-text: format', 'node-text: format', 'kind-rule: format', 'parse-time: parseTime'],
  derivations: [],
  'format-gaps': ['policy-step: eval', 'authorize: it calls', 'holds-role: eval', 'role-declared: check', 'print-rule: print', 'request-text: format', 'debug-texts: format', 'json-text: format', 'node-text: format', 'kind-rule: format', 'parse-time: parseTime', 'blank-view: the type json', 'empty-block: null where json', 'author-name: eval', 'author-name-unfollowed: eval'],
};

// Every example of the fixture specifications that the elaborator accepts gives the same outcome on both
// evaluators; the functions it refuses are exactly those outside the core.
// @evidence fn-core-examples-agree
test('fixture examples agree on the Lean core and the JavaScript evaluator', () => {
  initLean();
  let compared = 0;
  for (const [name, text] of /** @type {[keyof typeof REFUSED, string][]} */ ([['functions', functionsSpec()], ['derivations', derivationsSpec()], ['format-gaps', formatGapsSpec()]])) {
    const r = compareExamples(analyzeSpec(text).model);
    for (const c of r.compared) assert.ok(c.agree, `${name} ${c.fn} example ${c.example}: JavaScript ${JSON.stringify(c.js)} but Lean ${JSON.stringify(c.lean)}`);
    compared += r.compared.length;
    const refused = r.refused.map((x) => `${x.fn}: ${x.reason}`);
    assert.equal(refused.length, REFUSED[name].length, `${name}: ${refused.join('; ')}`);
    for (const want of REFUSED[name]) assert.ok(refused.some((x) => x.startsWith(want)), `${name}: ${want} in ${refused.join('; ')}`);
  }
  assert.ok(compared >= 140, `${compared} examples compared`);
});

test('a number becomes the exact rational of its shortest decimal text', () => {
  assert.equal(ratText(0.1), '1/10');
  assert.equal(ratText(-2.5), '-5/2');
  assert.equal(ratText(1e-7), '1/10000000');
  assert.equal(ratText(3), '3');
});
