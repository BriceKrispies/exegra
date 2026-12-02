#!/usr/bin/env node
// Fill the expected outcomes of the business-language case table (tests/fixtures/fn-cases.json) from the Lean core,
// and list the cases where the JavaScript evaluator gives something else. Without --write it only reports.
// Needs the WASM build of the Lean core (npm run build:formal-wasm).

import { readFileSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { analyzeSpec } from '../src/core/analyze.js';
import { caseTableSpec, elaborateProgram, runSurfaceCase, runCoreCase, agree } from '../src/core/function-core.js';

const file = fileURLToPath(new URL('../tests/fixtures/fn-cases.json', import.meta.url));
const table = JSON.parse(readFileSync(file, 'utf8'));
const model = /** @type {import('../src/core/types.js').Model} */ (analyzeSpec(caseTableSpec(table)).model);
const p = elaborateProgram(model);
let differs = 0;
table.cases.forEach((/** @type {any} */ c, /** @type {number} */ i) => {
  const { js, lean } = runSurfaceCase(p, model, c, i);
  c.expect = lean;
  if (!agree(js, lean)) {
    differs++;
    console.log(`differs: ${c.name}: JavaScript ${JSON.stringify(js)}, Lean ${JSON.stringify(lean)}${c.jsDiffers ? ` (recorded: ${c.jsDiffers.task})` : ' (NOT RECORDED)'}`);
  }
});
for (const c of table.core) c.expect = runCoreCase(c);
console.log(`${table.cases.length} surface cases, ${differs} where JavaScript differs; ${table.core.length} core cases`);
if (process.argv.includes('--write')) writeFileSync(file, `${JSON.stringify(table, null, 2)}\n`);
