// `exegra mutate` (cli/mutate.js, cli/change-commands.js): a seeded sample of generic breakages, applied one at a time
// through the transaction pipeline, scored by the fraction the checks refuse.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { runCommand, exitCodeOf } from '../../cli/commands.js';
import { mutationCandidates, sampleMutants, MUTATION_OPERATORS } from '../../cli/mutate.js';
import { analyzeSpec } from '../../src/core/analyze.js';

const SPEC = `{
  "exegra": "0.1",
  "system": { "id": "shop", "name": "Shop" },
  "components": [
    { "id": "web", "name": "Web", "category": "client", "purpose": "Front end." },
    { "id": "api", "name": "API", "category": "computational", "purpose": "Serves requests." }
  ],
  "relationships": [{ "id": "r-web-api", "kind": "invokes", "from": "web", "to": "api" }],
  "contracts": [
    { "id": "place", "name": "Place an order", "implementedBy": "api", "exposure": "local",
      "auth": { "scheme": "in-process", "roles": ["buyer"] },
      "preconditions": ["The basket is not empty."],
      "errors": [{ "name": "empty", "condition": "The basket is empty." }, { "name": "closed", "condition": "The shop is closed." }] }
  ],
  "events": [{ "id": "go", "name": "Go" }],
  "behaviors": [
    { "id": "flow", "name": "Flow", "subject": "api", "initial": "idle",
      "states": [{ "id": "idle", "name": "Idle" }, { "id": "busy", "name": "Busy" }],
      "transitions": [{ "id": "t-go", "from": "idle", "to": "busy", "on": "go", "guard": "true" }] }
  ]
}
`;

/** @param {(ctx: {specs: string, file: string}) => Promise<void>} body */
async function withProject(body) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-mutate-'));
  try {
    const specs = path.join(dir, 'specs');
    fs.mkdirSync(path.join(specs, 'shop'), { recursive: true });
    const file = path.join(specs, 'shop', 'spec.jsonc');
    fs.writeFileSync(file, SPEC);
    await body({ specs, file });
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

const model = /** @type {any} */ (analyzeSpec(SPEC).model);

// Every operator finds its candidates, and a seed gives the same sample each time, taken in turn from every operator.
// @evidence mutate-reports-score-and-survivors
test('the operators find their candidates and a seeded sample covers every operator', () => {
  const all = mutationCandidates(model);
  const by = (/** @type {string} */ op) => all.filter((m) => m.operator === op).map((m) => m.description);
  assert.deepEqual(by('drop-guard'), ['transition "t-go" loses its guard']);
  assert.deepEqual(by('negate-guard'), ['transition "t-go" has its guard negated to !(true)']);
  assert.deepEqual(by('widen-auth'), ['contract "place" loses auth.roles', 'contract "place" becomes anonymous']);
  assert.deepEqual(by('widen-exposure'), ['contract "place" becomes public']);
  assert.equal(by('drop-error').length, 2);
  assert.equal(by('drop-precondition').length, 1);
  assert.ok(by('drop-ref').some((d) => d.includes('"r-web-api" to')));
  const withCandidates = Object.keys(MUTATION_OPERATORS).filter((op) => all.some((m) => m.operator === op));
  const a = sampleMutants(all, 3, withCandidates.length), b = sampleMutants(all, 3, withCandidates.length);
  assert.deepEqual(a, b);
  assert.deepEqual(new Set(a.map((m) => m.operator)), new Set(withCandidates));
  assert.equal(sampleMutants(all, 3, 0).length, all.length);
});

// The score is the refused fraction; survivors are listed with their operations; the specification is unchanged.
// @evidence mutate-reports-score-and-survivors
test('mutate scores the refused fraction and lists the survivors and changes nothing', () =>
  withProject(async ({ specs, file }) => {
    const r = await runCommand('mutate', ['--project', 'shop', '--count', '0'], { specs });
    assert.equal(r.ok, true, JSON.stringify(r.error));
    assert.equal(exitCodeOf(r), 0);
    const res = r.result;
    assert.equal(res.mutants, res.candidates);
    assert.equal(res.killed + res.survivors.length, res.mutants);
    assert.equal(res.score, res.killed / res.mutants);
    // Removing a relationship's required endpoint is refused; dropping the guard "true" changes nothing the checks see.
    assert.ok(res.killedBy['property.required'] >= 1, JSON.stringify(res.killedBy));
    assert.ok(res.survivors.some((/** @type {any} */ s) => s.operator === 'drop-guard' && s.ops[0].id === 't-go'));
    assert.equal(fs.readFileSync(file, 'utf8'), SPEC);
    const sum = Object.values(res.operators).reduce((/** @type {number} */ n, /** @type {any} */ o) => n + o.killed, 0);
    assert.equal(sum, res.killed);
  }));

// An operator filter keeps only its mutants, and an unknown operator is a usage error.
// @evidence mutate-reports-score-and-survivors
test('mutate filters by operator and refuses an unknown one', () =>
  withProject(async ({ specs }) => {
    const r = await runCommand('mutate', ['--project', 'shop', '--operator', 'widen-auth', '--count', '0'], { specs });
    assert.deepEqual(Object.keys(r.result.operators), ['widen-auth']);
    const bad = await runCommand('mutate', ['--project', 'shop', '--operator', 'nope'], { specs });
    assert.equal(exitCodeOf(bad), 2);
  }));
