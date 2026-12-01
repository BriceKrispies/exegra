// Model mutation (cli/mutate.js, cli/change-commands.js, src/core/claims/mutation.js): behaviour operators, the
// scoped run with per-claim attribution, the recorded result and the weak verdict it gives.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { runCommand } from '../../cli/commands.js';
import { mutationCandidates, mergeRecord, BEHAVIOUR_OPERATORS } from '../../cli/mutate.js';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaims } from '../../src/core/claims.js';
import { semanticHash } from '../../src/core/hash.js';
import { dependencyGraph, impactedClaims, changedNode } from '../../src/core/impact.js';

// A store that applies a write only when it was based on the current version. Without the check a second write
// based on the same version overwrites the first: a lost update.
const SPEC = `{
  "exegra": "0.1",
  "system": { "id": "kv", "name": "Store" },
  "components": [ { "id": "store", "name": "Store", "category": "computational", "purpose": "Holds a value." } ],
  "events": [
    { "id": "write", "name": "Write", "payload": [ { "name": "base", "type": "number" } ] },
    { "id": "written", "name": "Written" }, { "id": "conflict", "name": "Conflict" }, { "id": "expire", "name": "Expire" }
  ],
  "behaviors": [
    { "id": "kv-store", "name": "Store", "subject": "store", "initial": "ready",
      "variables": [ { "name": "value", "type": "number", "initial": 0 }, { "name": "version", "type": "number", "initial": 0 },
        { "name": "applied", "type": "number", "initial": 0 } ],
      "states": [ { "id": "ready", "name": "Ready" } ],
      "transitions": [
        { "id": "kv-accept-unchecked", "from": "ready", "to": "ready", "on": "write", "faultOnly": true,
          "description": "Defect: applies a write whatever version it was based on.",
          "effects": [ { "set": "value", "to": "event.base + 1" }, { "set": "applied", "to": "applied + 1" }, { "set": "version", "to": "version + 1" } ] },
        { "id": "kv-corrupt", "from": "ready", "to": "ready", "on": "write", "faultOnly": true,
          "description": "Defect: the version goes negative.", "effects": [ { "set": "version", "to": "0 - 1" } ] },
        { "id": "kv-accept", "from": "ready", "to": "ready", "on": "write", "guard": "event.base == version",
          "effects": [ { "set": "value", "to": "event.base + 1" }, { "set": "applied", "to": "applied + 1" }, { "set": "version", "to": "version + 1" },
            { "emit": "written" }, { "emit": "expire", "after": 4 } ] },
        { "id": "kv-refuse", "from": "ready", "to": "ready", "on": "write", "effects": [ { "emit": "conflict" } ] }
      ] }
  ],
  "faults": [
    { "id": "f-unchecked", "name": "Unchecked write", "kind": "enable-transition", "transition": "kv-accept-unchecked" },
    { "id": "f-corrupt", "name": "Corrupt version", "kind": "enable-transition", "transition": "kv-corrupt" }
  ],
  "scenarios": [
    { "id": "two-writers", "name": "Two writers read version 0", "behaviors": ["kv-store"],
      "steps": [ { "at": 0, "event": "write", "payload": { "base": 0 } }, { "at": 1, "event": "write", "payload": { "base": 0 } } ] }
  ],
  "claims": [
    { "id": "no-lost-update", "kind": "invariant", "statement": "Every applied write is reflected in the value.",
      "evaluate": { "method": "state-invariant", "scenarios": ["two-writers"], "expr": "kv-store.value == kv-store.applied",
        "negatives": [ { "scenario": "two-writers", "faults": ["f-unchecked"] } ] } },
    { "id": "version-not-negative", "kind": "invariant", "statement": "The version is never negative.",
      "evaluate": { "method": "state-invariant", "scenarios": ["two-writers"], "expr": "kv-store.version >= 0",
        "negatives": [ { "scenario": "two-writers", "faults": ["f-corrupt"] } ] } }
  ]
}
`;

/** @param {(ctx: {specs: string, dir: string}) => Promise<void>} body */
async function withProject(body) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-mmut-'));
  try {
    const specs = path.join(dir, 'specs');
    fs.mkdirSync(path.join(specs, 'kv'), { recursive: true });
    fs.writeFileSync(path.join(specs, 'kv', 'spec.jsonc'), SPEC);
    await body({ specs, dir: path.join(specs, 'kv') });
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

const model = /** @type {any} */ (analyzeSpec(SPEC).model);

// Behaviour operators change only non-faultOnly transitions, one mutant per guard, effect, emit, timer and delay.
// @evidence mutate-behaviour-operators
test('behaviour operators mutate the real transitions and leave modelled defects alone', () => {
  const all = mutationCandidates(model);
  const ids = all.map((m) => m.id);
  assert.ok(!all.some((m) => BEHAVIOUR_OPERATORS.has(m.operator) && (m.target === 'kv-accept-unchecked' || m.target === 'kv-corrupt')), ids.join(', '));
  for (const id of ['drop-guard:kv-accept', 'negate-guard:kv-accept', 'drop-transition:kv-accept', 'drop-transition:kv-refuse',
    'drop-effect:kv-accept#0', 'drop-effect:kv-accept#2', 'drop-emit:kv-accept#3', 'drop-timer:kv-accept#4',
    'shift-delay:kv-accept#4*2', 'shift-delay:kv-accept#4/2', 'swap-emits:kv-accept#3-4', 'drop-emit:kv-refuse#0']) {
    assert.ok(ids.includes(id), `${id} in ${ids.join(', ')}`);
  }
  assert.equal(new Set(ids).size, ids.length);
  const neg = all.find((m) => m.id === 'negate-guard:kv-accept');
  assert.deepEqual(neg?.ops, [{ type: 'SetProperty', id: 'kv-accept', property: ['guard'], value: '!(event.base == version)' }]);
  assert.equal(neg?.behavior, 'kv-store');
});

// Mutating out the version check is killed by the lost-update claim; the version claim survives every mutant.
// @evidence mutate-scoped-per-claim
test('a scoped run attributes kills per claim and keeps validation refusals apart', () =>
  withProject(async ({ specs }) => {
    const r = await runCommand('mutate', ['--project', 'kv', '--scope', 'kv-store', '--count', '0'], { specs });
    assert.equal(r.ok, true, JSON.stringify(r.error));
    const res = r.result;
    assert.deepEqual(res.scope, ['kv-store']);
    assert.equal(res.candidates, res.mutants);
    assert.ok(res.survivors.every((/** @type {any} */ s) => s.claims !== undefined));
    const lost = res.perClaim['no-lost-update'];
    assert.ok(lost.kills['drop-guard:kv-accept'], JSON.stringify(lost));
    assert.equal(lost.killed, Object.keys(lost.kills).length);
    assert.equal(lost.mutants, lost.killed + lost.survivors.length);
    const version = res.perClaim['version-not-negative'];
    assert.ok(version.mutants > 0);
    assert.equal(version.killed, 0, JSON.stringify(version.kills));
    assert.equal(res.killedByClaim + res.refused + res.survivors.length - res.unreached >= 0, true);
    assert.equal(typeof res.wallMs, 'number');
    // Scope by claim names the behaviours of its scenarios; an unknown id is refused.
    const byClaim = await runCommand('mutate', ['--project', 'kv', '--scope', 'no-lost-update', '--count', '0'], { specs });
    assert.equal(byClaim.result.mutants, res.mutants);
    const bad = await runCommand('mutate', ['--project', 'kv', '--scope', 'nope'], { specs });
    assert.equal(bad.ok, false);
  }));

// The record names the current semantic hash; a claim whose recorded mutants all survived reads weak, a claim with
// a kill keeps its status, and a record of another model is ignored with a diagnostic.
// @evidence mutation-weak-claim-reads-weak
test('a recorded result makes an all-surviving claim weak and a stale one is ignored', () =>
  withProject(async ({ specs, dir }) => {
    const before = await runCommand('claims', ['--project', 'kv'], { specs });
    const status = (/** @type {any} */ r, /** @type {string} */ id) => (Array.isArray(r.result) ? r.result : r.result.claims).find((/** @type {any} */ c) => c.claimId === id);
    assert.equal(status(before, 'no-lost-update').status, 'verified', status(before, 'no-lost-update').explanation);
    assert.equal(status(before, 'version-not-negative').status, 'verified');
    const r = await runCommand('mutate', ['--project', 'kv', '--scope', 'kv-store', '--count', '0', '--record'], { specs });
    assert.equal(r.ok, true, JSON.stringify(r.error));
    const file = path.join(dir, 'mutation', 'results.json');
    const rec = JSON.parse(fs.readFileSync(file, 'utf8'));
    assert.equal(rec.version, 1);
    assert.equal(rec.semanticHash, semanticHash(model));
    assert.deepEqual(rec.scope, ['kv-store']);
    const after = await runCommand('claims', ['--project', 'kv'], { specs });
    assert.equal(status(after, 'no-lost-update').status, 'verified');
    assert.equal(status(after, 'no-lost-update').mutation.reason, 'killed');
    const weak = status(after, 'version-not-negative');
    assert.equal(weak.status, 'weak');
    assert.match(weak.explanation, /Weak: all \d+ model mutants/);
    assert.ok(weak.diagnostics.some((/** @type {any} */ d) => d.code === 'claim.mutants-survived'));
    // A record of another model is ignored and says so.
    fs.writeFileSync(file, JSON.stringify({ ...rec, semanticHash: 'other' }));
    const stale = await runCommand('claims', ['--project', 'kv'], { specs });
    assert.equal(status(stale, 'version-not-negative').status, 'verified');
    assert.ok(status(stale, 'version-not-negative').diagnostics.some((/** @type {any} */ d) => d.code === 'claim.stale-mutation'));
    // In-process evaluation reads the same record.
    const direct = evaluateClaims(model, { recorded: { mutation: rec } }).find((c) => c.claimId === 'version-not-negative');
    assert.equal(direct?.status, 'weak');
  }));

// A scenario depends on the behaviours it runs, so a change to one of their transitions re-marks the claims over it.
// @evidence impact-scenario-runs-behaviours
test('a changed transition re-marks the trace claims over a scenario that runs its behaviour', () => {
  const g = dependencyGraph(model);
  assert.ok(g.edges.some(([a, b]) => a.id === 'two-writers' && b.id === 'kv-store'));
  const remarked = impactedClaims(g, [changedNode(model, 'kv-accept'), changedNode(model, 'kv-store')]);
  assert.deepEqual(remarked, ['no-lost-update', 'version-not-negative']);
});

// Records of one model merge mutant by mutant; a record of another model is replaced.
// @evidence mutate-scoped-per-claim
test('records of the same model merge and those of another model are replaced', () => {
  const run = (/** @type {string} */ h, /** @type {any} */ perClaim) => ({ semanticHash: h, operators: ['drop-guard'], scope: ['a'], perClaim });
  const a = mergeRecord(null, run('h', { c: { mutants: 1, killed: 0, refused: 0, kills: {}, survivors: ['m1'] } }));
  const b = mergeRecord(a, run('h', { c: { mutants: 1, killed: 1, refused: 0, kills: { m2: 'violated' }, survivors: [] } }));
  assert.deepEqual(b.perClaim.c, { mutants: 2, killed: 1, refused: 0, kills: { m2: 'violated' }, survivors: ['m1'] });
  const c = mergeRecord(b, run('h2', { d: { mutants: 1, killed: 0, refused: 0, kills: {}, survivors: ['m3'] } }));
  assert.deepEqual(Object.keys(c.perClaim), ['d']);
});
