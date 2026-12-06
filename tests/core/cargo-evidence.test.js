// Cargo test evidence (tools/cargo-outcomes.js): Rust test markers, nextest JUnit keyed by file, the stamped
// record and verify reading it. The fixture tests/fixtures/cargo-workspace holds a generic crate and a recorded
// nextest report; cargo itself never runs here (the recorded "command" copies the report).

import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runCommand } from '../../cli/commands.js';
import { parseJUnit } from '../../tools/junit.js';
import { markersOf } from '../../tools/extract.js';
import { cargoCrates, keyCargoCases, recordCargoRun, cargoOutcome, collectCargoResults, isCargoRef } from '../../tools/cargo-outcomes.js';
import { Project } from '../../src/core/project.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const FIXTURE = path.resolve(HERE, '..', 'fixtures', 'cargo-workspace');
const BALANCE = 'crates/ledger/tests/balance.rs';
const REPORT = '.report/junit.xml';

/** A copy of the fixture workspace in a temporary directory (no git: its stamp is a walk of the files). */
function workspaceCopy() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-cargo-'));
  const root = path.join(tmp, 'ws');
  fs.cpSync(FIXTURE, root, { recursive: true });
  return { tmp, root };
}

/** The "test command" of a recorded run: copies the fixture's nextest report to where the run reads it. @param {string} root */
const copyReport = (root) => [process.execPath, '-e', `const fs=require('fs');fs.mkdirSync('.report',{recursive:true});fs.copyFileSync(${JSON.stringify(path.join(root, 'reports', 'nextest-junit.xml'))}, ${JSON.stringify(REPORT)})`];

// @evidence cargo-test-evidence-from-recorded-run
test('cargo markers: a marker above a Rust test fn gives file.rs::name and a marker above anything else is a problem', () => {
  const r = markersOf(BALANCE, fs.readFileSync(path.join(FIXTURE, BALANCE), 'utf8'));
  assert.deepEqual(r.evidence.map((e) => [e.claim, e.ref]), [
    ['ledger-total-kept', `${BALANCE}::a_transfer_keeps_the_total`],
    ['ledger-overdraft-refused', `${BALANCE}::an_overdraft_is_refused`],
  ]);
  assert.equal(r.problems.length, 1);
  assert.match(r.problems[0].message, /#\[test\] fn/);
  assert.deepEqual(markersOf('x/tests/a.rs', '// @evidence c-1 # some_test\n').evidence.map((e) => e.ref), ['x/tests/a.rs::some_test']);
  assert.ok(isCargoRef(`${BALANCE}::a_transfer_keeps_the_total`) && isCargoRef(BALANCE));
  assert.ok(!isCargoRef('tests/core/a.test.js#x') && !isCargoRef('platform:crates/a/tests/b.rs::t'));
});

// @evidence cargo-test-evidence-from-recorded-run
test('cargo keys: nextest cases are keyed by crate dir and tests file and test name for declared and flat and main.rs and gathering binaries and for library unit tests', () => {
  const crates = cargoCrates(FIXTURE);
  assert.deepEqual([...crates.keys()], ['ledger-core']);
  assert.equal(crates.get('ledger-core')?.dir, 'crates/ledger');
  assert.equal(crates.get('ledger-core')?.tests.suite, 'tests/suite.rs');
  const read = (/** @type {string} */ rel) => { try { return fs.readFileSync(path.join(FIXTURE, rel), 'utf8'); } catch { return null; } };
  const cases = parseJUnit(fs.readFileSync(path.join(FIXTURE, 'reports', 'nextest-junit.xml'), 'utf8'));
  const expected = [
    [`${BALANCE}::a_transfer_keeps_the_total`, 'pass'],
    [`${BALANCE}::an_overdraft_is_refused`, 'fail'],
    [`${BALANCE}::later`, 'skipped'],
    ['crates/ledger/tests/replay/main.rs::replay::is_deterministic', 'pass'],
    ['crates/ledger/tests/limits.rs::a_transfer_above_the_balance_is_refused', 'pass'],
    ['crates/ledger/src/lib.rs::tests::parses', 'pass'],
  ];
  assert.deepEqual(keyCargoCases(cases, crates, read).map((c) => [c.key, c.outcome]), expected);
  // Without [[test]] targets the binary is tests/<binary>.rs, or tests/<binary>/main.rs when only that exists.
  const undeclared = new Map([['ledger-core', { dir: 'crates/ledger', tests: {} }]]);
  assert.deepEqual(keyCargoCases(cases, undeclared, read).map((c) => c.key), expected.map(([k]) => k));
});

// @evidence cargo-test-evidence-from-recorded-run
test('cargo record: read only while fresh and complete - giving pass or fail or a failure for no match in a covered file or not run for skipped or uncovered', () => {
  const { tmp, root } = workspaceCopy();
  try {
    const out = path.join(tmp, 'outcomes', 'cargo.json');
    const run = recordCargoRun({ root, junit: REPORT, out, command: copyReport(root) });
    assert.equal(run.doc.complete, true);
    assert.equal(run.doc.treeBefore, run.doc.treeAfter);
    assert.equal(cargoOutcome(run.doc, BALANCE).outcome, 'fail');
    assert.equal(cargoOutcome(run.doc, 'crates/ledger/tests/replay/main.rs::is_deterministic').outcome, 'pass');
    const ev = [
      { id: 'pass', ref: `${BALANCE}::a_transfer_keeps_the_total` },
      { id: 'fail', ref: `${BALANCE}::an_overdraft_is_refused` },
      { id: 'skip', ref: `${BALANCE}::later` },
      { id: 'none', ref: `${BALANCE}::gone` },
      { id: 'uncovered', ref: 'crates/other/tests/x.rs::t' },
    ];
    const fresh = collectCargoResults(ev, { root, outcomes: out });
    assert.equal(fresh.note, null);
    assert.deepEqual(Object.fromEntries([...fresh.results].map(([id, r]) => [id, r.outcome])), { pass: 'pass', fail: 'fail', skip: 'not-run', none: 'fail', uncovered: 'not-run' });
    assert.match(String(fresh.results.get('fail')?.detail), /did not panic as expected/);
    // An edit after the run: the stamp differs and nothing is read.
    fs.appendFileSync(path.join(root, 'crates/ledger/src/lib.rs'), '\n// edited\n');
    const stale = collectCargoResults(ev, { root, outcomes: out });
    assert.match(String(stale.note), /tree changed after the recorded run/);
    assert.ok([...stale.results.values()].every((r) => r.outcome === 'not-run'));
    // A partial run, and a command that writes no report, are never read.
    const partial = recordCargoRun({ root, junit: REPORT, out, command: copyReport(root), partial: true });
    assert.equal(partial.doc.complete, false);
    assert.match(String(collectCargoResults(ev, { root, outcomes: out }).note), /partial/);
    const silent = recordCargoRun({ root, junit: REPORT, out, command: [process.execPath, '-e', ''] });
    assert.equal(silent.doc.complete, false);
    assert.match(String(collectCargoResults(ev, { root, outcomes: path.join(tmp, 'missing.json') }).note), /no recorded outcomes/);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

/** A specification whose claims are checked by Rust tests: through checkedBy and through a declared reference. */
const SPEC = {
  exegra: '0.1',
  system: { id: 'ledger-like', name: 'A ledger realised in Rust' },
  components: [{ id: 'ledger', name: 'Ledger', category: 'logical' }],
  claims: [
    { id: 'total-kept', kind: 'invariant', statement: 'A transfer keeps the total.', subjects: ['ledger'], evaluate: { method: 'external-evidence' },
      checkedBy: [`${BALANCE}::a_transfer_keeps_the_total`, 'lean/Ledger.lean::total_kept'] },
    { id: 'overdraft-refused', kind: 'invariant', statement: 'An overdraft is refused.', subjects: ['ledger'], evaluate: { method: 'external-evidence' } },
  ],
  evidence: [{ id: 'ev-overdraft', claim: 'overdraft-refused', kind: 'test', ref: `${BALANCE}::an_overdraft_is_refused` }],
};

// @evidence cargo-test-evidence-from-recorded-run
test('cargo verify: checkedBy derives test evidence and verify records the fresh run while a stale run leaves the claim without a result', async () => {
  const model = /** @type {any} */ (new Project({ name: 'rs', specText: JSON.stringify(SPEC) }).model);
  const derived = model.byKind.evidence.filter((/** @type {any} */ e) => e.data.claim === 'total-kept');
  assert.deepEqual(derived.map((/** @type {any} */ e) => e.data.ref), [`${BALANCE}::a_transfer_keeps_the_total`]);
  const { tmp, root } = workspaceCopy();
  try {
    const specs = path.join(tmp, 'specs');
    fs.mkdirSync(path.join(specs, 'rs'), { recursive: true });
    fs.writeFileSync(path.join(specs, 'rs', 'spec.jsonc'), JSON.stringify(SPEC, null, 2));
    const outcomes = path.join(tmp, 'outcomes', 'cargo.json');
    fs.writeFileSync(path.join(specs, 'rs', 'project.jsonc'), JSON.stringify({ cargo: { root: path.relative(path.join(specs, 'rs'), root), outcomes: path.relative(path.join(specs, 'rs'), outcomes) } }));
    recordCargoRun({ root, junit: REPORT, out: outcomes, command: copyReport(root) });
    const out = await runCommand('verify', [], { specs, project: 'rs' });
    assert.equal(out.error?.code, 'verify.failed');
    assert.match(String(out.error?.message), /1 evidence item\(s\) failed/);
    const byClaim = Object.fromEntries(out.result.evidence.map((/** @type {any} */ e) => [e.claim, e.outcome]));
    assert.deepEqual(byClaim, { 'total-kept': 'pass', 'overdraft-refused': 'fail' });
    const claims = await runCommand('claims', [], { specs, project: 'rs' });
    const status = Object.fromEntries(claims.result.map((/** @type {any} */ c) => [c.claimId, c.status]));
    assert.deepEqual(status, { 'total-kept': 'supported', 'overdraft-refused': 'violated' });
    // The crate changes after the run: verify reads nothing, and the claim it supported has no result.
    fs.appendFileSync(path.join(root, BALANCE), '\n// edited\n');
    const again = await runCommand('verify', [], { specs, project: 'rs' });
    assert.equal(again.result.evidence.find((/** @type {any} */ e) => e.claim === 'total-kept').outcome, 'not-run');
    assert.match(String(again.result.cargo.notRead), /tree changed after the recorded run/);
    const after = await runCommand('claims', [], { specs, project: 'rs' });
    assert.equal(after.result.find((/** @type {any} */ c) => c.claimId === 'total-kept').status, 'inconclusive');
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});
