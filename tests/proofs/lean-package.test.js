// lean-theorem claims that name a Lean package of the project (project.jsonc leanPackages): the theorem is
// checked in that package with its own toolchain, recorded under "<package>:<theorem>", and fresh only while
// that package's sources are unchanged. The fixture package is tests/fixtures/lean-package. The checks that need
// Lean skip when `lake` is not on the PATH; the rule is also tested on recorded facts without Lean.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaims, theoremRequests } from '../../src/core/claims.js';
import { theoremKey } from '../../src/core/facts.js';
import { checkTheorems, resolveLeanPackages, LeanPackagesError } from '../../tools/lean-theorems.js';
import { leanPackageHash, currentStamps } from '../../tools/tree-stamp.js';
import { REPO_ROOT } from '../../tools/conformance.js';

const FIXTURES = path.join(REPO_ROOT, 'tests', 'fixtures');
const PKG_DIR = path.join(FIXTURES, 'lean-package');

/** @param {string} id @param {string} theorem @param {string[]} about @param {string} [pkg] */
const claim = (id, theorem, about, pkg) => ({
  id, kind: 'invariant', statement: `${id}.`, subjects: ['core'],
  evaluate: { method: 'lean-theorem', theorem, about, ...(pkg ? { package: pkg } : {}) },
});

const SPEC = JSON.stringify({
  exegra: '0.1',
  system: { id: 'lean-package-fixture', name: 'Lean package fixture' },
  components: [{ id: 'core', name: 'Core', category: 'logical', implementation: { status: 'manual', language: 'lean' } }],
  claims: [
    claim('even', 'LeanPkgFixture.double_even', ['LeanPkgFixture.double'], 'fixture'),
    claim('off-topic', 'LeanPkgFixture.off_topic', ['LeanPkgFixture.double'], 'fixture'),
    claim('undeclared', 'LeanPkgFixture.double_even', ['LeanPkgFixture.double'], 'nowhere'),
    claim('core-theorem', 'Exegra.V2.runB_terminates', ['Exegra.V2.runInput']),
  ],
});

function model() {
  const { model: m, errorCount, diagnostics } = analyzeSpec(SPEC);
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((d) => d.severity === 'error')));
  return /** @type {NonNullable<typeof m>} */ (m);
}

/** @param {any} recorded @param {any} stamps */
const statuses = (recorded, stamps) => Object.fromEntries(evaluateClaims(model(), { recorded, stamps }).map((r) => [r.claimId, r]));

const OK = { found: true, kind: 'theorem', kernel: 'ok', axioms: ['propext'], about: { 'LeanPkgFixture.double': { kind: 'definition', inStatement: true } }, lean: '4.35.0', checkedAt: 'T', package: 'fixture' };

const lake = spawnSync('lake', ['--version'], { cwd: PKG_DIR, encoding: 'utf8', windowsHide: true });
const noLean = lake.error || lake.status !== 0 ? 'lake is not on the PATH (install elan with the toolchain of the fixture package)' : false;

// A theorem of a declared Lean package is checked there and proved; its record is keyed by package, fresh only on that package's sources; an undeclared package is not checked.
// @evidence lean-theorem-checks-project-packages #
test('project.jsonc leanPackages resolve against the project directory and malformed ones are refused', () => {
  const dir = path.join(FIXTURES, 'some-project');
  const pk = resolveLeanPackages({ dir, value: { leanPackages: { fixture: { root: '../lean-package', module: 'LeanPkgFixture' } } } });
  assert.deepEqual(pk, { fixture: { name: 'fixture', root: PKG_DIR, module: 'LeanPkgFixture', modules: ['LeanPkgFixture'] } });
  assert.deepEqual(resolveLeanPackages({ dir, value: {} }), {});
  assert.deepEqual(resolveLeanPackages(null), {});
  for (const bad of [
    { leanPackages: [] },
    { leanPackages: { Fixture: { root: 'x', module: 'M' } } },
    { leanPackages: { fixture: { root: '/abs', module: 'M' } } },
    { leanPackages: { fixture: { root: 'C:\\abs', module: 'M' } } },
    { leanPackages: { fixture: { root: 'x', module: 'A.B' } } },
    { leanPackages: { fixture: { root: 'x' } } },
    { leanPackages: { fixture: { root: 'x', modules: [] } } },
    { leanPackages: { fixture: { root: 'x', modules: 'A' } } },
    { leanPackages: { fixture: { root: 'x', modules: ['A..B'] } } },
  ]) assert.throws(() => resolveLeanPackages({ dir, value: bad }), LeanPackagesError, JSON.stringify(bad));
});

test('a package claim asks for its theorem in its package and reads only the record under "<package>:<theorem>"', () => {
  assert.equal(theoremKey({ theorem: 'A.b', package: 'p' }), 'p:A.b');
  assert.equal(theoremKey({ theorem: 'A.b' }), 'A.b');
  const reqs = theoremRequests(model());
  assert.deepEqual(reqs.find((q) => q.package === 'fixture' && q.theorem === 'LeanPkgFixture.double_even'), { theorem: 'LeanPkgFixture.double_even', about: ['LeanPkgFixture.double'], package: 'fixture' });
  // The same theorem name under two packages is two requests.
  assert.equal(reqs.filter((q) => q.theorem === 'LeanPkgFixture.double_even').length, 2);
  assert.ok(reqs.some((q) => q.theorem === 'Exegra.V2.runB_terminates' && q.package === undefined));

  const stamps = { tree: 'T', formal: 'F', lean: { fixture: 'P' } };
  let r = statuses({ theorems: { 'fixture:LeanPkgFixture.double_even': { ...OK, formalHash: 'P' } } }, stamps);
  assert.equal(r.even.status, 'proved', r.even.explanation);
  assert.equal(r.undeclared.status, 'not-evaluated', 'a record of another package proves nothing');
  // A record under the bare theorem name is a formal/ check, not this package's.
  r = statuses({ theorems: { 'LeanPkgFixture.double_even': { ...OK, formalHash: 'F' } } }, stamps);
  assert.equal(r.even.status, 'not-evaluated');
  // Freshness compares with the package's own hash, not formal/'s.
  r = statuses({ theorems: { 'fixture:LeanPkgFixture.double_even': { ...OK, formalHash: 'F' } } }, stamps);
  assert.notEqual(r.even.status, 'proved');
  assert.match(r.even.explanation, /sources of Lean package "fixture"/);
  r = statuses({ theorems: { 'fixture:LeanPkgFixture.double_even': { ...OK, formalHash: 'P' } } }, { tree: 'T', formal: 'F' });
  assert.notEqual(r.even.status, 'proved', 'without a current package stamp the check is not trusted');
});

test('the package stamp is a hash of the package sources and changes with them', () => {
  const h = leanPackageHash(PKG_DIR);
  assert.match(h, /^[0-9a-f]{64}$/);
  assert.equal(leanPackageHash(PKG_DIR), h);
  const s = currentStamps(REPO_ROOT, { fixture: { root: PKG_DIR }, gone: { root: path.join(FIXTURES, 'no-such-package') } });
  assert.equal(s.lean?.fixture, h);
  assert.equal(s.lean?.gone, null);
  assert.equal(currentStamps(REPO_ROOT).lean, undefined);
});

test('Lean checks a theorem of the fixture package in that package and refuses an off-topic one', { skip: noLean }, () => {
  const pkg = { name: 'fixture', root: PKG_DIR, module: 'LeanPkgFixture' };
  const reqs = theoremRequests(model()).filter((q) => q.package === 'fixture').map(({ package: _p, ...q }) => q);
  const check = checkTheorems(reqs, { package: pkg });
  assert.ok(check.available, check.available ? '' : check.reason);
  const rec = /** @type {any} */ (check).results;
  const even = rec['LeanPkgFixture.double_even'];
  assert.equal(even.kernel, 'ok');
  assert.equal(even.package, 'fixture');
  assert.equal(even.formalHash, leanPackageHash(PKG_DIR));
  assert.equal(even.file, 'fixture:LeanPkgFixture/Basic.lean');
  assert.ok(even.declarations.some((/** @type {any} */ d) => d.name === 'LeanPkgFixture.double' && d.file === 'fixture:LeanPkgFixture/Basic.lean'));

  const theorems = Object.fromEntries(Object.entries(rec).map(([k, v]) => [`fixture:${k}`, v]));
  const r = statuses({ theorems }, currentStamps(REPO_ROOT, { fixture: { root: PKG_DIR } }));
  assert.equal(r.even.status, 'proved', r.even.explanation);
  assert.equal(r['off-topic'].status, 'violated');
  assert.match(r['off-topic'].explanation, /does not mention the implementation constant "LeanPkgFixture\.double"/);
});

test('a package that does not exist is reported unavailable, not as a refusal', () => {
  const check = checkTheorems([{ theorem: 'X.y', about: [] }], { package: { name: 'gone', root: path.join(FIXTURES, 'no-such-package'), module: 'X' } });
  assert.equal(check.available, false);
});

// A package may list several modules: each is built and imported, so a theorem in a module the root module does not
// import is reachable, and the record still names the package and hashes all of its sources.
// @evidence lean-packages-several-modules
test('leanPackages modules: every listed module is built and imported, alongside module', { skip: noLean }, () => {
  const dir = path.join(FIXTURES, 'some-project');
  const pk = resolveLeanPackages({ dir, value: { leanPackages: { fixture: { root: '../lean-package', module: 'LeanPkgFixture', modules: ['LeanPkgFixture.Extra'] } } } });
  assert.deepEqual(pk.fixture.modules, ['LeanPkgFixture', 'LeanPkgFixture.Extra']);
  assert.equal(pk.fixture.module, 'LeanPkgFixture');
  assert.deepEqual(resolveLeanPackages({ dir, value: { leanPackages: { fixture: { root: '../lean-package', modules: ['LeanPkgFixture.Extra'] } } } }).fixture.modules, ['LeanPkgFixture.Extra']);

  const reqs = [{ theorem: 'LeanPkgFixture.double_add', about: ['LeanPkgFixture.double'] }, { theorem: 'LeanPkgFixture.double_even', about: ['LeanPkgFixture.double'] }];
  const only = checkTheorems(reqs, { package: { name: 'fixture', root: PKG_DIR, module: 'LeanPkgFixture' } });
  assert.equal(only.available, true);
  assert.equal(/** @type {any} */ (only).results['LeanPkgFixture.double_add'].found, false, 'the root module alone does not reach Extra');

  const check = checkTheorems(reqs, { package: pk.fixture });
  assert.ok(check.available, check.available ? '' : check.reason);
  const add = /** @type {any} */ (check).results['LeanPkgFixture.double_add'];
  assert.equal(add.kernel, 'ok');
  assert.equal(add.package, 'fixture');
  assert.equal(add.file, 'fixture:LeanPkgFixture/Extra.lean');
  assert.equal(add.formalHash, leanPackageHash(PKG_DIR));
  assert.equal(/** @type {any} */ (check).results['LeanPkgFixture.double_even'].file, 'fixture:LeanPkgFixture/Basic.lean');
  assert.ok(add.declarations.some((/** @type {any} */ d) => d.name === 'LeanPkgFixture.double' && d.file === 'fixture:LeanPkgFixture/Basic.lean'));
});
