import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { Project } from '../../src/core/project.js';
import { analyzeSpec } from '../../src/core/analyze.js';
import { identityTable, entityUid } from '../../src/core/identity.js';
import { mayReach, owningComponent } from '../../src/core/hand-code.js';
import { checkLedger, driftOf, contentHash } from '../../src/core/ledger.js';
import { unliftedBacklog } from '../../src/core/unlifted.js';
import { runCommand } from '../../cli/commands.js';

// Generation-gap realisation (docs/model-and-format.md): hand files, the ledger and unlifted markers, on the
// lending library fixture.

const SPEC = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', 'fixtures', 'identity', 'spec.jsonc');
const TEXT = fs.readFileSync(SPEC, 'utf8');
const sha = (/** @type {string} */ t) => crypto.createHash('sha256').update(t).digest('hex');
const H = (/** @type {string} */ t) => contentHash(t, sha);
const codes = (/** @type {any[]} */ d, /** @type {string} */ sev = 'error') => d.filter((x) => x.severity === sev).map((x) => x.code);
const uidOf = (/** @type {string} */ site) => /** @type {string} */ (identityTable(/** @type {any} */ (new Project({ specText: TEXT }).model)).bySite.get(site)?.uid);

const DUE = uidOf('loan/fields/due-at');
const STATUS = entityUid('loan-status');
const FEE_CODE = 'export function lateFee(dueAt: Date) { return 0; }\n';

/** The fixture with extra top-level sections. @param {Record<string, any>} extra */
const withSections = (extra) => {
  const body = Object.entries(extra).map(([k, v]) => `,\n  ${JSON.stringify(k)}: ${JSON.stringify(v)}`).join('');
  const end = TEXT.lastIndexOf('}');
  return TEXT.slice(0, end).trimEnd() + body + '\n}\n';
};
/** @param {any} [over] */
const handFile = (over = {}) => ({
  id: 'open-loan-handler', path: 'src/lending/open-loan.ts', hash: H(FEE_CODE),
  implements: [entityUid('open-loan')],
  references: [{ element: DUE, as: 'dueAt' }, { element: STATUS, as: 'LoanStatus' }],
  ...over,
});
/** @param {any} [over] */
const marker = (over = {}) => ({
  unlifted: 'loan-due-check', kind: 'condition', reason: 'uses a store-specific function',
  anchor: { path: 'db/schema.sql', locator: 'loan_due_check', hash: H('check (due_at > now())') },
  ...over,
});
/** A record field of the fixture with a storage block added. @param {any} storage */
const withLoanStorage = (storage) => {
  const a = '"indexes": [ { "fields": ["status", { "field": "due-at", "order": "desc" }] } ]';
  assert.equal(TEXT.split(a).length, 2);
  return (/** @type {string} */ text) => text.replace(a, `${a},\n      "storage": ${JSON.stringify(storage)}`);
};

// @evidence hand-references-checked
test('a hand file whose references resolve by uid and stay within reach validates clean', () => {
  const r = analyzeSpec(withSections({ handFiles: [handFile()] }));
  assert.deepEqual(codes(r.diagnostics), []);
  assert.deepEqual(codes(r.diagnostics, 'warning'), []);
  const model = /** @type {any} */ (new Project({ specText: withSections({ handFiles: [handFile()] }) }).model);
  assert.equal(owningComponent(model, 'open-loan'), 'lending');
  assert.equal(owningComponent(model, 'loan'), 'library-db');
  assert.equal(mayReach(model, 'lending', 'library-db'), true);
  assert.equal(mayReach(model, 'billing', 'library-db'), false);
  assert.equal(mayReach(model, 'catalog', 'lending'), false);
});

// @evidence hand-references-checked
test('unresolved sites and malformed hand files are refused with the uid to use', () => {
  const r = analyzeSpec(withSections({ handFiles: [
    handFile({ references: [{ element: 'loan/fields/due-at' }, { element: 'u-000000000000' }] }),
    handFile({ id: 'second', path: '../outside.ts', hash: 'md5:abc', implements: ['module:src/nowhere.ts'], references: [] }),
  ] }));
  const errs = r.diagnostics.filter((d) => d.severity === 'error');
  assert.deepEqual(errs.map((d) => d.code).sort(), ['hand.hash', 'hand.implements', 'hand.path', 'hand.reference', 'hand.reference']);
  assert.match(errs.find((d) => d.code === 'hand.reference')?.message ?? '', new RegExp(`it is a site: refer to ${DUE}`));
});

// @evidence hand-references-checked
test('a reference to an element owned by a component the file may not reach is forbidden', () => {
  const r = analyzeSpec(withSections({ handFiles: [handFile({ id: 'fees', path: 'src/billing/fees.ts', implements: [entityUid('billing')] })] }));
  const hits = r.diagnostics.filter((d) => d.code === 'hand.reference-forbidden');
  assert.equal(hits.length, 1, 'the loan field is out of reach; the shared enum type is not');
  assert.match(hits[0].message, /"loan\/fields\/due-at" of library-db, which it may reach: declare a relationship to library-db/);
});

// @evidence rename-reports-hand-references
test('a rename lists the hand references to update and a stale spelling stays a warning until reimported', () => {
  const p = new Project({ specText: withSections({ handFiles: [handFile()] }) });
  const res = p.apply([{ type: 'RenameMember', element: 'loan', member: 'fields/due-at', newName: 'return-by' }]);
  assert.equal(res.ok, true, JSON.stringify(res.diagnostics?.slice(0, 3)));
  const rep = /** @type {any} */ (res).reports.find((/** @type {any} */ x) => x.type === 'rename');
  assert.deepEqual(rep.handReferences, [{ handFile: 'open-loan-handler', path: 'src/lending/open-loan.ts', as: 'dueAt', now: 'returnBy' }]);
  const stale = p.diagnostics.filter((d) => d.code === 'hand.reference-stale');
  assert.equal(stale.length, 1);
  assert.equal(stale[0].severity, 'warning');
  assert.match(stale[0].message, /as dueAt.*update src\/lending\/open-loan\.ts/);
});

// @evidence ledger-claims-once
test('the ledger claims every path once with a producer that resolves and lists every hand file', () => {
  const model = /** @type {any} */ (new Project({ specText: withSections({ handFiles: [handFile()] }) }).model);
  const h = H('x');
  const good = { ledger: '0.1', entries: [
    { path: 'src/generated/loan.ts', producer: { generated: entityUid('loan') }, hash: h },
    { path: 'src/lending/open-loan.ts', producer: { hand: entityUid('open-loan') }, hash: H(FEE_CODE) },
    { path: 'src/generated/index.ts', producer: 'unowned', hash: h },
  ] };
  assert.deepEqual(checkLedger(model, good).findings, []);
  const bad = { ledger: '0.1', entries: [
    { path: 'src/generated/loan.ts', producer: { generated: entityUid('loan') }, hash: h },
    { path: 'src/generated/loan.ts', producer: 'unowned', hash: h },
    { path: 'src/x.ts', producer: { generated: 'u-ffffffffffff' }, hash: h },
    { path: 'src/y.ts', producer: { hand: entityUid('open-loan') }, hash: h },
  ] };
  assert.deepEqual(checkLedger(model, bad).findings.map((f) => f.code).sort(), ['ledger.claimed-twice', 'ledger.hand-mismatch', 'ledger.hand-unlisted', 'ledger.producer']);
  assert.deepEqual(checkLedger(model, { entries: [] }).findings.map((f) => f.code), ['ledger.format']);
});

// @evidence ledger-drift-warns
test('drift against a working tree is a warning per missing changed or unlisted file and the hash ignores CRLF', () => {
  const model = /** @type {any} */ (new Project({ specText: withSections({ handFiles: [handFile()] }) }).model);
  assert.equal(H('a\r\nb\n'), H('a\nb\n'));
  const { entries } = checkLedger(model, { ledger: '0.1', entries: [
    { path: 'src/generated/loan.ts', producer: { generated: entityUid('loan') }, hash: H('generated\n') },
    { path: 'src/lending/open-loan.ts', producer: { hand: entityUid('open-loan') }, hash: H(FEE_CODE) },
    { path: 'src/generated/gone.ts', producer: 'unowned', hash: H('') },
  ] });
  /** @type {Record<string, string>} */
  const tree = { 'src/generated/loan.ts': 'edited by hand\n', 'src/lending/open-loan.ts': FEE_CODE.replace('0', '1'), 'src/generated/stray.ts': '' };
  const out = driftOf(model, entries, { hashOf: (p) => (p in tree ? H(tree[p]) : null), list: ['src/generated/loan.ts', 'src/generated/stray.ts'] });
  assert.ok(out.every((f) => f.severity === 'warning'));
  assert.deepEqual(out.map((f) => `${f.code} ${f.path}`).sort(), [
    'hand.drift src/lending/open-loan.ts', 'ledger.drift src/generated/loan.ts', 'ledger.drift src/lending/open-loan.ts',
    'ledger.missing src/generated/gone.ts', 'ledger.unlisted src/generated/stray.ts',
  ]);
});

// @evidence ledger-drift-warns
test('exegra drift reads the ledger and the tree and fails only on a ledger error', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-drift-'));
  try {
    const spec = path.join(dir, 'spec.jsonc');
    fs.writeFileSync(spec, withSections({ handFiles: [handFile()] }));
    fs.mkdirSync(path.join(dir, 'src', 'lending'), { recursive: true });
    fs.writeFileSync(path.join(dir, 'src', 'lending', 'open-loan.ts'), FEE_CODE.replace(/\n/g, '\r\n'));
    const ledger = path.join(dir, 'ledger.json');
    fs.writeFileSync(ledger, JSON.stringify({ ledger: '0.1', entries: [{ path: 'src/lending/open-loan.ts', producer: { hand: entityUid('open-loan') }, hash: H(FEE_CODE) }] }));
    const ok = await runCommand('drift', ['--spec', spec, '--ledger', ledger, '--root', dir, '--scan', 'src'], {});
    assert.equal(ok.ok, true, JSON.stringify(ok.error));
    assert.deepEqual(ok.result.findings, []);
    fs.writeFileSync(path.join(dir, 'src', 'lending', 'extra.ts'), '');
    const warned = await runCommand('drift', ['--spec', spec, '--ledger', ledger, '--root', dir, '--scan', 'src'], {});
    assert.equal(warned.ok, true);
    assert.deepEqual(warned.result.findings.map((/** @type {any} */ f) => f.code), ['ledger.unlisted']);
    fs.writeFileSync(ledger, JSON.stringify({ ledger: '0.1', entries: [] }));
    const failed = await runCommand('drift', ['--spec', spec, '--ledger', ledger, '--root', dir], {});
    assert.equal(failed.ok, false);
    assert.equal(failed.error?.code, 'drift.ledger-invalid');
    assert.deepEqual(failed.result.findings.map((/** @type {any} */ f) => f.code), ['ledger.hand-unlisted']);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

// @evidence unlifted-markers-typed
test('an unlifted marker is accepted where raw code can go and is a pending warning not a fact', () => {
  const text = withLoanStorage({ checks: [{ name: 'loan_due_check', expression: marker() }, { name: 'loan_status_check', expression: "status <> ''" }] })(TEXT);
  const r = analyzeSpec(text);
  assert.deepEqual(codes(r.diagnostics), []);
  const pending = r.diagnostics.filter((d) => d.code === 'unlifted.pending');
  assert.equal(pending.length, 1);
  assert.equal(pending[0].severity, 'warning');
  assert.match(pending[0].message, /loan\/storage\/checks\/0\/expression is unlifted \(condition: uses a store-specific function\)/);
});

// @evidence unlifted-markers-typed
test('a marker of the wrong kind or outside a slot or malformed or reused is refused', () => {
  const text = withLoanStorage({ checks: [
    { name: 'a', expression: marker({ kind: 'expression' }) },
    { name: 'b', expression: marker({ unlifted: 'loan-due-check', reason: '', anchor: { path: '/abs.sql', locator: '', hash: 'x' } }) },
  ] })(TEXT).replace('{ "name": "title", "type": "string" }', `{ "name": "title", "type": "string", "column": { "default": { "kind": "literal", "value": ${JSON.stringify(marker({ unlifted: 'title-default' }))} } } }`);
  const r = analyzeSpec(text);
  const errs = codes(r.diagnostics).sort();
  assert.deepEqual([...new Set(errs)], ['record.column', 'unlifted.duplicate', 'unlifted.format', 'unlifted.kind', 'unlifted.slot'], 'a literal default is no code slot');
  assert.equal(errs.filter((c) => c === 'unlifted.format').length, 4);
  assert.match(r.diagnostics.find((d) => d.code === 'unlifted.kind')?.message ?? '', /is an expression \(it yields a value\); the slot takes a condition, which yields a boolean/);
});

// @evidence unlifted-backlog
test('exegra unlifted lists the markers by kind and reason with counts and the raw code texts left', async () => {
  const text = withLoanStorage({ checks: [
    { name: 'a', expression: marker() },
    { name: 'b', expression: marker({ unlifted: 'loan-b' }) },
    { name: 'c', expression: marker({ unlifted: 'loan-c', reason: 'reads a session setting' }) },
    { name: 'd', expression: 'due_at is not null' },
  ] })(TEXT).replace('"indexes": [ { "fields"', `"indexes": [ { "name": "loan_open_idx", "fields": [{ "expression": ${JSON.stringify(marker({ unlifted: 'loan-idx', kind: 'expression', reason: 'a computed key' }))} }] }, { "fields"`);
  const backlog = unliftedBacklog(/** @type {any} */ (new Project({ specText: text }).model));
  assert.equal(backlog.total, 4);
  assert.deepEqual(backlog.kinds.map((k) => [k.kind, k.count, k.reasons.map((r) => [r.reason, r.count])]), [
    ['condition', 3, [['uses a store-specific function', 2], ['reads a session setting', 1]]],
    ['expression', 1, [['a computed key', 1]]],
  ]);
  assert.deepEqual(backlog.raw.slots, [{ at: 'loan/storage/checks/3/expression', slot: 'condition' }]);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-unlifted-'));
  try {
    const spec = path.join(dir, 'spec.jsonc');
    fs.writeFileSync(spec, text);
    const out = await runCommand('unlifted', ['--spec', spec], {});
    assert.equal(out.ok, true);
    assert.equal(out.result.total, 4);
    assert.equal(out.result.kinds[0].reasons[0].markers[0].anchor.path, 'db/schema.sql');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
