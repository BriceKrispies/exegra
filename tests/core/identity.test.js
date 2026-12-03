import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { Project } from '../../src/core/project.js';
import { analyzeSpec } from '../../src/core/analyze.js';
import { identityTable, spellingTable, entityUid, memberUid, resolveElement } from '../../src/core/identity.js';
import { spell, formsOf, wordsOf } from '../../src/core/spelling.js';
import { verifyRename } from '../../src/core/rename.js';
import { runCommand } from '../../cli/commands.js';

// Identity and spelling (docs/model-and-format.md, "Identity and spelling") on the lending library fixture.

const SPEC = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', 'fixtures', 'identity', 'spec.jsonc');
const TEXT = fs.readFileSync(SPEC, 'utf8');
const errors = (/** @type {any[]} */ d) => d.filter((x) => x.severity === 'error').map((x) => `${x.code} ${x.message}`);
const library = () => new Project({ specText: TEXT });
/** @param {Project} p @param {string} site */
const uidAt = (p, site) => identityTable(/** @type {any} */ (p.model)).bySite.get(site)?.uid;
/** @param {string} a @param {string} b */
const once = (a, b) => {
  assert.equal(TEXT.split(a).length, 2, `"${a}" occurs once`);
  return TEXT.replace(a, b);
};

// @evidence identity-derived-once
test('every element of an unrenamed specification has a derived uid and none is recorded', () => {
  const p = library();
  assert.deepEqual(errors(p.diagnostics), []);
  const t = identityTable(/** @type {any} */ (p.model));
  assert.ok(t.elements.length > 30);
  assert.ok(t.elements.every((e) => e.recorded === null && e.uid === e.derived && /^u-[0-9a-f]{12}$/.test(e.uid)));
  assert.equal(uidAt(p, 'loan'), entityUid('loan'));
  assert.equal(uidAt(p, 'payment/variants/card/fields/last-four'), memberUid(memberUid(entityUid('payment'), 'variants', 'card'), 'fields', 'last-four'));
  assert.ok(t.bySite.has('loan-status/values/overdue'));
  assert.equal(resolveElement(/** @type {any} */ (p.model), /** @type {string} */ (uidAt(p, 'loan/fields/status')))?.site, 'loan/fields/status');
});

// @evidence spelling-rules-derive-forms
test('spelling forms come from the words of a name and targets follow wireCase storage naming and overrides', () => {
  assert.deepEqual(wordsOf('HTTPServer-retry_count'), ['http', 'server', 'retry', 'count']);
  assert.deepEqual(formsOf('due-at'), { camel: 'dueAt', pascal: 'DueAt', snake: 'due_at', kebab: 'due-at', screaming: 'DUE_AT' });
  assert.equal(spell('loan_status', 'as-written'), 'loan_status');
  const sp = spellingTable(/** @type {any} */ (library().model));
  assert.deepEqual(sp.get('loan/fields/due-at')?.targets, { column: 'due_at', constant: 'DUE_AT' });
  assert.deepEqual(sp.get('book/fields/shelf-code')?.targets, { column: 'shelf', constant: 'SHELF_CODE' });
  assert.deepEqual(sp.get('book/fields/shelf-code')?.overridden, ['column']);
  assert.equal(sp.get('money/fields/amount-cents')?.targets.wire, 'amountCents');
  assert.equal(sp.get('open-loan/inputs/book-id')?.targets.wire, 'bookId');
  assert.deepEqual(sp.get('loan')?.targets, { code: 'Loan', table: 'loan', constant: 'LOAN' });
});

// @evidence spelling-collision-detected
test('two members of one record spelled alike in any form are a spelling collision', () => {
  const r = analyzeSpec(once('{ "name": "status", "type": "loan-status" }', '{ "name": "status", "type": "loan-status" }, { "name": "dueAt", "type": "timestamp" }'));
  const hits = r.diagnostics.filter((d) => d.code === 'spelling.collision');
  assert.equal(hits.length, 1);
  assert.match(hits[0].message, /"loan\/fields\/due-at" and "loan\/fields\/dueAt" are spelled alike: camel "dueAt"/);
  const t = analyzeSpec(once('"spelling": { "targets": { "constant": "screaming" } }', '"spelling": { "targets": { "constant": "shouting", "wire": "camel" } }'));
  assert.deepEqual(t.diagnostics.filter((d) => d.code === 'generation.spelling').length, 2);
});

// @evidence spelling-collision-detected
test('digit runs stay apart in camel and pascal, so sec-1-1 and sec-11 do not collide', () => {
  assert.deepEqual(formsOf('sec-1-1'), { camel: 'sec1_1', pascal: 'Sec1_1', snake: 'sec_1_1', kebab: 'sec-1-1', screaming: 'SEC_1_1' });
  assert.deepEqual(formsOf('sec-11'), { camel: 'sec11', pascal: 'Sec11', snake: 'sec_11', kebab: 'sec-11', screaming: 'SEC_11' });
  assert.equal(spell('v2-api', 'camel'), 'v2Api');
  const field = '{ "name": "status", "type": "loan-status" }';
  const apart = analyzeSpec(once(field, `${field}, { "name": "sec-1-1", "type": "string" }, { "name": "sec-11", "type": "string" }`));
  assert.deepEqual(apart.diagnostics.filter((d) => d.code === 'spelling.collision'), []);
  const alike = analyzeSpec(once(field, `${field}, { "name": "order-id", "type": "string" }, { "name": "order_id", "type": "string" }`));
  const hits = alike.diagnostics.filter((d) => d.code === 'spelling.collision');
  assert.equal(hits.length, 1);
  assert.match(hits[0].message, /"loan\/fields\/order-id" and "loan\/fields\/order_id" are spelled alike: camel "orderId".*column "order_id"/);
});

// @evidence rename-keeps-identity
test('RenameMember keeps the uid rewrites the structured references and reports every spelling that moved', () => {
  const p = library();
  const uid = uidAt(p, 'loan/fields/due-at');
  const r = p.apply({ type: 'RenameMember', element: 'loan', member: 'fields/due-at', newName: 'return-by' });
  assert.equal(r.ok, true, r.message);
  assert.equal(uidAt(p, 'loan/fields/return-by'), uid);
  assert.equal(uidAt(p, 'loan/fields/due-at'), undefined);
  const loan = /** @type {any} */ (p.model).entities.get('loan').data;
  assert.deepEqual(loan.unique, [['book-id', 'return-by']]);
  assert.deepEqual({ ...loan.indexes[0].fields[1] }, { field: 'return-by', order: 'desc' });
  const rep = /** @type {any} */ (r.reports)[0];
  assert.deepEqual([rep.uid, rep.from, rep.to], [uid, 'loan/fields/due-at', 'loan/fields/return-by']);
  assert.deepEqual(rep.spellings.column, ['due_at', 'return_by']);
  assert.deepEqual(rep.spellings.camel, ['dueAt', 'returnBy']);
  assert.equal(rep.unchanged, undefined);
  assert.deepEqual(rep.rewritten, ['records.1.unique.0.1', 'records.1.indexes.0.fields.1.field']);
  assert.match(p.specText, /"id": "u-[0-9a-f]{12}",\s*"element": "loan",\s*"member": "fields\/return-by"/);
});

// @evidence rename-keeps-identity
test('a rename that an override keeps from a target reports the target as pinned', () => {
  const p = library();
  const r = p.apply({ type: 'RenameMember', element: 'book', member: 'fields/shelf-code', newName: 'shelf-mark' });
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(/** @type {any} */ (r.reports)[0].pinned, ['column']);
  assert.deepEqual(/** @type {any} */ (r.reports)[0].spellings.column, ['shelf', 'shelf']);
});

// @evidence rename-keeps-identity
test('renaming an event payload field rewrites event references and scenario payload keys in place', () => {
  const p = library();
  const r = p.apply({ type: 'RenameMember', element: 'loan-opened', member: 'payload/days', newName: 'loan-days' });
  assert.equal(r.ok, true, r.message);
  assert.match(p.specText, /"guard": "event\.loan-days > 0", "effects": \[ \{ "set": "days_left", "to": "event\.loan-days" \} \]/);
  assert.match(p.specText, /"payload": \{ "loan-id": "[^"]+", "loan-days": 14 \}/);
  const v = p.apply({ type: 'RenameMember', element: 'loan-clock', member: 'variables/days_left', newName: 'remaining' });
  assert.equal(v.ok, true, v.message);
  assert.match(p.specText, /\{ "set": "remaining", "to": "event\.loan-days" \}/);
});

// @evidence rename-keeps-identity
test('renaming an entity records its uid once and its members keep theirs', () => {
  const p = library();
  const before = { loan: uidAt(p, 'loan'), status: uidAt(p, 'loan/fields/status') };
  const r = p.apply({ type: 'RenameEntity', id: 'loan', newId: 'borrowing' });
  assert.equal(r.ok, true, r.message);
  assert.equal(uidAt(p, 'borrowing'), before.loan);
  assert.equal(uidAt(p, 'borrowing/fields/status'), before.status);
  assert.deepEqual(/** @type {any} */ (r.reports)[0].spellings.table, ['loan', 'borrowing']);
  const again = p.apply({ type: 'RenameEntity', id: 'borrowing', newId: 'lending-record' });
  assert.equal(again.ok, true, again.message);
  assert.equal(/** @type {any} */ (p.model).byKind.identity.length, 1);
  assert.equal(uidAt(p, 'lending-record'), before.loan);
});

// @evidence rename-hand-edit-caught
test('a hand rename of a recorded member is identity.unresolved and the transaction is refused', () => {
  const p = library();
  assert.equal(p.apply({ type: 'RenameMember', element: 'loan', member: 'fields/due-at', newName: 'return-by' }).ok, true);
  const r = p.apply({ type: 'SetProperty', id: 'loan', property: 'fields.2.name', value: 'due-on' });
  assert.equal(r.ok, false);
  assert.ok(r.diagnostics.some((d) => d.code === 'identity.unresolved' && /fields\/return-by/.test(d.message)));
  const removed = p.apply({ type: 'DeleteMember', element: 'loan', member: 'fields/return-by' });
  assert.equal(removed.ok, false, 'the unique set and index still name it');
  assert.ok(removed.diagnostics.some((d) => d.code === 'record.unique-field'));
});

// @evidence rename-hand-edit-caught
test('a name reused after a rename gets a fresh recorded uid and a hand-made duplicate is identity.duplicate', () => {
  const p = library();
  const r = p.apply([
    { type: 'RenameMember', element: 'loan', member: 'fields/due-at', newName: 'return-by' },
    { type: 'SetProperty', id: 'loan', property: 'fields.4', value: { name: 'due-at', type: 'timestamp' } },
  ]);
  assert.equal(r.ok, true, r.message);
  const a = uidAt(p, 'loan/fields/return-by');
  const b = uidAt(p, 'loan/fields/due-at');
  assert.ok(a && b && a !== b);
  assert.equal(/** @type {any} */ (p.model).byKind.identity.length, 2);
  const dup = analyzeSpec(TEXT.replace(/\n\}\s*$/, `,\n  "identities": [ { "id": "${entityUid('book')}", "element": "loan" } ]\n}\n`));
  assert.ok(dup.diagnostics.some((d) => d.code === 'identity.duplicate' && /"book" and "loan"/.test(d.message)));
});

// @evidence rename-changes-nothing-else
test('verifyRename refuses a change in which another element changed its spelling', () => {
  const before = /** @type {any} */ (library().model);
  const renamed = library();
  renamed.apply({ type: 'RenameMember', element: 'loan', member: 'fields/due-at', newName: 'return-by' });
  const ok = verifyRename(before, /** @type {any} */ (renamed.model), /** @type {string} */ (uidAt(library(), 'loan/fields/due-at')), 'loan/fields/return-by');
  assert.deepEqual(ok.problems, []);
  const also = library();
  also.apply([
    { type: 'RenameMember', element: 'loan', member: 'fields/due-at', newName: 'return-by' },
    { type: 'SetProperty', id: 'book', property: 'fields.2.column', value: { name: 'shelf_id' } },
  ]);
  const bad = verifyRename(before, /** @type {any} */ (also.model), /** @type {string} */ (uidAt(library(), 'loan/fields/due-at')), 'loan/fields/return-by');
  assert.deepEqual(bad.problems, ['"book/fields/shelf-code" changed its spelling with the rename.']);
});

// @evidence identity-refs
test('refs answers for a member by site or uid and for an entity with the uids of both sides', async () => {
  const m = await runCommand('refs', ['--spec', SPEC, 'loan/fields/due-at'], {});
  assert.equal(m.ok, true);
  assert.equal(m.result.identity.uid, uidAt(library(), 'loan/fields/due-at'));
  assert.deepEqual(m.result.inbound.map((/** @type {any} */ x) => `${x.from} ${x.path}`), ['loan unique.0.1', 'loan indexes.0.fields.1.field']);
  const byUid = await runCommand('refs', ['--spec', SPEC, m.result.identity.uid], {});
  assert.equal(byUid.result.id, 'loan/fields/due-at');
  const e = await runCommand('refs', ['--spec', SPEC, 'book'], {});
  assert.equal(e.result.identity.uid, entityUid('book'));
  assert.deepEqual(e.result.inbound.map((/** @type {any} */ x) => [x.from, x.fromUid]), [['loan', entityUid('loan')]]);
  const all = await runCommand('identities', ['--spec', SPEC, '--under', 'payment'], {});
  assert.deepEqual(all.result.elements.map((/** @type {any} */ x) => x.site), ['payment', 'payment/variants/card', 'payment/variants/card/fields/last-four', 'payment/variants/cash']);
});

// @evidence rename-keeps-identity
test('renaming an element back to its birth name drops its now redundant identity record', () => {
  const p = library();
  const uid = uidAt(p, 'loan/fields/due-at');
  assert.equal(p.apply({ type: 'RenameMember', element: 'loan', member: 'fields/due-at', newName: 'return-by' }).ok, true);
  assert.equal(p.apply({ type: 'RenameMember', element: 'loan', member: 'fields/return-by', newName: 'due-at' }).ok, true);
  assert.equal(p.apply({ type: 'RenameEntity', id: 'book', newId: 'volume' }).ok, true);
  assert.equal(p.apply({ type: 'RenameEntity', id: 'volume', newId: 'book' }).ok, true);
  assert.equal(/** @type {any} */ (p.model).byKind.identity.length, 0);
  assert.equal(uidAt(p, 'loan/fields/due-at'), uid);
});
