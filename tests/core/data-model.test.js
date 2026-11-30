import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaims } from '../../src/core/claims.js';
import { listViews, project } from '../../src/core/projections.js';

const FIXTURE = readFileSync(fileURLToPath(new URL('../fixtures/data-model/spec.jsonc', import.meta.url)), 'utf8');

/** A minimal specification with the given records, copies and claims. */
function spec({ records = [], copies = [], claims = [], relationships = [], ...rest }) {
  return JSON.stringify({
    exegra: '0.1',
    system: { id: 's', name: 'S' },
    components: [
      { id: 'owner', name: 'Owner', category: 'computational' },
      { id: 'cache', name: 'Cache', category: 'storage' },
      { id: 'island', name: 'Island', category: 'storage' },
    ],
    relationships: [{ id: 'cache-reads-owner', kind: 'reads', from: 'cache', to: 'owner' }, ...relationships],
    records, copies, claims, ...rest,
  }, null, 2);
}

const PROFILE = {
  id: 'profile', name: 'Profile', owner: 'owner', key: ['who'],
  fields: [
    { name: 'who', type: 'principal-id', refersTo: 'principal', role: 'subject' },
    { name: 'name', type: 'display-name', personal: 'name' },
    { name: 'level', type: 'number' },
  ],
};

const notInfo = (ds) => ds.filter((d) => d.severity !== 'info');

// The data-model fixture validates with exactly one data-rule finding, the missing erasure point; a wrong enum and an unknown key field are errors with their positions; each rule reports its entity and field on a constructed violation; a data-model claim is violated, verified or inconclusive as the findings say; the Data projection draws records, copies and their edges.
// @evidence data-model-rules-computed #
// A record with a personal field and no erasure is a record-erasure-point finding, and a data-model claim over it is violated with the record as counterexample; a record that states an erasure point or a bounded erasure passes.
// @evidence personal-records-state-erasure #
// A classification is accepted when it is in the closed set and consistent with the personal class, rejected otherwise; the data-model fixture, which carries no classifications, validates unchanged.
// @evidence classification-validated #
test('the data slice validates and the rules find exactly the missing erasure point', () => {
  const r = analyzeSpec(FIXTURE);
  assert.equal(r.errorCount, 0);
  const found = notInfo(r.diagnostics);
  assert.equal(found.length, 1, found.map((d) => d.message).join('\n'));
  assert.equal(found[0].code, 'data.erasure-point');
  assert.equal(found[0].entityId, 'trade-name-snapshot');
  assert.deepEqual(found[0].path, ['copies', 5, 'erasure']);
  assert.match(found[0].message, /display-name\.name \(personal: name\)/);
  assert.ok(found[0].loc && found[0].loc.line > 1);

  const status = Object.fromEntries(evaluateClaims(/** @type {any} */ (r.model)).map((c) => [c.claimId, c]));
  assert.equal(status['erasure-point-on-every-copy'].status, 'violated');
  assert.deepEqual(status['erasure-point-on-every-copy'].counterexample?.entities, ['trade-name-snapshot', 'display-name']);
  for (const id of ['shared-copies-hold-no-principal', 'party-fields-by-id', 'copies-have-freshness', 'copies-held-near-owner']) assert.equal(status[id].status, 'verified', `${id}: ${status[id].explanation}`);
});

test('wrong enums, unknown fields and unresolved references are errors with positions; "principal" is not a reference', () => {
  const r = analyzeSpec(spec({
    records: [{ ...PROFILE, key: ['who', 'nobody'], fields: [...PROFILE.fields, { name: 'friend', type: 'profile-id', refersTo: 'no-such-record' }] }],
    copies: [{ id: 'c', name: 'C', of: ['profile'], fields: ['name', 'nickname'], heldBy: 'cache', scope: 'public', freshness: { bound: 5 } }],
  }));
  const codes = r.diagnostics.filter((d) => d.severity === 'error').map((d) => `${d.code}@${d.entityId}`);
  assert.ok(codes.includes('property.enum@c'), codes.join(', '));
  assert.ok(codes.includes('ref.unresolved@profile'), codes.join(', '));
  assert.ok(!r.diagnostics.some((d) => d.code.startsWith('ref.') && /principal/.test(d.message)));
  const enumErr = r.diagnostics.find((d) => d.code === 'property.enum');
  assert.deepEqual(enumErr?.path, ['copies', 0, 'scope']);
  assert.ok(enumErr?.loc?.line);

  // Consistency rules run once the structure is sound.
  const r2 = analyzeSpec(spec({
    records: [{ ...PROFILE, key: ['who', 'nobody'] }],
    copies: [{ id: 'c', name: 'C', of: ['profile'], fields: ['name', 'nickname'], heldBy: 'cache', scope: 'per-session', freshness: { bound: 5 }, erasure: { point: 'p' } }],
  }));
  const errs = r2.diagnostics.filter((d) => d.severity === 'error');
  assert.deepEqual(errs.map((d) => [d.code, d.path]).sort(), [
    ['copy.bound-unit', ['copies', 0, 'freshness', 'bound']],
    ['copy.field-unknown', ['copies', 0, 'fields', 1]],
    ['record.key-field', ['records', 0, 'key', 1]],
  ]);
});

test('each data rule reports its entity and field on a constructed violation', () => {
  const r = analyzeSpec(spec({
    records: [
      PROFILE,
      { id: 'deal', name: 'Deal', owner: 'owner', fields: [{ name: 'buyer', type: 'display-name', role: 'party' }, { name: 'seller', type: 'principal-id', refersTo: 'principal', role: 'party' }] },
    ],
    copies: [
      { id: 'cdn-profile', name: 'CDN profile', of: ['profile'], fields: ['who', 'level'], heldBy: 'cache', scope: 'shared', dependsOnAuthority: true, freshness: { bound: 60, unit: 'second' }, erasure: { point: 'purge' } },
      { id: 'stale', name: 'Stale', of: ['profile'], fields: ['level'], heldBy: 'island', scope: 'internal' },
    ],
  }));
  assert.equal(r.errorCount, 0, r.diagnostics.map((d) => d.message).join('\n'));
  const got = notInfo(r.diagnostics).map((d) => [d.code, d.entityId, d.path.slice(2).join('.')]).sort();
  assert.deepEqual(got, [
    ['data.freshness-bound', 'stale', 'freshness'],
    ['data.holder-reaches-owner', 'stale', 'heldBy'],
    ['data.no-principal-in-shared', 'cdn-profile', 'dependsOnAuthority'],
    ['data.no-principal-in-shared', 'cdn-profile', 'fields.0'],
    ['data.party-by-id', 'deal', 'fields.0'],
    ['data.record-erasure-point', 'profile', 'erasure'],
  ]);
  const party = r.diagnostics.find((d) => d.code === 'data.party-by-id');
  assert.match(party?.message ?? '', /"buyer".*does not refer to the principal and has the name type "display-name"/);
  const shared = r.diagnostics.find((d) => d.code === 'data.no-principal-in-shared' && d.path.includes('fields'));
  assert.match(shared?.message ?? '', /profile\.who \(principal id\)/);
});

test('a data-model claim is inconclusive when a listed rule has nothing to check, and unknown rules are errors', () => {
  const claims = [
    { id: 'shared-clean', kind: 'structural', statement: 'x', evaluate: { method: 'data-model', rules: ['no-principal-in-shared'] } },
    { id: 'fresh', kind: 'structural', statement: 'x', evaluate: { method: 'data-model', rules: ['freshness-bound'], records: ['profile'] } },
  ];
  const copies = [{ id: 'c', name: 'C', of: ['profile'], heldBy: 'cache', scope: 'per-session', freshness: { bound: 'the read stamp' }, erasure: { point: 'sign-out' } }];
  const r = analyzeSpec(spec({ records: [PROFILE], copies, claims }));
  assert.equal(r.errorCount, 0);
  const res = Object.fromEntries(evaluateClaims(/** @type {any} */ (r.model)).map((c) => [c.claimId, c.status]));
  assert.deepEqual(res, { 'shared-clean': 'inconclusive', fresh: 'verified' });

  const bad = analyzeSpec(spec({ records: [PROFILE], copies, claims: [{ id: 'k', kind: 'structural', statement: 'x', evaluate: { method: 'data-model', rules: ['erasure', 'freshness-bound'] } }] }));
  const e = bad.diagnostics.find((d) => d.code === 'claim.param.value');
  assert.deepEqual(e?.path, ['claims', 0, 'evaluate', 'rules', 0]);
});

test('the Data view exists only with records or copies and draws them with of, heldBy and owner edges', () => {
  assert.ok(!listViews(/** @type {any} */ (analyzeSpec(spec({})).model)).some((v) => v.id === 'data'));
  const model = /** @type {any} */ (analyzeSpec(FIXTURE).model);
  assert.ok(listViews(model).some((v) => v.id === 'data'));
  const scene = project(model, 'data');
  const node = (id) => scene.nodes.find((n) => n.id === id);
  assert.equal(node('trade')?.entityKind, 'record');
  assert.equal(node('store-page-variant')?.sublabel, 'Copy, shared');
  assert.equal(node('trade-name-snapshot')?.status, 'violated');
  assert.deepEqual(node('trade-name-snapshot')?.badges, ['erasure-point']);
  assert.equal(node('leaderboard-view')?.status, undefined);
  const edges = new Set(scene.edges.map((e) => `${e.from}>${e.to}:${e.label}`));
  for (const e of ['store-page-variant>game:copy of', 'store-page-variant>cdn:held by', 'game>platform-unit:owned by']) assert.ok(edges.has(e), e);
  for (const e of scene.edges) assert.ok(model.entities.has(e.entityId));
});

const ERASURE_CLAIM = { id: 'records-erase', kind: 'structural', statement: 'x', evaluate: { method: 'data-model', rules: ['record-erasure-point'] } };

test('a record with a personal field and no erasure is reported, and a claim using the rule is violated with the record as counterexample', () => {
  const r = analyzeSpec(spec({ records: [PROFILE], claims: [ERASURE_CLAIM] }));
  assert.equal(r.errorCount, 0, r.diagnostics.map((d) => d.message).join('\n'));
  const found = notInfo(r.diagnostics).filter((d) => d.code === 'data.record-erasure-point');
  assert.equal(found.length, 1, found.map((d) => d.message).join('\n'));
  assert.equal(found[0].entityId, 'profile');
  assert.deepEqual(found[0].path, ['records', 0, 'erasure']);
  assert.match(found[0].message, /"name" \(personal: name\)/);
  const status = Object.fromEntries(evaluateClaims(/** @type {any} */ (r.model)).map((c) => [c.claimId, c]));
  assert.equal(status['records-erase'].status, 'violated');
  assert.deepEqual(status['records-erase'].counterexample?.entities, ['profile']);
});

test('a record that states an erasure point, or a bounded retention with its unit, passes the record-erasure-point rule', () => {
  for (const erasure of [{ point: "the principal's deletion" }, { bound: 30, unit: 'day' }]) {
    const r = analyzeSpec(spec({ records: [{ ...PROFILE, erasure }], claims: [ERASURE_CLAIM] }));
    assert.equal(r.errorCount, 0, JSON.stringify(erasure));
    assert.equal(notInfo(r.diagnostics).filter((d) => d.code === 'data.record-erasure-point').length, 0, JSON.stringify(erasure));
    const status = Object.fromEntries(evaluateClaims(/** @type {any} */ (r.model)).map((c) => [c.claimId, c.status]));
    assert.equal(status['records-erase'], 'verified', JSON.stringify(erasure));
  }
});

test('a bounded erasure without a unit is an error and does not satisfy the rule', () => {
  const r = analyzeSpec(spec({ records: [{ ...PROFILE, erasure: { bound: 30 } }] }));
  assert.ok(r.diagnostics.some((d) => d.code === 'record.bound-unit' && d.severity === 'error' && d.entityId === 'profile'));
  assert.equal(notInfo(r.diagnostics).filter((d) => d.code === 'data.record-erasure-point').length, 1);
});

test('a credential field counts as personal for the record erasure rule, and a record with no personal or credential field is not checked', () => {
  const credential = { id: 'secret', name: 'Secret', owner: 'owner', key: ['id'], fields: [{ name: 'id', type: 'secret-id' }, { name: 'value', type: 'secret-value', classification: 'credential' }] };
  const plain = { id: 'plain', name: 'Plain', owner: 'owner', key: ['id'], fields: [{ name: 'id', type: 'plain-id' }, { name: 'level', type: 'number', classification: 'public' }] };
  const r = analyzeSpec(spec({ records: [credential, plain], claims: [{ ...ERASURE_CLAIM, id: 'c2' }] }));
  assert.equal(r.errorCount, 0, r.diagnostics.map((d) => d.message).join('\n'));
  const found = notInfo(r.diagnostics).filter((d) => d.code === 'data.record-erasure-point');
  assert.deepEqual(found.map((d) => d.entityId), ['secret']);
  const status = Object.fromEntries(evaluateClaims(/** @type {any} */ (r.model)).map((c) => [c.claimId, c]));
  assert.equal(status.c2.status, 'violated');
  assert.deepEqual(status.c2.counterexample?.entities, ['secret']);
});

test('classification is a closed set; personal is stated only through the personal class', () => {
  const field = (extra) => ({ name: 'level', type: 'number', ...extra });
  const cases = [
    [{ classification: 'public' }, null],
    [{ classification: 'internal' }, null],
    [{ classification: 'credential' }, null],
    [{ classification: 'personal', personal: 'activity' }, null],
    [{ classification: 'secret' }, 'property.enum'],
    [{ classification: 'personal' }, 'field.classification-personal'],
    [{ classification: 'internal', personal: 'name' }, 'field.classification-conflict'],
    [{ classification: 'personal', personal: 'name' }, null],
  ];
  for (const [extra, code] of cases) {
    const r = analyzeSpec(spec({ records: [{ id: 'rec', name: 'Rec', owner: 'owner', key: ['id'], fields: [{ name: 'id', type: 'rec-id' }, field(extra)] }] }));
    const errs = r.diagnostics.filter((d) => d.severity === 'error');
    if (code === null) assert.equal(errs.length, 0, `${JSON.stringify(extra)}: ${errs.map((d) => d.message).join('\n')}`);
    else {
      assert.ok(errs.some((d) => d.code === code), `${JSON.stringify(extra)}: expected ${code}, got ${errs.map((d) => d.code).join(', ')}`);
      assert.deepEqual(errs.find((d) => d.code === code)?.path.slice(-1), ['classification']);
    }
  }
});

test('a specification without classifications and with personal fields that state an erasure has no errors', () => {
  const r = analyzeSpec(spec({ records: [{ ...PROFILE, erasure: { point: 'deletion' } }] }));
  assert.equal(r.errorCount, 0, r.diagnostics.map((d) => d.message).join('\n'));
  assert.ok(!r.diagnostics.some((d) => /classification/.test(d.code)));
});

const VISITOR = { id: 'visitor', name: 'Visitor', level: 'platform', holders: ['anonymous'] };
const MEMBER = { id: 'member', name: 'Member', level: 'tenant', holders: ['person'] };
/** @param {string} id @param {string[]} rules */
const ruleClaim = (id, rules) => ({ id, kind: 'structural', statement: 'x', evaluate: { method: 'data-model', rules } });
/** @param {any} r */
const statuses = (r) => Object.fromEntries(evaluateClaims(/** @type {any} */ (r.model)).map((c) => [c.claimId, c]));
/** @param {any} r @param {string} rule */
const found = (r, rule) => notInfo(r.diagnostics).filter((d) => d.code === `data.${rule}`);

// A principal or personal field readable by a role with anonymous holders and no condition is a finding at the
// read that grants it; a condition, a role without anonymous holders, or no declared read leaves it unreported.
// @evidence field-read-visibility-checked #
test('principal-not-anonymous-readable finds principal data an anonymous role reads without a condition', () => {
  const author = { id: 'author-page', name: 'Author page', owner: 'owner', key: ['slug'], erasure: { point: 'deletion' },
    read: { roles: ['visitor', 'member'] },
    fields: [
      { name: 'slug', type: 'text' },
      { name: 'owner-id', type: 'principal-id', refersTo: 'principal' },
      { name: 'email', type: 'email', personal: 'contact', read: { roles: ['visitor'], condition: 'principal.id == record.owner-id' } },
      { name: 'bio', type: 'text' },
    ] };
  const r = analyzeSpec(spec({ records: [author], roles: [VISITOR, MEMBER], claims: [ruleClaim('anon', ['principal-not-anonymous-readable'])] }));
  assert.equal(r.errorCount, 0, r.diagnostics.map((d) => d.message).join('\n'));
  const f = found(r, 'principal-not-anonymous-readable');
  assert.deepEqual(f.map((d) => [d.entityId, d.path.slice(2)]), [['author-page', ['read']]]);
  assert.match(f[0].message, /"owner-id".*a principal id.*"visitor"/);
  assert.equal(statuses(r).anon.status, 'violated');

  const fixed = { ...author, fields: author.fields.map((x) => (x.name === 'owner-id' ? { ...x, read: { roles: ['member'] } } : x)) };
  const ok = analyzeSpec(spec({ records: [fixed], roles: [VISITOR, MEMBER], claims: [ruleClaim('anon', ['principal-not-anonymous-readable'])] }));
  assert.equal(found(ok, 'principal-not-anonymous-readable').length, 0);
  assert.equal(statuses(ok).anon.status, 'verified');

  const bad = analyzeSpec(spec({ records: [{ ...author, read: { roles: ['nobody'] } }], roles: [VISITOR] }));
  assert.ok(bad.diagnostics.some((d) => d.severity === 'error' && d.code.startsWith('ref.')), 'a read role must be a declared role');
});

// Every dependency a copy declares in reads must be a part of its key, and a shared copy may not read a
// dependency marked not shareable; a copy that declares no reads is not checked.
// @evidence copy-key-covers-dependencies #
test('key-covers-dependencies finds a read setting missing from the key and a non-shareable read in a shared copy', () => {
  const page = { id: 'page', name: 'Page', owner: 'owner', key: ['id'], fields: [{ name: 'id', type: 'page-id' }, { name: 'body', type: 'text' }] };
  const view = { id: 'page-view', name: 'Page view', of: ['page'], heldBy: 'cache', scope: 'shared', freshness: { bound: 60, unit: 'second' },
    key: [{ kind: 'tenant' }, { kind: 'view', ref: 'home' }],
    reads: [{ kind: 'view', ref: 'home' }, { kind: 'setting', ref: 'theme' }, { kind: 'setting', ref: 'locale-override', shareable: false }] };
  const r = analyzeSpec(spec({ records: [page], copies: [view], claims: [ruleClaim('keys', ['key-covers-dependencies'])] }));
  assert.equal(r.errorCount, 0, r.diagnostics.map((d) => d.message).join('\n'));
  assert.deepEqual(found(r, 'key-covers-dependencies').map((d) => d.path.slice(2).join('.')), ['reads.1', 'reads.2', 'reads.2.shareable']);
  assert.match(found(r, 'key-covers-dependencies')[0].message, /setting "theme".*not a part of its key/);
  assert.equal(statuses(r).keys.status, 'violated');

  const fixedView = { ...view, key: [...view.key, { kind: 'setting', ref: 'theme' }], reads: view.reads.slice(0, 2) };
  const ok = analyzeSpec(spec({ records: [page], copies: [fixedView], claims: [ruleClaim('keys', ['key-covers-dependencies'])] }));
  assert.equal(statuses(ok).keys.status, 'verified');
  const none = analyzeSpec(spec({ records: [page], copies: [{ ...view, reads: undefined }], claims: [ruleClaim('keys', ['key-covers-dependencies'])] }));
  assert.equal(statuses(none).keys.status, 'inconclusive');
});

// In a record that states an erased form or guards, a personal field used by the key, a unique rule, a constraint,
// as a required field or by a guard needs an erasedForm every one of those uses admits; the finding names the
// field and the uses that refuse its form.
// @evidence erased-form-admissible-checked #
test('erased-form-admissible checks the erased form of each personal field against its uses', () => {
  const member = { id: 'member-row', name: 'Member', owner: 'owner', key: ['id'], erasure: { point: 'deletion' },
    unique: [['email']], guards: [{ name: 'adult-only', fields: ['birth-date'] }],
    fields: [
      { name: 'id', type: 'member-id' },
      { name: 'email', type: 'email', personal: 'contact', erasedForm: 'tombstone' },
      { name: 'birth-date', type: 'date', personal: 'other', optional: true, erasedForm: 'seal' },
      { name: 'nickname', type: 'text', personal: 'name', constraints: { maxLength: 40 } },
      { name: 'note', type: 'text', personal: 'other', optional: true },
    ] };
  const claim = ruleClaim('erased', ['erased-form-admissible']);
  // PROFILE states no erased form and no guard, so it is not checked.
  const r = analyzeSpec(spec({ records: [member, { ...PROFILE, erasure: { point: 'deletion' } }], claims: [claim] }));
  assert.equal(r.errorCount, 0, r.diagnostics.map((d) => d.message).join('\n'));
  const f = found(r, 'erased-form-admissible');
  assert.deepEqual(f.map((d) => d.path.slice(2).join('.')), ['fields.1.erasedForm', 'fields.2.erasedForm', 'fields.3']);
  assert.match(f[0].message, /"email".*tombstone.*unique/);
  assert.match(f[1].message, /"birth-date".*seal.*guard/);
  assert.match(f[2].message, /"nickname".*no erasedForm/);
  assert.equal(statuses(r).erased.status, 'violated');

  const fixed = { ...member, fields: member.fields.map((x) => ({ ...x, ...({ email: { erasedForm: 'seal' }, 'birth-date': { erasedForm: 'null' }, nickname: { erasedForm: 'seal' } })[x.name] })) };
  const ok = analyzeSpec(spec({ records: [fixed], claims: [claim] }));
  assert.equal(found(ok, 'erased-form-admissible').length, 0);
  assert.equal(statuses(ok).erased.status, 'verified');

  const typo = analyzeSpec(spec({ records: [{ ...member, guards: [{ name: 'g', fields: ['age'] }] }] }));
  assert.ok(typo.diagnostics.some((d) => d.code === 'record.guard-field' && d.severity === 'error'));
});

// A record declared a data subject makes every field referring to it personal data: a referencing record
// without an erasure, an erasing retention or onDelete cascade or set-null, and a copy of such a field without
// an erasure point, are findings; a shared copy holding such a field is a no-principal-in-shared finding.
// @evidence data-subject-references-erased #
test('subject-reference-erasure follows a reference to a data-subject record into records and copies', () => {
  const contact = { id: 'contact', name: 'Contact', owner: 'owner', key: ['id'], dataSubject: true, erasure: { point: 'contact erasure' },
    fields: [{ name: 'id', type: 'contact-id' }, { name: 'email', type: 'email', personal: 'contact' }] };
  const gift = { id: 'gift', name: 'Gift', owner: 'owner', key: ['id'],
    fields: [{ name: 'id', type: 'gift-id' }, { name: 'donor', type: 'contact-id', refersTo: 'contact' }, { name: 'amount', type: 'number' }] };
  const copies = [
    { id: 'gift-search', name: 'Gift search', of: ['gift'], heldBy: 'cache', scope: 'internal', freshness: { bound: 5, unit: 'second' } },
    { id: 'gift-board', name: 'Gift board', of: ['gift'], fields: ['donor', 'amount'], heldBy: 'cache', scope: 'shared', freshness: { bound: 5, unit: 'second' }, erasure: { point: 'purge' } },
  ];
  const claim = ruleClaim('subjects', ['subject-reference-erasure']);
  const r = analyzeSpec(spec({ records: [contact, gift], copies, claims: [claim] }));
  assert.equal(r.errorCount, 0, r.diagnostics.map((d) => d.message).join('\n'));
  assert.deepEqual(found(r, 'subject-reference-erasure').map((d) => d.entityId).sort(), ['gift', 'gift-search']);
  assert.match(found(r, 'no-principal-in-shared')[0].message, /gift\.donor \(data subject: contact\)/);
  assert.equal(statuses(r).subjects.status, 'violated');

  const cleared = { ...gift, fields: gift.fields.map((x) => (x.name === 'donor' ? { ...x, optional: true, onDelete: 'set-null' } : x)) };
  const ok = analyzeSpec(spec({ records: [contact, cleared], copies: [{ ...copies[0], erasure: { point: 'reindex' } }], claims: [claim] }));
  assert.equal(found(ok, 'subject-reference-erasure').length, 0);
  assert.equal(statuses(ok).subjects.status, 'verified');

  // Without a dataSubject record nothing changes.
  const plain = analyzeSpec(spec({ records: [{ ...contact, dataSubject: undefined }, gift], copies, claims: [claim] }));
  assert.equal(found(plain, 'subject-reference-erasure').length, 0);
  assert.equal(found(plain, 'no-principal-in-shared').length, 0);
  assert.equal(statuses(plain).subjects.status, 'inconclusive');
});

// A retention may keep records permanently (only with then archive), state a minimum no longer than its period,
// and name the hold records that suspend it; a permanent retention is not an erasure point.
// @evidence retention-minimum-permanent-holds #
test('retention minimum, permanent and suspendedBy holds are checked for consistency', () => {
  const hold = { id: 'legal-hold', name: 'Legal hold', owner: 'owner', key: ['id'], fields: [{ name: 'id', type: 'hold-id' }] };
  const ledger = { id: 'ledger', name: 'Ledger', owner: 'owner', key: ['id'], fields: [{ name: 'id', type: 'entry-id' }, { name: 'payer', type: 'text', personal: 'financial' }] };
  /** @param {any} retention */
  const run = (retention) => analyzeSpec(spec({ records: [hold, ledger], retentions: [{ id: 'keep-ledger', record: 'ledger', ...retention }], claims: [ERASURE_CLAIM] }));
  const errs = (/** @type {any} */ r) => r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code);

  const good = run({ keepFor: '3650 d', minimum: '2555 d', then: 'delete', suspendedBy: ['legal-hold'] });
  assert.deepEqual(errs(good), []);
  assert.equal(statuses(good)['records-erase'].status, 'verified');
  assert.deepEqual(errs(run({ keepFor: '30 d', minimum: '365 d', then: 'delete' })), ['retention.minimum-exceeds-period']);
  assert.deepEqual(errs(run({ keepFor: '30 d', minimum: 'a year', then: 'delete' })), ['retention.duration']);
  assert.deepEqual(errs(run({ keepFor: 'permanent', then: 'delete' })), ['retention.permanent-deletes']);
  assert.ok(errs(run({ keepFor: '30 d', then: 'delete', suspendedBy: ['no-such-hold'] })).some((c) => c.startsWith('ref.')));

  const permanent = run({ keepFor: 'permanent', then: 'archive', archiveTo: 'island' });
  assert.deepEqual(errs(permanent), []);
  assert.equal(statuses(permanent)['records-erase'].status, 'violated', 'a permanent retention is not an erasure point');
});
