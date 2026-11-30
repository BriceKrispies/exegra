// The reads of the rule language (Strata D-6544, D-6545; EX-9): balance, in_segment and setting look their operands
// up in a scope of the read's kind, and an operator's forbiddenIn refuses it where it may not appear. The shared case
// table tests/fixtures/language/read-cases.json gives each result and exact error text, for eval and check.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evalLanguage, checkLanguage, printLanguage } from '../../src/core/language-eval.js';
import { decodeValue, encodeTyped } from '../../src/core/function-value.js';
import { typeStructure } from '../../src/core/codegen-model.js';
import { spec } from '../fixtures/language/fixtures.js';

const TABLE = JSON.parse(fs.readFileSync(new URL('../fixtures/language/read-cases.json', import.meta.url), 'utf8'));

/** The kernel language of the fixtures with the three reads, their scopes and the environments of the table. @param {(d: any) => void} [more] */
function readSpec(more = () => {}) {
  return spec((d) => {
    const expr = d.types.find((/** @type {any} */ t) => t.id === 'expr');
    expr.variants.push(
      { name: 'Balance', fields: [{ name: 'unit', type: 'expr' }, { name: 'scope', type: 'expr' }] },
      { name: 'InSegment', newtype: true, fields: [{ name: 'inner', type: 'expr' }] },
      { name: 'Setting', newtype: true, fields: [{ name: 'inner', type: 'expr' }] },
    );
    d.types.push(
      { id: 'read-env', name: 'Read environment', kind: 'struct', fields: [
        { name: 'record', type: 'option<map<string, value>>' }, { name: 'old', type: 'option<map<string, value>>' }, { name: 'new', type: 'option<map<string, value>>' },
        { name: 'param', type: 'map<string, value>' }, { name: 'now', type: 'value' }, { name: 'principal', type: 'value' }, { name: 'has_role', type: 'list<string>' },
        { name: 'balances', type: 'option<map<string, map<string, value>>>' }, { name: 'segments', type: 'option<map<string, bool>>' }, { name: 'settings', type: 'option<map<string, value>>' },
      ] },
      { id: 'read-check-env', name: 'Read check environment', kind: 'struct', fields: [
        { name: 'fields', type: 'map<string, string>' }, { name: 'params', type: 'list<string>' }, { name: 'roles', type: 'list<string>' },
        { name: 'units', type: 'list<string>' }, { name: 'segments', type: 'list<string>' }, { name: 'settings', type: 'map<string, string>' }, { name: 'context', type: 'string' },
      ] },
    );
    const lang = d.languages[0];
    lang.scopes.push({ name: 'balances', kind: 'ledger' }, { name: 'segments', kind: 'segment-membership' }, { name: 'settings', kind: 'settings' });
    lang.operators.push(
      { name: 'balance', variant: 'Balance', syntax: { form: 'call', token: 'balance' }, operands: ['str', 'str'], result: 'int', nulls: 'propagate', primitive: 'ledger-balance', forbiddenIn: ['constraint', 'query-filter', 'field-default'] },
      { name: 'in-segment', variant: 'InSegment', syntax: { form: 'call', token: 'in_segment' }, operands: ['str'], result: 'bool', nulls: 'propagate', primitive: 'segment-member', forbiddenIn: ['constraint', 'segment-predicate'] },
      { name: 'setting', variant: 'Setting', syntax: { form: 'call', token: 'setting' }, operands: ['str'], result: 'any', nulls: 'propagate', primitive: 'setting-value', forbiddenIn: ['constraint'] },
    );
    more(d);
  });
}

const analysis = analyzeSpec(readSpec());
const model = /** @type {any} */ (analysis.model);
const lang = model.entities.get('rule-language');
const T = (/** @type {string} */ id) => /** @type {any} */ (typeStructure(model, id));
const exprT = T('expr'), valueT = T('value'), envT = T('read-env'), checkEnvT = T('read-check-env');
/** @param {any} r @param {any} okType */
const written = (r, okType) => (r.variant === 'Ok' ? { Ok: encodeTyped(okType, r.fields.value) } : { Err: r.fields.error });

// The language with the three reads validates with no error, and the table has eval and check cases, each named once.
// @evidence language-reads
test('the language with the reads validates and the read case table names each case once', () => {
  assert.deepEqual(analysis.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code), []);
  assert.ok(TABLE.eval.length >= 15 && TABLE.check.length >= 12);
  for (const part of ['eval', 'check']) {
    const names = TABLE[part].map((/** @type {any} */ c) => c.name);
    assert.equal(new Set(names).size, names.length, part);
  }
});

for (const c of TABLE.eval) {
  // Each read gives the table's value or exact error: a balance is 0 for an account never posted to and null for no principal, in_segment of an unknown segment is unknown-segment, setting of an unknown name unknown-setting, a null operand null and an operand of the wrong kind <read> does not apply to a <kind>.
  // @evidence language-reads # eval: balance of a held account
  test(`eval: ${c.name}`, () => {
    const e = decodeValue(exprT, c.expr, 'expr');
    const env = decodeValue(envT, { record: null, old: null, new: null, param: {}, now: 'Null', principal: 'Null', has_role: [], balances: null, segments: null, settings: null, ...c.env }, 'env');
    assert.deepEqual(written(evalLanguage(model, lang, e, env), valueT), c.result);
    assert.equal(printLanguage(model, lang, e), c.source);
  });
}

for (const c of TABLE.check) {
  // The checker gives a read its shape, refuses an undeclared unit, segment or setting named by a literal, and refuses a read where its operator's forbiddenIn names the context (balance in a constraint or a query filter, in_segment in a segment predicate).
  // @evidence language-reads # check: balance in a constraint
  test(`check: ${c.name}`, () => {
    const e = decodeValue(exprT, c.expr, 'expr');
    const env = decodeValue(checkEnvT, { fields: {}, params: [], roles: [], units: [], segments: [], settings: {}, context: '', ...c.env }, 'env');
    assert.deepEqual(written(checkLanguage(model, lang, e, env), { k: 'prim', name: 'string' }), c.result);
    assert.equal(printLanguage(model, lang, e), c.source);
  });
}

// A read needs exactly one scope of its kind, and forbiddenIn is a list of place names.
// @evidence language-reads
test('a read without its scope and a malformed forbiddenIn are refused', () => {
  const codes = (/** @type {(d: any) => void} */ m) => analyzeSpec(readSpec(m)).diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
  assert.deepEqual(codes((d) => { d.languages[0].scopes = d.languages[0].scopes.filter((/** @type {any} */ s) => s.kind !== 'ledger'); }), ['language.scope']);
  assert.deepEqual(codes((d) => { d.languages[0].scopes.push({ name: 'more_settings', kind: 'settings' }); }), ['language.scope']);
  assert.deepEqual(codes((d) => { d.languages[0].operators.find((/** @type {any} */ o) => o.name === 'setting').forbiddenIn = ['constraint', '']; }), ['language.placement']);
});

// A function evaluating the language gets the reads' scopes from its environment: each is an option field (null when the decision loaded nothing for it), and a field of another type is function.expr-type.
// @evidence language-reads
test('the eval environment of a function holds an option field per read scope', () => {
  const fn = { id: 'rule-eval', description: 'Evaluates a rule.', params: [{ name: 'e', type: 'expr' }, { name: 'env', type: 'read-env' }], returns: 'result<value, string>', body: 'eval(rule-language, e, env)',
    examples: [{ args: { e: { InSegment: { Lit: { Str: 'gold' } } }, env: { record: null, old: null, new: null, param: {}, now: 'Null', principal: 'Null', has_role: [], balances: null, segments: { gold: true }, settings: null } }, result: { Ok: { Bool: true } } }] };
  const codes = (/** @type {(d: any) => void} */ m) => analyzeSpec(readSpec((d) => { d.functions = [structuredClone(fn)]; m(d); })).diagnostics.filter((x) => x.severity === 'error').map((x) => x.code);
  assert.deepEqual(codes(() => {}), []);
  assert.deepEqual(codes((d) => { d.types.find((/** @type {any} */ t) => t.id === 'read-env').fields.find((/** @type {any} */ f) => f.name === 'segments').type = 'map<string, bool>'; }), ['function.expr-type']);
});
