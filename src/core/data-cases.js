// Data cases (EX-6): integrity relations evaluated over example data instead of the specification's own entities.
// A typed example fixture (or an inline value with its type) is lowered into a scope of its own: chosen lists and
// maps of the value become entity kinds, their items entities, their fields properties. Relations written in the
// claim are then computed over that scope by the integrity evaluator (least model, stratified, so a cycle in the
// data terminates), and each case's expected answers are compared with what was derived. docs/integrity-rules.md,
// "Data cases".

import { parseRule, checkRule, analyzeRelations, relationTables, relationsOfRule, evaluateFormula, valueKey, tupleKey, tupleOf, keyText } from './integrity.js';
import { fnTypeOf, resolveFixtureRef } from './function.js';
import { decodeValue, FnEvalError, typeText } from './function-value.js';
import { setAtPath, OverrideError } from './function-fixtures.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./function-value.js').FnType} FnType */

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {FnType} t @returns {FnType} */
const unopt = (t) => (t.k === 'option' ? unopt(t.of) : t);
const KIND_RE = /^[A-Za-z_][A-Za-z0-9_]*(-[A-Za-z0-9_]+)*$/;

/**
 * A value as the scope holds it: a number of an id type (such as a u64 record id) becomes its text, so that it names
 * the entity whose id it is, as entity ids are strings.
 * @param {FnType} t @param {any} v @returns {any}
 */
function asRef(t, v) {
  t = unopt(t);
  if (t.k === 'alias' && typeof v === 'number') return String(v);
  if (t.k === 'list' && Array.isArray(v)) return v.map((x) => asRef(t.of, x));
  return v;
}

/**
 * @typedef {Object} Scope a model-shaped view of lowered data that the integrity evaluator reads
 * @property {Map<string, any>} entities
 * @property {Record<string, any[]>} byKind
 * @property {{entities: Record<string, {properties: Record<string, any>}>}} meta
 */

/**
 * The lowering of a value of type `type`: each `{kind, from}` takes the list or map at the dotted path `from`. A
 * list item is an entity whose id is its `id` field (else `<kind>#<index>`); a map entry is an entity whose id is
 * its key. A struct item's fields are its properties; any other item is the property `value`. A number of an id
 * type is held as its text, so it refers to the entity with that id. With no
 * `entities`, every list or map field of a struct value becomes a kind named after the field.
 * @param {any} json @param {FnType} type @param {any} entities
 * @returns {{scope: Scope, problems: string[]}}
 */
export function lowerValue(json, type, entities) {
  /** @type {string[]} */
  const problems = [];
  /** @type {Scope} */
  const scope = { entities: new Map(), byKind: {}, meta: { entities: {} } };
  /** @type {{kind: string, from: string}[]} */
  let plan = [];
  if (entities === undefined) {
    const t = unopt(type);
    if (t.k !== 'struct') problems.push(`a ${typeText(type)} is not a struct, so "entities" must say which lists or maps of it to lower`);
    else for (const f of t.fields) { const ft = unopt(f.type); if (ft.k === 'list' || ft.k === 'map') plan.push({ kind: f.name, from: f.name }); }
    if (t.k === 'struct' && !plan.length) problems.push(`${typeText(type)} has no list or map field to lower`);
  } else if (!Array.isArray(entities) || !entities.every((x) => isObj(x) && typeof x.kind === 'string' && typeof x.from === 'string')) {
    problems.push('"entities" must be a list of {kind, from}');
  } else plan = entities;
  for (const { kind, from } of plan) {
    if (!KIND_RE.test(kind)) { problems.push(`"${kind}" cannot name a kind in a rule`); continue; }
    if (scope.meta.entities[kind]) { problems.push(`the kind "${kind}" is lowered twice`); continue; }
    let t = type, v = json, at = '';
    for (const seg of from.split('.').filter((s) => s !== '')) {
      t = unopt(t);
      const f = t.k === 'struct' ? t.fields.find((x) => x.name === seg) : undefined;
      if (!f) { problems.push(`"${from}" does not lead into a ${typeText(type)}: ${at || 'the value'} has no field "${seg}"`); t = /** @type {any} */ (null); break; }
      t = f.type; v = isObj(v) ? v[seg] : undefined; at = at ? `${at}.${seg}` : seg;
    }
    if (!t) continue;
    t = unopt(t);
    if (t.k !== 'list' && t.k !== 'map') { problems.push(`"${from}" is a ${typeText(t)}, not a list or a map`); continue; }
    const item = unopt(t.k === 'list' ? t.of : t.value);
    /** @type {Record<string, any>} */
    const properties = { id: {} };
    if (item.k === 'struct') for (const f of item.fields) properties[f.name] = {};
    else properties.value = {};
    scope.meta.entities[kind] = { properties };
    scope.byKind[kind] = [];
    /** @type {[string, any][]} */
    const rows = t.k === 'list'
      ? (Array.isArray(v) ? v : []).map((x, i) => [isObj(x) && (typeof x.id === 'string' || typeof x.id === 'number') ? String(x.id) : `${kind}#${i}`, x])
      : Object.entries(isObj(v) ? v : {});
    for (const [id, x] of rows) {
      if (scope.entities.has(id)) { problems.push(`the id "${id}" is lowered twice (as ${scope.entities.get(id).kind} and ${kind})`); continue; }
      /** @type {Record<string, any>} */
      const data = { id };
      if (item.k === 'struct' && isObj(x)) {
        for (const [k, fv] of Object.entries(x)) { const f = item.fields.find((y) => y.name === k); data[k] = f ? asRef(f.type, fv) : fv; }
        data.id = id;
      } else data.value = asRef(item, x);
      const e = { id, kind, data, loc: { line: 0, column: 0 }, path: [] };
      scope.entities.set(id, e);
      scope.byKind[kind].push(e);
    }
  }
  return { scope, problems };
}

/**
 * The value and type of a case: a fixture reference (an id, or {fixture, with}) or an inline {type, value}.
 * @param {Model} model @param {any} c
 * @returns {{json: any, type: FnType, ref?: string} | {problem: string}}
 */
export function caseValue(model, c) {
  if (!isObj(c)) return { problem: 'a case is an object' };
  if (c.fixture !== undefined) {
    const ref = typeof c.fixture === 'string' ? { fixture: c.fixture, ...(c.with !== undefined ? { with: c.with } : {}) } : c.fixture;
    const r = resolveFixtureRef(model, ref);
    return 'problem' in r ? r : { ...r, ref: ref.fixture };
  }
  const type = fnTypeOf(model, c.type);
  if (!type) return { problem: c.type === undefined ? 'a case names a "fixture" or gives a "type" and a "value"' : `the type "${c.type}" does not resolve` };
  let json = 'value' in c ? c.value : null;
  try {
    if (c.with !== undefined) {
      if (!isObj(c.with)) return { problem: '"with" is an object of dotted path to value' };
      for (const [path, value] of Object.entries(c.with)) json = setAtPath(json, type, path.split('.'), value);
    }
    decodeValue(type, json, 'value');
  } catch (x) {
    if (x instanceof FnEvalError || x instanceof OverrideError) return { problem: `the value is not a ${typeText(type)}: ${x.message}` };
    throw x;
  }
  return { json, type };
}

/** The relations of a claim as integrityRelation entities of a scope. @param {any} relations */
function relationEntities(relations) {
  return (Array.isArray(relations) ? relations : []).map((r, i) => ({
    id: isObj(r) && typeof r.id === 'string' ? r.id : `relation#${i}`, kind: 'integrityRelation', data: isObj(r) ? r : {}, loc: { line: 0, column: 0 }, path: [],
  }));
}

/** A tuple of typed keys as text, e.g. (a, b). @param {string[]} vs */
const tupleText = (vs) => `(${vs.map(keyText).join(', ')})`;

/**
 * @typedef {{index: number, kind: 'missing'|'unexpected'|'rule', relation?: string, tuple?: string[], text: string}} Mismatch
 * @typedef {{name: string, problems: string[], mismatches: Mismatch[], checked: number}} CaseRun
 */

/**
 * One case: lower its value, compute the claim's relations over it, and compare each expectation. An expectation is
 * {relation, tuples} (the derived relation is exactly these tuples) or {rule, holds} (the formula holds or not).
 * @param {Model} model @param {any} ev @param {any} c @param {string} name
 * @returns {CaseRun}
 */
export function runCase(model, ev, c, name) {
  /** @type {CaseRun} */
  const out = { name, problems: [], mismatches: [], checked: 0 };
  const val = caseValue(model, c);
  if ('problem' in val) { out.problems.push(val.problem); return out; }
  const low = lowerValue(val.json, val.type, ev.entities);
  if (low.problems.length) { out.problems.push(...low.problems); return out; }
  const scope = /** @type {any} */ (low.scope);
  scope.byKind.integrityRelation = relationEntities(ev.relations);
  const { rels, arity } = analyzeRelations(scope);
  for (const r of rels.values()) if (r.problem) out.problems.push(`relation "${r.id}": ${r.problem.message}`);
  if (out.problems.length) return out;
  const expect = Array.isArray(c.expect) ? c.expect : [];
  if (!expect.length) out.problems.push('it states no expectation');
  expect.forEach((/** @type {any} */ x, /** @type {number} */ i) => {
    if (isObj(x) && typeof x.relation === 'string') {
      const r = rels.get(x.relation);
      if (!r) { out.problems.push(`expectation ${i} names "${x.relation}", which is not a relation of the claim`); return; }
      if (!Array.isArray(x.tuples) || !x.tuples.every((/** @type {any} */ t) => Array.isArray(t) && t.length === r.params.length)) {
        out.problems.push(`expectation ${i}: "tuples" must be a list of ${r.params.length}-value lists`); return;
      }
      const table = /** @type {Set<string>} */ (relationTables(scope, [r.id]).get(r.id));
      const want = new Set(x.tuples.map((/** @type {any[]} */ t) => tupleKey(t.map((v) => valueKey(typeof v === 'number' ? String(v) : v)))));
      /** @type {Mismatch[]} */
      const diff = [
        ...[...want].filter((k) => !table.has(k)).map((k) => ({ kind: /** @type {const} */ ('missing'), key: k })),
        ...[...table].filter((k) => !want.has(k)).map((k) => ({ kind: /** @type {const} */ ('unexpected'), key: k })),
      ].sort((a, b) => (a.key < b.key ? -1 : a.key > b.key ? 1 : 0)).map(({ kind, key }) => {
        const tuple = tupleOf(key);
        return { index: i, kind, relation: r.id, tuple, text: kind === 'missing' ? `${r.id}${tupleText(tuple)} is expected but not derived` : `${r.id}${tupleText(tuple)} is derived but not expected` };
      });
      out.checked++;
      if (diff.length) out.mismatches.push(diff[0]);
    } else if (isObj(x) && typeof x.rule === 'string' && typeof x.holds === 'boolean') {
      const parsed = parseRule(x.rule);
      if (!parsed.ok) { out.problems.push(`expectation ${i}: ${parsed.error.message} (at character ${parsed.error.pos + 1})`); return; }
      const bad = checkRule(parsed.ast, scope.meta, { arity });
      if (bad.length) { out.problems.push(`expectation ${i}: ${bad.map((p) => p.message).join(' ')}`); return; }
      const used = relationsOfRule(scope, parsed.ast);
      const res = evaluateFormula(scope, parsed.ast, relationTables(scope, used.used));
      out.checked++;
      if (res.holds !== x.holds) {
        const cx = res.counterexamples[0];
        const at = cx && cx.vars.length ? ` (first counterexample: ${cx.vars.map((v, j) => `${v} = ${keyText(cx.values[j])}`).join(', ')})` : '';
        out.mismatches.push({ index: i, kind: 'rule', text: `the rule "${x.rule}" ${res.holds ? 'holds' : 'is violated'}, but the case expects it ${x.holds ? 'to hold' : 'to be violated'}${at}` });
      }
    } else out.problems.push(`expectation ${i} must be {relation, tuples} or {rule, holds}`);
  });
  return out;
}

/** @param {any} c @param {number} i */
const caseName = (c, i) => (isObj(c) && typeof c.name === 'string' ? `"${c.name}"` : `case ${i}`);

/**
 * The case a negative runs: one of the claim's cases (by index or name) with the negative's `with` overrides added
 * to its value, or its `value` or `expect` instead.
 * @param {any[]} cases @param {any} n
 */
function negativeCase(cases, n) {
  const i = typeof n?.case === 'number' ? n.case : cases.findIndex((c) => isObj(c) && c.name === n?.case);
  const base = cases[i];
  if (!isObj(base)) return null;
  const c = { ...base };
  if (n.with !== undefined) c.with = { ...(isObj(base.with) ? base.with : {}), ...(isObj(n.with) ? n.with : {}) };
  if ('value' in n) c.value = n.value;
  if (n.expect !== undefined) c.expect = n.expect;
  return { c, i };
}

export const DATA_CASES = 'exegra.data-cases/0.1';

/**
 * A data-cases claim: every case's expectations must match what its relations derive over its lowered value, and
 * every negative (a case with a mutated value or a wrong expectation) must be detected as a mismatch. Verified needs
 * at least one negative; a mismatch of a case is a violation naming its first differing tuple.
 * @param {Model} model @param {any} ev
 * @returns {{outcome: 'pass'|'fail'|'undecided', evaluator: string, scope: string, explanation: string, selected: string[],
 *   counterexample?: {summary: string, entities: string[]}, dataCases: {cases: CaseRun[], negatives: (CaseRun & {detected: boolean})[]}}}
 */
export function evaluateDataCases(model, ev) {
  const cases = Array.isArray(ev.cases) ? ev.cases : [];
  const fixtures = [...new Set(cases.map((c) => (isObj(c) ? (typeof c.fixture === 'string' ? c.fixture : c.fixture?.fixture) : undefined)).filter((x) => typeof x === 'string'))];
  const relIds = relationEntities(ev.relations).map((r) => r.id);
  const scope = `Computed the relations ${relIds.map((r) => `"${r}"`).join(', ') || '(none)'} as least models over the lowered data of ${cases.length} case(s) and compared each expected answer. The cases are examples: other data was not examined.`;
  const base = { evaluator: DATA_CASES, scope, selected: fixtures };
  const runs = cases.map((c, i) => runCase(model, ev, c, caseName(c, i)));
  /** @type {(CaseRun & {detected: boolean})[]} */
  const negs = (Array.isArray(ev.negatives) ? ev.negatives : []).map((n, i) => {
    const nc = negativeCase(cases, n);
    if (!nc) return { name: `negative ${i}`, problems: [`it names no case of the claim (${JSON.stringify(n?.case)})`], mismatches: [], checked: 0, detected: false };
    const r = runCase(model, ev, nc.c, `negative ${i} (of ${caseName(cases[nc.i], nc.i)})`);
    return { ...r, detected: !r.problems.length && r.mismatches.length > 0 };
  });
  const dataCases = { cases: runs, negatives: negs };
  if (!cases.length) return { ...base, dataCases, outcome: 'undecided', explanation: 'The claim states no case.' };
  const broken = runs.find((r) => r.problems.length);
  if (broken) return { ...base, dataCases, outcome: 'undecided', explanation: `${broken.name} could not be evaluated: ${broken.problems.join('; ')}.` };
  const failed = runs.find((r) => r.mismatches.length);
  if (failed) {
    const m = failed.mismatches[0];
    const summary = `${failed.name}, expectation ${m.index}: ${m.text}`;
    return { ...base, dataCases, outcome: 'fail', counterexample: { summary, entities: fixtures }, explanation: `${summary}.` };
  }
  const checked = runs.reduce((n, r) => n + r.checked, 0);
  const held = `Every one of the ${checked} expectation(s) of the ${runs.length} case(s) matched what the relations derive`;
  if (!negs.length) return { ...base, dataCases, outcome: 'undecided', explanation: `${held}, but the claim declares no negative, so nothing shows these cases can fail. Add a negative: a case with a mutated value (with) or a wrong expectation (expect).` };
  const missed = negs.filter((n) => !n.detected);
  if (missed.length) return { ...base, dataCases, outcome: 'undecided', explanation: `${held}, but ${missed.map((n) => `${n.name} was not detected (${n.problems.length ? n.problems.join('; ') : 'every expectation still matched'})`).join('; ')}.` };
  return { ...base, dataCases, outcome: 'pass', explanation: `${held}, and each of its ${negs.length} negative(s) was detected: ${negs.map((n) => `${n.name}: ${n.mismatches[0].text}`).join('; ')}.` };
}

/**
 * The shape rules of a data-cases claim's parameters, for validation: the cases' fixtures exist and lower, the
 * relations are valid over each lowered value. Problems of evaluation (a mismatch) are not diagnostics.
 * @param {Model} model @param {any} ev
 * @returns {{code: string, message: string, sub: (string|number)[]}[]}
 */
export function dataCasesDiagnostics(model, ev) {
  /** @type {{code: string, message: string, sub: (string|number)[]}[]} */
  const out = [];
  if (!Array.isArray(ev.cases) || !ev.cases.length) out.push({ code: 'claim.data-cases', message: 'A data-cases claim needs at least one case in "cases".', sub: ['cases'] });
  if (!Array.isArray(ev.relations)) out.push({ code: 'claim.data-cases', message: '"relations" must be a list of {id, statement, params, clauses}.', sub: ['relations'] });
  (Array.isArray(ev.cases) ? ev.cases : []).forEach((/** @type {any} */ c, /** @type {number} */ i) => {
    const r = runCase(model, ev, c, caseName(c, i));
    for (const p of r.problems) out.push({ code: 'claim.data-cases', message: `${caseName(c, i)}: ${p}.`, sub: ['cases', i] });
  });
  (Array.isArray(ev.negatives) ? ev.negatives : []).forEach((/** @type {any} */ n, /** @type {number} */ i) => {
    if (!negativeCase(Array.isArray(ev.cases) ? ev.cases : [], n)) out.push({ code: 'claim.data-cases', message: `Negative ${i} names no case of the claim (by index or name).`, sub: ['negatives', i] });
  });
  return out;
}
