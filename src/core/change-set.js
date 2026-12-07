// Effects as data (docs/request-simulation.md, section 4): the built-in change-set types a decide function returns,
// and the rules of a derivation that loads from the store and commits generically instead of naming load and commit
// contracts. The Lean request step (formal/Exegra/Req) reads these types by position, so their shape is fixed here.
//
//   change-set.type     a declared type with the id of a built-in change-set type has exactly its shape
//   derivation.store    a store derivation: rows names records, needs gives list<need>, every rows parameter is a list
//                       of a struct of fields of its record, decide gives a change-set (or a struct holding it at
//                       changes beside exactly the outputs) for a command, and the outputs for a read; its loads
//                       are query terms over records (src/core/query-term.js), and with loads needs may be left out

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */

import { checkQuery, QueryError } from './query-term.js';
import { TypeTable } from './function-core.js';

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);
/** @param {any} t */
const norm = (t) => (typeof t === 'string' ? t.replace(/\s+/g, '') : '');

/** @param {string} name @param {string} type */
const f = (name, type) => ({ name, type });

/**
 * The built-in types, in the order of their fields and variants: the Lean core decodes a change set by position.
 * A variant is [name, fields, newtype?]. `write` may be declared without its last variant, Upsert (added for
 * docs/store-sql.md), so a specification written before it keeps its shape.
 */
export const CHANGE_SET_TYPES = Object.freeze({
  cell: { kind: 'union', variants: [['Text', [f('value', 'string')], true], ['Int', [f('value', 'i64')], true], ['Num', [f('value', 'f64')], true], ['Bool', [f('value', 'bool')], true], ['Absent', [], false]] },
  'field-value': { kind: 'struct', fields: [f('field', 'string'), f('value', 'cell')] },
  write: { kind: 'union', variants: [
    ['Insert', [f('record', 'string'), f('row', 'list<field-value>')], false],
    ['Update', [f('record', 'string'), f('key', 'list<field-value>'), f('set', 'list<field-value>'), f('version', 'option<i64>')], false],
    ['Delete', [f('record', 'string'), f('key', 'list<field-value>')], false],
    ['Upsert', [f('record', 'string'), f('row', 'list<field-value>'), f('set', 'list<field-value>')], false]] },
  'event-out': { kind: 'struct', fields: [f('event', 'string'), f('payload', 'list<field-value>')] },
  'call-out': { kind: 'struct', fields: [f('contract', 'string'), f('inputs', 'list<field-value>')] },
  'change-set': { kind: 'struct', fields: [f('writes', 'list<write>'), f('events', 'list<event-out>'), f('calls', 'list<call-out>')] },
  need: { kind: 'struct', fields: [f('record', 'string'), f('field', 'string'), f('value', 'cell')] },
});

/** The declaration text of a built-in type, as a specification writes it. @param {string} id */
export function changeSetDeclaration(id) {
  const t = /** @type {any} */ (CHANGE_SET_TYPES)[id];
  if (t.kind === 'struct') return { id, kind: 'struct', fields: t.fields.map((/** @type {any} */ x) => ({ ...x })) };
  return { id, kind: 'union', variants: t.variants.map(([name, fields, newtype]) => ({ name, ...(newtype ? { newtype: true } : {}), fields: fields.map((/** @type {any} */ x) => ({ ...x })) })) };
}

/** @param {any[]} fields */
const fieldsText = (fields) => list(fields).filter(isObj).map((x) => `${x.name}: ${x.optional === true ? `option<${norm(x.type)}>` : norm(x.type)}`).join(', ');

/**
 * How a declared type departs from the built-in shape, or undefined.
 * @param {string} id @param {any} d the declaration
 */
function shapeProblem(id, d) {
  const want = /** @type {any} */ (CHANGE_SET_TYPES)[id];
  if (d.kind !== want.kind) return `is a ${d.kind ?? 'type without kind'}, the built-in ${id} is a ${want.kind}`;
  if (want.kind === 'struct') {
    const got = fieldsText(d.fields), exp = fieldsText(want.fields);
    return got === exp ? undefined : `has the fields {${got}}, the built-in ${id} has {${exp}} in that order`;
  }
  const vs = list(d.variants).filter(isObj);
  /** @param {any[]} variants */
  const text = (variants) => variants.map(([n, fs, nt]) => `${n}${nt ? '(' : '{'}${fieldsText(fs)}${nt ? ')' : '}'}`).join(' | ');
  const exp = text(want.variants);
  const got = vs.map((v) => `${v.name}${v.newtype === true ? '(' : '{'}${fieldsText(v.fields)}${v.newtype === true ? ')' : '}'}`).join(' | ');
  if (got === exp || (id === 'write' && got === text(want.variants.slice(0, -1)))) return undefined;
  return `has the variants ${got}, the built-in ${id} has ${exp} in that order${id === 'write' ? ' (Upsert may be left out)' : ''}`;
}

/**
 * A declared type with the id of a built-in change-set type has its shape. A specification that declares none of
 * them is unchanged.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkChangeSetTypes(model) {
  /** @type {Diagnostic[]} */
  const out = [];
  for (const id of Object.keys(CHANGE_SET_TYPES)) {
    const t = model.entities.get(id);
    if (t?.kind !== 'type') continue;
    const p = shapeProblem(id, t.data);
    if (p) out.push({ code: 'change-set.type', severity: 'error', message: `Type "${id}" ${p}; the request step reads it by position (docs/request-simulation.md, section 4).`, entityId: id, loc: t.loc, path: t.path });
  }
  return out;
}

/** Whether a derivation loads from the store: it names no load contract. @param {any} d */
export const isStoreDerivation = (d) => isObj(d) && (d.kind === 'read' || d.kind === 'command') && d.load === undefined;

/** The type text of a field or input: option<T> when it is optional. @param {any} x */
const fieldType = (x) => (x.optional === true ? `option<${norm(x.type)}>` : norm(x.type));

/**
 * The first problem of a store derivation, as {code, message, at}, or undefined. The functions it names exist (the
 * caller checks); `h` carries derivation.js's helpers for functions, their errors and what they return.
 * @param {Model} model @param {Entity} c @param {any} d
 * @param {{fnOf: (id: any) => any, fnErrors: (f: any, role: string) => {name: string, type: string|undefined}[], errorsFit: (errs: any[], what: string) => string|undefined, returnsFit: (f: any, role: string) => void}} h
 * @returns {{code: string, message: string, at: (string|number)[]}|undefined}
 */
export function storeDerivationProblem(model, c, d, h) {
  /** @param {string} message @param {(string|number)[]} [at] */
  const bad = (message, at = []) => ({ code: 'derivation.store', message, at });
  if (d.header === true) return bad(`The derivation of contract "${c.id}" loads from the store (it names no load contract), so it has no header step.`, ['header']);
  if (d.kind === 'command' && d.commit !== undefined) return bad(`The command derivation of contract "${c.id}" loads from the store, so it commits generically and names no commit contract.`, ['commit']);
  const rows = d.rows === undefined ? {} : d.rows;
  if (!isObj(rows)) return bad(`"rows" of the derivation of contract "${c.id}" is an object from parameter names to record ids.`, ['rows']);
  for (const [p, r] of Object.entries(rows)) {
    if (model.entities.get(/** @type {any} */ (r))?.kind !== 'record') return bad(`"rows" of the derivation of contract "${c.id}" gives parameter "${p}" the rows of ${JSON.stringify(r)}, which is not a record.`, ['rows', p]);
  }
  const inputs = new Map(list(c.data.inputs).filter(isObj).map((i) => [i.name, fieldType(i)]));
  if (d.loads !== undefined) {
    if (!Array.isArray(d.loads)) return bad(`"loads" of the derivation of contract "${c.id}" is a list of query terms.`, ['loads']);
    const ins = new Map([...inputs].map(([n, t], k) => [n, { index: k, type: t }]));
    const tt = new TypeTable();
    for (const [k, q] of d.loads.entries()) {
      try { checkQuery(model, q, { tt, inputs: ins }); } catch (e) {
        if (!(e instanceof QueryError)) throw e;
        return { code: 'derivation.query', message: `Load ${k} of contract "${c.id}": ${e.message}`, at: ['loads', k, ...e.at] };
      }
    }
  }
  if (d.transaction !== undefined) {
    const iso = ['read-committed', 'repeatable-read', 'serializable'];
    if (!isObj(d.transaction) || Object.keys(d.transaction).some((k) => k !== 'isolation') || (d.transaction.isolation !== undefined && !iso.includes(d.transaction.isolation))) {
      return { code: 'derivation.transaction', message: `"transaction" of the derivation of contract "${c.id}" is {isolation?}, the isolation one of ${iso.join(', ')}.`, at: ['transaction'] };
    }
  }
  if (d.needs === undefined && d.loads === undefined) return bad(`The derivation of contract "${c.id}" loads from the store, so it names needs, loads or both.`, ['needs']);
  const needType = model.entities.get('need');
  if (d.needs !== undefined && needType?.kind !== 'type') return bad(`The derivation of contract "${c.id}" loads from the store, so the specification declares the built-in type "need".`, ['needs']);
  const needs = d.needs === undefined ? { id: '', params: [], returns: 'list<need>' } : h.fnOf(d.needs), decide = h.fnOf(d.decide);
  for (const p of needs.params) {
    if (Object.hasOwn(rows, p.name)) return bad(`Parameter "${p.name}" of function "${needs.id}" (needs) is a rows parameter; needs reads the inputs only.`, ['needs']);
    const t = inputs.get(p.name);
    if (t !== norm(p.type)) return bad(`Parameter "${p.name}" of function "${needs.id}" (needs) is not an input of contract "${c.id}" of type ${norm(p.type)}.`, ['needs']);
  }
  if (needs.returns !== 'list<need>') return bad(`Function "${needs.id}" (needs) gives ${needs.returns || 'nothing'}; a derivation that loads from the store gives list<need>.`, ['needs']);
  for (const p of decide.params) {
    const rec = Object.hasOwn(rows, p.name) ? model.entities.get(rows[p.name]) : undefined;
    if (!rec) {
      if (inputs.get(p.name) !== norm(p.type)) return bad(`Parameter "${p.name}" of function "${decide.id}" (decide) is neither an input of contract "${c.id}" of type ${norm(p.type)} nor named in "rows".`, ['decide']);
      continue;
    }
    const m = /^list<(.+)>$/.exec(norm(p.type));
    const st = m ? model.entities.get(m[1]) : undefined;
    if (st?.kind !== 'type' || st.data.kind !== 'struct') return bad(`Rows parameter "${p.name}" of function "${decide.id}" is ${norm(p.type)}; it is list<S> for a struct S of fields of record "${rec.id}".`, ['decide']);
    const recFields = new Map(list(rec.data.fields).filter(isObj).map((x) => [x.name, fieldType(x)]));
    for (const sf of list(st.data.fields).filter(isObj)) {
      const want = recFields.get(sf.name);
      if (want === undefined) return bad(`Field "${sf.name}" of struct "${st.id}" (rows parameter "${p.name}") is not a field of record "${rec.id}".`, ['decide']);
      if (want !== fieldType(sf)) return bad(`Field "${sf.name}" of struct "${st.id}" is ${fieldType(sf)}, but field "${sf.name}" of record "${rec.id}" is ${want}.`, ['decide']);
    }
  }
  const decideErrs = h.fnErrors(decide, 'decide');
  const errBad = h.errorsFit(decideErrs, `Error variant of function "${decide.id}"`);
  if (errBad) return { code: 'derivation.signature', message: `${errBad}.`, at: ['decide'] };
  const needErrBad = d.needs === undefined ? undefined : h.errorsFit(h.fnErrors(needs, 'needs'), `Error variant of function "${needs.id}"`);
  if (needErrBad) return { code: 'derivation.signature', message: `${needErrBad}.`, at: ['needs'] };
  if (d.insufficient !== undefined) {
    const v = decideErrs.find((x) => x.name === d.insufficient);
    if (!v || v.type !== 'need') return { code: 'derivation.signature', message: `"insufficient" of contract "${c.id}" names "${d.insufficient}", which is not a variant of the errors of function "${decide.id}" carrying one need.`, at: ['insufficient'] };
  }
  if (d.kind === 'read') {
    h.returnsFit(decide, 'decide');
    return undefined;
  }
  const errors = new Set(list(c.data.errors).filter(isObj).map((e) => e.name));
  if (typeof d.conflict !== 'string' || !errors.has(d.conflict)) return bad(`"conflict" of contract "${c.id}" names ${JSON.stringify(d.conflict)}, which is not one of its errors: a store command's conflict is the contract error a commit conflict becomes.`, ['conflict']);
  const outs = list(c.data.outputs).filter(isObj);
  if (decide.returns === 'change-set') {
    if (outs.length) return bad(`Function "${decide.id}" (decide) gives a change-set, which holds no outputs, but contract "${c.id}" has outputs; give a struct with the change set at "changes" beside them.`, ['decide']);
    return undefined;
  }
  const st = model.entities.get(decide.returns);
  const fields = st?.kind === 'type' && st.data.kind === 'struct' ? list(st.data.fields).filter(isObj) : undefined;
  const changes = fields?.find((x) => x.name === 'changes');
  const wanted = new Map(outs.map((o) => [o.name, fieldType(o)]));
  const rest = (fields ?? []).filter((x) => x.name !== 'changes');
  if (!fields || !changes || fieldType(changes) !== 'change-set' || rest.length !== wanted.size || rest.some((x) => wanted.get(x.name) !== fieldType(x))) {
    return bad(`Function "${decide.id}" (decide) gives ${decide.returns || 'nothing'}; a command that commits generically gives a change-set, or a struct with "changes: change-set" and exactly the outputs of contract "${c.id}" (${outs.map((o) => `${o.name}: ${fieldType(o)}`).join(', ') || 'none'}).`, ['decide']);
  }
  return undefined;
}
