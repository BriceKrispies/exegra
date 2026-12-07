// Relational query terms over the records of a specification (docs/request-simulation.md, section 14): a term is
// checked against the records it names and lowered to the Lean terms of formal/Exegra/Req/Query.lean, which the
// request step evaluates. Each construct is one SQL clause, so a backend can compile the same term to SQL.
//
//   { from: "cart-line", as: "line",
//     join: [{ as: "product", along: "line.sku" }],          // the record line.sku refers to, on its key
//     where: [["line.cart", "=", { input: "cart" }]],        // a list is a conjunction; {and}, {or}, {not}, {isNull}
//     orderBy: ["product.price desc", "line.id"], limit: 10,
//     lock: "update",                                         // a locking read (docs/store-sql.md); no effect on rows
//     select: { sku: "line.sku" } | groupBy: { sku: "line.sku" }, aggregates: { n: "count", total: "sum line.price" } }

import { fnTypeOf } from './function.js';
import { decodeValue, isIntType, isNumberType, primName } from './function-value.js';
import { toCore } from './function-core.js';

/** @typedef {import('./types.js').Model} Model */

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);

/** A query term that does not check; `at` is its path inside the term. */
export class QueryError extends Error {
  /** @param {string} message @param {(string|number)[]} [at] */
  constructor(message, at = []) {
    super(message);
    this.at = at;
  }
}

const OPS = /** @type {Record<string, string>} */ ({ '=': 'eq', '!=': 'ne', '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge' });
const AGGS = ['count', 'sum', 'min', 'max'];
const KEYS = ['from', 'as', 'join', 'where', 'orderBy', 'limit', 'lock', 'select', 'groupBy', 'aggregates'];
/** The row locks a read may take (docs/store-sql.md): update (FOR UPDATE) and share (FOR SHARE). */
export const LOCKS = Object.freeze(['update', 'share']);

/** Whether values of two field types compare in the core: the same core type, or two integer types. */
function comparable(/** @type {any} */ tt, /** @type {any} */ a, /** @type {any} */ b) {
  if (isIntType(a) && isIntType(b)) return true;
  return JSON.stringify(tt.core(a)) === JSON.stringify(tt.core(b));
}

/** @param {any} t */
const orderable = (t) => primName(t) !== undefined || t.k === 'enum';

/**
 * Check a query term against the model and lower it to the Lean term.
 * @param {Model} model
 * @param {any} q the term as a specification writes it
 * @param {{tt: import('./function-core.js').TypeTable, inputs?: Map<string, {index: number, type: string}>, output?: boolean}} opts
 *   `inputs` the contract inputs a term may compare with; `output` whether it may select, group and aggregate
 * @returns {{query: any, sources: {alias: string, record: string}[], select?: any, columns?: {name: string, type: any}[]}}
 */
export function checkQuery(model, q, opts) {
  const { tt } = opts;
  if (!isObj(q)) throw new QueryError('A query term is an object {from, as?, join?, where?, orderBy?, limit?}.');
  for (const k of Object.keys(q)) if (!KEYS.includes(k)) throw new QueryError(`A query term takes no "${k}"; it takes ${KEYS.join(', ')}.`, [k]);
  const recordOf = (/** @type {any} */ id, /** @type {(string|number)[]} */ at) => {
    const r = typeof id === 'string' ? model.entities.get(id) : undefined;
    if (r?.kind !== 'record') throw new QueryError(`${JSON.stringify(id)} is not a record.`, at);
    return r;
  };
  /** @type {{alias: string, record: any}[]} */
  const sources = [];
  const addSource = (/** @type {any} */ alias, /** @type {any} */ rec, /** @type {(string|number)[]} */ at) => {
    if (typeof alias !== 'string' || !/^[a-z][a-z0-9-]*$/.test(alias)) throw new QueryError(`The alias ${JSON.stringify(alias)} is a lower-case name.`, at);
    if (sources.some((s) => s.alias === alias)) throw new QueryError(`The alias "${alias}" names two sources.`, at);
    sources.push({ alias, record: rec });
  };
  const from = recordOf(q.from, ['from']);
  addSource(q.as ?? q.from, from, ['as']);
  /** A column "alias.field": its source index, field and type. @param {any} ref @param {(string|number)[]} at */
  const column = (ref, at) => {
    const m = typeof ref === 'string' ? /^([a-z][a-z0-9-]*)\.([A-Za-z_][A-Za-z0-9_-]*)$/.exec(ref) : null;
    if (!m) throw new QueryError(`${JSON.stringify(ref)} is not a column: write source.field.`, at);
    const src = sources.findIndex((s) => s.alias === m[1]);
    if (src < 0) throw new QueryError(`"${m[1]}" is not a source of the query (${sources.map((s) => s.alias).join(', ')}).`, at);
    const f = list(sources[src].record.data.fields).find((x) => isObj(x) && x.name === m[2]);
    if (!f) throw new QueryError(`"${m[2]}" is not a field of record "${sources[src].record.id}".`, at);
    const type = fnTypeOf(model, f.type);
    if (!type) throw new QueryError(`The type of field "${m[2]}" of record "${sources[src].record.id}" (${f.type}) is not one the store holds.`, at);
    return { src, field: m[2], type, decl: f };
  };
  /** @type {any} */
  let query = ['scan', from.id];
  list(q.join).forEach((j, i) => {
    const at = ['join', i];
    if (!isObj(j)) throw new QueryError('A join is {as, along: "source.field"}.', at);
    const c = column(j.along, [...at, 'along']);
    const target = typeof c.decl.refersTo === 'string' ? model.entities.get(c.decl.refersTo) : undefined;
    if (target?.kind !== 'record') throw new QueryError(`Field "${c.field}" of record "${sources[c.src].record.id}" is not a reference to a record, so the query cannot join along it.`, [...at, 'along']);
    if (list(target.data.key).length !== 1) throw new QueryError(`Record "${target.id}" has a key of ${list(target.data.key).length} fields; a join follows a reference to a one-field key.`, [...at, 'along']);
    addSource(j.as ?? target.id, target, [...at, 'as']);
    query = ['join', query, c.src, c.field, target.id];
  });
  /** An operand beside the other side's type. @param {any} x @param {any} other @param {(string|number)[]} at */
  const operand = (x, other, at) => {
    if (typeof x === 'string') {
      const c = column(x, at);
      return { core: ['col', c.src, c.field], type: c.type };
    }
    if (isObj(x) && Object.hasOwn(x, 'input')) {
      const i = opts.inputs?.get(x.input);
      if (!i) throw new QueryError(opts.inputs ? `${JSON.stringify(x.input)} is not an input of the contract.` : 'This query has no inputs: give the value.', at);
      return { core: ['input', i.index], type: fnTypeOf(model, i.type) };
    }
    if (isObj(x) && Object.hasOwn(x, 'value')) {
      if (!other) throw new QueryError('A value is compared with a column or an input.', at);
      let v;
      try { v = decodeValue(other, x.value, 'the value'); } catch (e) { throw new QueryError(/** @type {Error} */ (e).message, at); }
      return { core: ['lit', tt.core(other), toCore(tt, other, v)], type: other };
    }
    throw new QueryError(`${JSON.stringify(x)} is not an operand: a column "source.field", {input: name} or {value: v}.`, at);
  };
  /** @param {any} c @param {(string|number)[]} at @returns {any} */
  const pred = (c, at) => {
    if (Array.isArray(c) && c.length === 3 && typeof c[1] === 'string') {
      const op = OPS[c[1]];
      if (!op) throw new QueryError(`"${c[1]}" is not a comparison: ${Object.keys(OPS).join(' ')}.`, [...at, 1]);
      const side = (/** @type {any} */ x) => (typeof x === 'string' || (isObj(x) && Object.hasOwn(x, 'input')));
      const a = side(c[0]) ? operand(c[0], undefined, [...at, 0]) : undefined;
      const b = operand(c[2], a?.type, [...at, 2]);
      const a2 = a ?? operand(c[0], b.type, [...at, 0]);
      if (!comparable(tt, a2.type, b.type)) throw new QueryError(`The two sides of the comparison have types that do not compare.`, at);
      if (op !== 'eq' && op !== 'ne' && !orderable(a2.type)) throw new QueryError('Only numbers, strings, booleans and enum values are ordered.', at);
      return ['cmp', op, a2.core, b.core];
    }
    if (Array.isArray(c)) return c.reduceRight((acc, x, i) => (acc === null ? pred(x, [...at, i]) : ['and', pred(x, [...at, i]), acc]), null) ?? ['all'];
    if (isObj(c) && Array.isArray(c.and)) return pred(c.and, [...at, 'and']);
    if (isObj(c) && Array.isArray(c.or)) {
      if (!c.or.length) throw new QueryError('"or" lists at least one condition.', [...at, 'or']);
      return c.or.map((x, i) => pred(x, [...at, 'or', i])).reduceRight((acc, x) => ['or', x, acc]);
    }
    if (isObj(c) && Object.hasOwn(c, 'not')) return ['not', pred(c.not, [...at, 'not'])];
    if (isObj(c) && Object.hasOwn(c, 'isNull')) { const k = column(c.isNull, [...at, 'isNull']); return ['isNull', k.src, k.field]; }
    throw new QueryError('A condition is [a, op, b], a list of conditions (all hold), {and}, {or}, {not} or {isNull: column}.', at);
  };
  if (q.where !== undefined) query = ['filter', query, pred(q.where, ['where'])];
  if (q.orderBy !== undefined) {
    query = ['order', query, list(q.orderBy).map((o, i) => {
      const m = typeof o === 'string' ? /^(\S+)(?:\s+(asc|desc))?$/.exec(o.trim()) : null;
      if (!m) throw new QueryError('An order key is "source.field", optionally followed by asc or desc.', ['orderBy', i]);
      const c = column(m[1], ['orderBy', i]);
      if (!orderable(c.type)) throw new QueryError('Only numbers, strings, booleans and enum values are ordered.', ['orderBy', i]);
      return [c.src, c.field, m[2] === 'desc'];
    })];
  }
  if (q.limit !== undefined) {
    if (!Number.isInteger(q.limit) || q.limit < 0) throw new QueryError('"limit" is a non-negative integer.', ['limit']);
    query = ['limit', query, q.limit];
  }
  // A lock changes which rows a concurrent transaction may touch, never which rows this one reads: the Lean term
  // has no lock, and the SQL lowering (src/core/store-sql.js) reads it from the term.
  if (q.lock !== undefined && !LOCKS.includes(q.lock)) throw new QueryError(`"lock" is ${LOCKS.join(' or ')}.`, ['lock']);
  const out = { query, sources: sources.map((s) => ({ alias: s.alias, record: s.record.id })) };
  const outputs = q.select !== undefined || q.groupBy !== undefined || q.aggregates !== undefined;
  if (!outputs) return out;
  if (!opts.output) throw new QueryError('A load gives the rows it reads: it states no select, groupBy or aggregates.', [q.select !== undefined ? 'select' : q.groupBy !== undefined ? 'groupBy' : 'aggregates']);
  if (q.select !== undefined && (q.groupBy !== undefined || q.aggregates !== undefined)) throw new QueryError('A query selects columns, or groups and aggregates, not both.', ['select']);
  if (q.lock !== undefined && q.select === undefined) throw new QueryError('A locking read locks rows it reads: it groups and aggregates nothing.', ['lock']);
  /** @type {{name: string, type: any}[]} */
  const columns = [];
  const named = (/** @type {any} */ m, /** @type {string} */ key) => {
    if (!isObj(m)) throw new QueryError(`"${key}" is an object from output names to columns.`, [key]);
    return Object.entries(m).map(([n, ref]) => {
      const c = column(ref, [key, n]);
      columns.push({ name: n, type: c.type });
      return [n, c.src, c.field];
    });
  };
  const cols = q.select !== undefined ? named(q.select, 'select') : [];
  const groupBy = q.groupBy !== undefined ? named(q.groupBy, 'groupBy') : [];
  const aggs = Object.entries(isObj(q.aggregates) ? q.aggregates : {}).map(([n, a]) => {
    const m = typeof a === 'string' ? /^(count|sum|min|max)(?:\s+(\S+))?$/.exec(a.trim()) : null;
    if (!m || (m[1] === 'count') !== (m[2] === undefined)) throw new QueryError(`An aggregate is "count" or "${AGGS.slice(1).join('|')} source.field".`, ['aggregates', n]);
    if (m[1] === 'count') { columns.push({ name: n, type: fnTypeOf(model, 'i64') }); return [n, ['count']]; }
    const c = column(m[2], ['aggregates', n]);
    if (m[1] === 'sum' && !isNumberType(c.type)) throw new QueryError('"sum" takes a number column.', ['aggregates', n]);
    if (m[1] !== 'sum' && !orderable(c.type)) throw new QueryError(`"${m[1]}" takes an ordered column.`, ['aggregates', n]);
    columns.push({ name: n, type: m[1] === 'sum' ? fnTypeOf(model, 'f64') : c.type });
    return [n, [m[1], c.src, c.field]];
  });
  return { ...out, select: { query, cols, groupBy, aggs }, columns };
}

/** A query term as one line of text, for the phase tree. @param {any} q */
export function queryText(q) {
  /** @param {any} x */
  const opnd = (x) => (typeof x === 'string' ? x : Object.hasOwn(x, 'input') ? `input ${x.input}` : JSON.stringify(x.value));
  /** @param {any} c @returns {string} */
  const cond = (c) => {
    if (Array.isArray(c) && c.length === 3 && typeof c[1] === 'string') return `${opnd(c[0])} ${c[1]} ${opnd(c[2])}`;
    if (Array.isArray(c)) return c.map(cond).join(' and ');
    if (Array.isArray(c.and)) return `(${c.and.map(cond).join(' and ')})`;
    if (Array.isArray(c.or)) return `(${c.or.map(cond).join(' or ')})`;
    if (Object.hasOwn(c, 'not')) return `not ${cond(c.not)}`;
    return `${c.isNull} is null`;
  };
  const parts = [`from ${q.from}${q.as && q.as !== q.from ? ` ${q.as}` : ''}`];
  for (const j of list(q.join)) parts.push(`join ${j.as ?? ''} on ${j.along}`.replace('join  on', 'join on'));
  if (q.where !== undefined) parts.push(`where ${cond(q.where)}`);
  if (q.orderBy !== undefined) parts.push(`order by ${list(q.orderBy).join(', ')}`);
  if (q.limit !== undefined) parts.push(`limit ${q.limit}`);
  if (q.lock !== undefined) parts.push(`for ${q.lock}`);
  return parts.join(' ');
}
