// The SQL a store operation sends (docs/store-sql.md): query terms (src/core/query-term.js), needs, the writes of a
// change set (insert, update, delete, upsert) and transaction control, lowered to the SQL text of SQLite and
// PostgreSQL with bound parameters. Each statement is lowered from the same terms the Lean request step evaluates
// (formal/Exegra/Req/Query.lean, Store.lean), so it returns the rows Exegra's own evaluation returns: the tenant
// scope, the contract's row access and the record's row policies are stated in the WHERE clause, as the load phase
// applies them, and the places where SQL's three-valued logic or its default orders would differ from the
// evaluation are written out (a negated comparison with a nullable side, NULLS FIRST on PostgreSQL, the declaration
// order of an enum). Pure and deterministic; the tests run the lowered SQL on node:sqlite and PostgreSQL
// (tests/core/store-sql.test.js, tools/store-sql-differential.js).

import { TypeTable } from './function-core.js';
import { fnTypeOf } from './function.js';
import { isIntType, isNumberType, primName } from './function-value.js';
import { columnName, tableName } from './relational-storage.js';
import { storeRecords } from './world-state.js';
import { checkQuery, QueryError } from './query-term.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {'sqlite'|'postgres'} Dialect */
/** @typedef {'text'|'int'|'num'|'bool'|'enum'} Kind */
/** @typedef {{field: string, name: string, kind: Kind, values?: string[], optional: boolean, refersTo: string|null}} Column */
/** @typedef {{record: string, name: string, tenant: boolean, columns: Column[], key: string[], unique: string[][], version: string|null, policies: {name: string, field: string, means: string, restrictive: boolean}[]}} Table */
/** @typedef {{value: string|number|bigint|boolean|null, kind: Kind}} Param */
/** @typedef {{sql: string, params: Param[]}} Lowered */
/** @typedef {{tenant: string|null, principal: string|null, tenantScoped: boolean, rowAccess: {record: string, field: string, means: string}[]}} ReadCtx */

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);

export const DIALECTS = Object.freeze(/** @type {Dialect[]} */ (['sqlite', 'postgres']));
/** The column that holds the tenant of a row of a per-tenant record (the request simulation keeps it beside the fields). */
export const TENANT_COLUMN = 'tenant';
export const ISOLATION_LEVELS = Object.freeze(['read-committed', 'repeatable-read', 'serializable']);

/** A statement that cannot be lowered: the term or write uses something with no SQL equivalent here. */
export class SqlError extends Error {}

// Words either dialect reserves or gives a meaning in a position an identifier takes: an identifier that is one of
// them, or is not a plain lower-case name, is quoted. Quoting more than needed is harmless.
const RESERVED = new Set(('abort action add after all alter always analyse analyze and any array as asc attach autoincrement before begin between both by '
  + 'cascade case cast check collate column commit conflict constraint create cross current current_date current_time current_timestamp current_user database default '
  + 'deferrable deferred delete desc detach distinct do drop each else end escape except exclude exclusive exists explain fetch filter first following for foreign '
  + 'from full generated glob grant group groups having if ignore immediate in index indexed initially inner insert instead intersect into is isnull join key '
  + 'last lateral leading left like limit localtime localtimestamp match materialized natural no not nothing notnull null nulls of offset on only or order others '
  + 'outer over partition placing plan pragma preceding primary query raise range recursive references regexp reindex release rename replace restrict returning '
  + 'right rollback row rows savepoint select session_user set some symmetric table temp temporary then ties to trailing transaction trigger true false unbounded union '
  + 'unique update user using vacuum values variadic view virtual when where window with without').split(' '));

/** An identifier as SQL text. @param {string} name */
export function ident(name) {
  return /^[a-z_][a-z0-9_]*$/.test(name) && !RESERVED.has(name) ? name : `"${name.replace(/"/g, '""')}"`;
}

/** The kind of a column of a field type, or undefined when the store does not hold it. @param {any} t */
function kindOf(t) {
  if (!t) return undefined;
  if (t.k === 'enum') return 'enum';
  const p = primName(t);
  if (p === 'string') return 'text';
  if (p === 'bool') return 'bool';
  if (t && isIntType(t)) return 'int';
  if (t && isNumberType(t)) return 'num';
  return undefined;
}

/**
 * The tables of a specification's store: one per record the request simulation holds, named as relational
 * storage names it (tableName, columnName), with a tenant column first when the record is held per tenant.
 * @param {Model} model @returns {{tables: Map<string, Table>}}
 */
export function storeSchema(model) {
  const { records } = storeRecords(model, new TypeTable());
  /** @type {Map<string, Table>} */
  const tables = new Map();
  for (const r of records) {
    const e = /** @type {any} */ (model.entities.get(r.id));
    /** @type {Column[]} */
    const columns = list(e.data.fields).filter(isObj).map((f) => {
      const t = /** @type {any} */ (fnTypeOf(model, f.type));
      const kind = kindOf(t);
      if (!kind) throw new SqlError(`field "${f.name}" of record "${r.id}" has a type (${f.type}) with no column kind`);
      return { field: f.name, name: columnName(model, f), kind, ...(kind === 'enum' ? { values: [...t.values] } : {}), optional: f.optional === true, refersTo: typeof f.refersTo === 'string' ? f.refersTo : null };
    });
    if (r.perTenant && columns.some((c) => c.name === TENANT_COLUMN)) throw new SqlError(`record "${r.id}" is held per tenant and has a column named "${TENANT_COLUMN}", the column the tenant is held in`);
    tables.set(r.id, { record: r.id, name: tableName(model, e), tenant: r.perTenant, columns, key: r.key, unique: r.unique, version: r.version, policies: r.policies });
  }
  return { tables };
}

/** @param {{tables: Map<string, Table>}} schema @param {string} record @returns {Table} */
function tableOf(schema, record) {
  const t = schema.tables.get(record);
  if (!t) throw new SqlError(`"${record}" is not a record of the store`);
  return t;
}
/** @param {Table} t @param {string} field @returns {Column} */
function columnOf(t, field) {
  const c = t.columns.find((x) => x.field === field);
  if (!c) throw new SqlError(`"${field}" is not a field of record "${t.record}"`);
  return c;
}

/** Bound parameters in the order they appear in the text: $1, $2 ... on PostgreSQL, ? on SQLite. */
class Params {
  /** @param {Dialect} dialect */
  constructor(dialect) { this.dialect = dialect; /** @type {Param[]} */ this.list = []; }
  /** @param {Param['value']} value @param {Kind} kind */
  add(value, kind) { this.list.push({ value, kind }); return this.dialect === 'postgres' ? `$${this.list.length}` : '?'; }
}

/** A rational text n or n/d as a decimal text when it has one, else the fraction. @param {string} q */
function ratDecimal(q) {
  const m = /^(-?\d+)\/(\d+)$/.exec(q);
  if (!m) return q;
  let n = BigInt(m[1]); const d = BigInt(m[2]);
  let d2 = d, scale = 0;
  while (d2 % 2n === 0n) { d2 /= 2n; scale++; }
  let s5 = 0;
  while (d2 % 5n === 0n) { d2 /= 5n; s5++; }
  if (d2 !== 1n) return String(Number(n) / Number(d));
  const digits = Math.max(scale, s5);
  n = n * 10n ** BigInt(digits) / d;
  const neg = n < 0n; const a = (neg ? -n : n).toString().padStart(digits + 1, '0');
  return `${neg ? '-' : ''}${a.slice(0, a.length - digits)}${digits ? `.${a.slice(a.length - digits)}` : ''}`;
}

/**
 * A value of a column kind from the store's core value (the step's JSON): optional values are null or [v], an
 * enum value is [index, []], a number of the core is a rational text. Gives the plain value a parameter binds.
 * @param {Column|{kind: Kind, values?: string[]}} col @param {any} v @returns {Param['value']}
 */
export function plainOfCore(col, v) {
  if (v === null || v === undefined) return null;
  if (Array.isArray(v) && v.length === 1) return plainOfCore(col, v[0]);
  if (col.kind === 'enum') return Array.isArray(v) ? /** @type {string[]} */ (col.values)[v[0]] ?? null : String(v);
  if (col.kind === 'num') return typeof v === 'string' ? ratDecimal(v) : v;
  return v;
}

/** The plain value of a change-set cell ({Text}, {Int}, {Num}, {Bool} or Absent). @param {any} c @returns {Param['value']} */
export function plainOfCell(c) {
  if (c === 'Absent' || c === null || c === undefined) return null;
  if ('Text' in c) return c.Text;
  if ('Int' in c) return c.Int;
  if ('Num' in c) return ratDecimal(String(c.Num));
  if ('Bool' in c) return c.Bool;
  return null;
}

/** A value as an SQL literal. @param {Param['value']} v @param {Kind} kind */
export function literal(v, kind) {
  if (v === null) return 'NULL';
  if (typeof v === 'boolean' || kind === 'bool') return v === true || v === 1 || v === 'true' ? 'TRUE' : 'FALSE';
  if (kind === 'int' || kind === 'num') return String(v);
  return `'${String(v).replace(/'/g, "''")}'`;
}

/** The SQL type of a column kind. @param {Kind} kind @param {Dialect} dialect */
function sqlType(kind, dialect) {
  if (dialect === 'postgres') return { text: 'text COLLATE "C"', enum: 'text COLLATE "C"', int: 'bigint', num: 'numeric', bool: 'boolean' }[kind];
  return { text: 'TEXT', enum: 'TEXT', int: 'INTEGER', num: 'NUMERIC', bool: 'INTEGER' }[kind];
}

/**
 * The tables of the store as CREATE TABLE statements, for a scratch database the differential check and the
 * capture run seed (a system's own migrations create its real tables). Keys and unique sets are per tenant for a
 * per-tenant record; a reference to a record with a one-field key is a foreign key checked at commit (DEFERRABLE
 * INITIALLY DEFERRED), as the generic commit checks references on the whole change set.
 * @param {{tables: Map<string, Table>}} schema @param {Dialect} dialect @returns {string[]}
 */
export function createTables(schema, dialect) {
  return [...schema.tables.values()].map((t) => {
    const pre = t.tenant ? [TENANT_COLUMN] : [];
    const cols = [...(t.tenant ? [`${ident(TENANT_COLUMN)} ${sqlType('text', dialect)} NOT NULL`] : []),
      ...t.columns.map((c) => `${ident(c.name)} ${sqlType(c.kind, dialect)}${c.optional ? '' : ' NOT NULL'}`)];
    const names = (/** @type {string[]} */ fs) => [...pre, ...fs.map((f) => columnOf(t, f).name)].map(ident).join(', ');
    cols.push(`PRIMARY KEY (${names(t.key)})`);
    for (const u of t.unique) cols.push(`UNIQUE (${names(u)})`);
    for (const c of t.columns) {
      const target = c.refersTo ? schema.tables.get(c.refersTo) : undefined;
      if (!target || target.key.length !== 1 || (!t.tenant && target.tenant)) continue;
      const both = t.tenant && target.tenant;
      cols.push(`FOREIGN KEY (${[...(both ? [TENANT_COLUMN] : []), c.name].map(ident).join(', ')}) REFERENCES ${ident(target.name)} (${[...(both ? [TENANT_COLUMN] : []), columnOf(target, target.key[0]).name].map(ident).join(', ')}) DEFERRABLE INITIALLY DEFERRED`);
    }
    return `CREATE TABLE ${ident(t.name)} (${cols.join(', ')})`;
  });
}

/**
 * The visibility of a source as SQL conditions: the tenant scope, the contract's row access for its record and the
 * record's row policies (some permissive policy and every restrictive one), as Exegra.Req.visible applies them.
 * @param {Table} t @param {string} q the source's qualifier @param {ReadCtx} ctx @param {Params} p @returns {string[]}
 */
function visibility(t, q, ctx, p) {
  /** @param {string} field @param {string} means */
  const holds = (field, means) => `${q}.${ident(columnOf(t, field).name)} = ${p.add(means === 'tenant' ? ctx.tenant : ctx.principal, 'text')}`;
  const out = [];
  if (t.tenant && ctx.tenantScoped) out.push(`${q}.${ident(TENANT_COLUMN)} = ${p.add(ctx.tenant, 'text')}`);
  for (const e of ctx.rowAccess.filter((x) => x.record === t.record)) out.push(holds(e.field, e.means));
  if (t.policies.length) {
    const perm = t.policies.filter((x) => !x.restrictive).map((x) => holds(x.field, x.means));
    out.push(perm.length === 0 ? 'FALSE' : perm.length === 1 ? perm[0] : `(${perm.join(' OR ')})`);
    for (const x of t.policies.filter((y) => y.restrictive)) out.push(holds(x.field, x.means));
  }
  return out;
}

const OPS = /** @type {Record<string, string>} */ ({ '=': '=', '!=': '<>', '<': '<', '<=': '<=', '>': '>', '>=': '>=' });

/** The declaration order of an enum value, for an order or a range comparison. @param {string} expr @param {string[]} values */
const enumOrdinal = (expr, values) => `CASE ${expr} ${values.map((v, i) => `WHEN ${literal(v, 'text')} THEN ${i}`).join(' ')} END`;

/**
 * Lower a query term. Inputs are bound parameters (each occurrence its own), literals of the term are written in
 * the text, the tenant and principal of the visibility tests are bound. A load (no output) selects every column of
 * every source, source by source; a term with output selects its named columns, or its groups and aggregates.
 * @param {Model} model @param {{tables: Map<string, Table>}} schema @param {any} term the term as the specification writes it
 * @param {{dialect: Dialect, ctx: ReadCtx, inputs?: Map<string, {value: any, type: string, optional?: boolean}>, output?: boolean}} opts
 *   `inputs` the contract's inputs with the request's values (plain values)
 * @returns {Lowered & {columns: {name: string, source: number, field: string|null}[], sources: {alias: string, record: string}[]}}
 */
export function lowerQuery(model, schema, term, opts) {
  const { dialect, ctx } = opts;
  const tt = new TypeTable();
  const inputTypes = opts.inputs ? new Map([...opts.inputs].map(([n, i], k) => [n, { index: k, type: i.optional ? `option<${i.type}>` : i.type }])) : undefined;
  let checked;
  try { checked = checkQuery(model, term, { tt, inputs: inputTypes, output: opts.output === true }); } catch (e) {
    if (e instanceof QueryError) throw new SqlError(`the query term does not check: ${e.message}`);
    throw e;
  }
  const p = new Params(dialect);
  const sources = checked.sources.map((s) => ({ ...s, table: tableOf(schema, s.record), q: ident(s.alias.replace(/-/g, '_')) }));
  const byAlias = new Map(sources.map((s, i) => [s.alias, i]));
  /** A column reference: its SQL, column and source. @param {string} ref */
  const col = (ref) => {
    const [alias, field] = ref.split('.');
    const i = /** @type {number} */ (byAlias.get(alias));
    const c = columnOf(sources[i].table, field);
    return { sql: `${sources[i].q}.${ident(c.name)}`, c, src: i };
  };
  /** @param {any} x @param {{kind: Kind, values?: string[]}|undefined} other @returns {{sql: string, kind: Kind, values?: string[], nullable: boolean}} */
  const operand = (x, other) => {
    if (typeof x === 'string') { const k = col(x); return { sql: k.sql, kind: k.c.kind, values: k.c.values, nullable: k.c.optional }; }
    if (isObj(x) && Object.hasOwn(x, 'input')) {
      const i = /** @type {any} */ (opts.inputs?.get(x.input));
      const t = /** @type {any} */ (fnTypeOf(model, i.type));
      const kind = /** @type {Kind} */ (kindOf(t) ?? 'text');
      return { sql: p.add(i.value ?? null, kind), kind, values: t?.values, nullable: i.optional === true || i.value === null || i.value === undefined };
    }
    const kind = other?.kind ?? 'text';
    return { sql: literal(x.value, kind), kind, values: other?.values, nullable: false };
  };
  /** @param {any} c @param {boolean} negated @returns {string} */
  const pred = (c, negated) => {
    if (Array.isArray(c) && c.length === 3 && typeof c[1] === 'string') {
      const side = (/** @type {any} */ x) => typeof x === 'string' || (isObj(x) && Object.hasOwn(x, 'input'));
      // Operands are rendered in text order, so parameters are numbered as they appear.
      let a, b;
      if (side(c[0])) { a = operand(c[0], undefined); b = operand(c[2], a); } else {
        const probe = side(c[2]) ? (typeof c[2] === 'string' ? col(c[2]).c : undefined) : undefined;
        a = operand(c[0], probe ?? { kind: 'text' }); b = operand(c[2], a);
      }
      const ranged = c[1] !== '=' && c[1] !== '!=';
      const enumOrder = ranged && (a.kind === 'enum' || b.kind === 'enum');
      const vals = a.values ?? b.values ?? [];
      const l = enumOrder ? enumOrdinal(a.sql, vals) : a.sql, r = enumOrder ? enumOrdinal(b.sql, vals) : b.sql;
      const text = `${l} ${OPS[c[1]]} ${r}`;
      // A comparison with an absent value is false in Exegra; in SQL it is unknown, which NOT keeps unknown.
      return negated && (a.nullable || b.nullable) ? `(${text}) IS TRUE` : text;
    }
    if (Array.isArray(c)) return c.length ? c.map((x) => pred(x, negated)).map((x) => (c.length > 1 ? wrap(x) : x)).join(' AND ') : 'TRUE';
    if (Array.isArray(c.and)) return pred(c.and, negated);
    if (Array.isArray(c.or)) return c.or.map((x) => wrap(pred(x, negated))).join(' OR ');
    if (Object.hasOwn(c, 'not')) return `NOT (${pred(c.not, !negated)})`;
    return `${col(c.isNull).sql} IS NULL`;
  };
  const wrap = (/** @type {string} */ s) => (/ (AND|OR) /.test(s) && !/^\(.*\)$/.test(s) ? `(${s})` : s);

  // FROM, joins (each with the joined source's visibility), WHERE (the term's filter, then the scanned source's visibility).
  const fromSql = () => {
    let s = `FROM ${ident(sources[0].table.name)}${sources[0].q !== ident(sources[0].table.name) ? ` AS ${sources[0].q}` : ''}`;
    list(term.join).forEach((j, k) => {
      const tgt = sources[k + 1];
      const along = col(j.along);
      const keyCol = columnOf(tgt.table, tgt.table.key[0]);
      const on = [`${tgt.q}.${ident(keyCol.name)} = ${along.sql}`, ...visibility(tgt.table, tgt.q, ctx, p)];
      s += ` JOIN ${ident(tgt.table.name)}${tgt.q !== ident(tgt.table.name) ? ` AS ${tgt.q}` : ''} ON ${on.join(' AND ')}`;
    });
    const where = [...(term.where !== undefined ? [pred(term.where, false)] : []), ...visibility(sources[0].table, sources[0].q, ctx, p)].filter((x) => x !== 'TRUE');
    if (where.length) s += ` WHERE ${where.map((x) => (where.length > 1 ? wrap(x) : x)).join(' AND ')}`;
    return s;
  };
  const orderKeys = list(term.orderBy).map((o) => {
    const m = /^(\S+)(?:\s+(asc|desc))?$/.exec(String(o).trim());
    const k = col(/** @type {any} */ (m)[1]);
    return { ...k, desc: m?.[2] === 'desc' };
  });
  /** @param {(k: any) => string} expr */
  const orderSql = (expr) => (orderKeys.length ? ` ORDER BY ${orderKeys.map((k) => {
    const e = k.c.kind === 'enum' ? enumOrdinal(expr(k), /** @type {string[]} */ (k.c.values)) : expr(k);
    // Exegra orders an absent value first, ascending: SQLite does too, PostgreSQL puts NULLs last unless told.
    const nulls = dialect === 'postgres' && k.c.optional ? (k.desc ? ' NULLS LAST' : ' NULLS FIRST') : '';
    return `${e}${k.desc ? ' DESC' : ''}${nulls}`;
  }).join(', ')}` : '');
  const limitSql = () => (term.limit !== undefined ? ` LIMIT ${term.limit}` : '');
  const lockSql = () => (term.lock !== undefined && dialect === 'postgres' ? ` FOR ${term.lock === 'share' ? 'SHARE' : 'UPDATE'}` : '');

  const grouped = term.groupBy !== undefined || term.aggregates !== undefined;
  /** @type {{name: string, source: number, field: string|null}[]} */
  const columns = [];
  let sql;
  if (!opts.output || (term.select === undefined && !grouped)) {
    const sel = [];
    sources.forEach((s, i) => { for (const c of s.table.columns) { sel.push(`${s.q}.${ident(c.name)}`); columns.push({ name: `${s.alias}.${c.field}`, source: i, field: c.field }); } });
    sql = `SELECT ${sel.join(', ')} `;
    sql += fromSql() + orderSql((k) => k.sql) + limitSql() + lockSql();
  } else if (term.select !== undefined) {
    const sel = Object.entries(term.select).map(([n, ref]) => { const k = col(/** @type {string} */ (ref)); columns.push({ name: n, source: k.src, field: k.c.field }); return `${k.sql} AS ${ident(n)}`; });
    sql = `SELECT ${sel.join(', ')} ` + fromSql() + orderSql((k) => k.sql) + limitSql() + lockSql();
  } else {
    // Groups and aggregates are over the tuples the term gives: with a limit, the tuples are limited first, so the
    // ordered and limited rows are a derived table the groups are taken from.
    const groups = Object.entries(isObj(term.groupBy) ? term.groupBy : {}).map(([n, ref]) => ({ n, k: col(/** @type {string} */ (ref)) }));
    const aggs = Object.entries(isObj(term.aggregates) ? term.aggregates : {}).map(([n, a]) => {
      const m = /** @type {RegExpExecArray} */ (/^(count|sum|min|max)(?:\s+(\S+))?$/.exec(String(a).trim()));
      const k = m[2] ? col(m[2]) : null;
      if (k && k.c.kind === 'enum' && (m[1] === 'min' || m[1] === 'max')) throw new SqlError(`"${m[1]}" of the enum column ${m[2]} has no SQL text here: SQL orders the stored text, Exegra the declaration order`);
      return { n, fn: m[1], k };
    });
    const derived = term.limit !== undefined;
    const inner = new Map();
    /** @param {any} k */
    const ref = (k) => {
      if (!derived) return k.sql;
      if (!inner.has(k.sql)) inner.set(k.sql, `c${inner.size}`);
      return `q.${inner.get(k.sql)}`;
    };
    const sel = [
      ...groups.map((g) => { columns.push({ name: g.n, source: g.k.src, field: g.k.c.field }); return `${ref(g.k)} AS ${ident(g.n)}`; }),
      ...aggs.map((a) => {
        columns.push({ name: a.n, source: a.k ? a.k.src : -1, field: null });
        const e = a.fn === 'count' ? 'COUNT(*)' : a.fn === 'sum' ? `COALESCE(SUM(${ref(a.k)}), 0)` : `${a.fn.toUpperCase()}(${ref(a.k)})`;
        return `${e} AS ${ident(a.n)}`;
      }),
    ];
    const groupSql = groups.length ? ` GROUP BY ${groups.map((g) => ref(g.k)).join(', ')}` : '';
    // The groups come in the order of their first tuple; SQL states an order only when it is an order of the group
    // columns themselves, so only then is it written (otherwise the order of the groups is the engine's).
    const groupCols = new Set(groups.map((g) => g.k.sql));
    const outerOrder = groups.length && orderKeys.length && orderKeys.every((k) => groupCols.has(k.sql)) ? orderSql((k) => ref(k)) : '';
    if (derived) {
      const head = `SELECT ${sel.join(', ')} FROM (`;
      const innerSel = [...inner.entries()].map(([s, a]) => `${s} AS ${a}`);
      sql = `${head}SELECT ${innerSel.length ? innerSel.join(', ') : '1 AS c'} ${fromSql()}${orderSql((k) => k.sql)}${limitSql()}) AS q${groupSql}${outerOrder}`;
    } else sql = `SELECT ${sel.join(', ')} ${fromSql()}${groupSql}${outerOrder}`;
  }
  // Parameters were added while the text was built left to right, except the derived table's select list, which
  // binds none.
  return { sql: sql.replace(/ {2,}/g, ' '), params: p.list, columns, sources: checked.sources };
}

/**
 * Lower a need: the rows of a record whose field has a value, read through the same visibility as a query.
 * @param {{tables: Map<string, Table>}} schema @param {{record: string, field: string, value: any}} need value a change-set cell
 * @param {{dialect: Dialect, ctx: ReadCtx}} opts @returns {Lowered}
 */
export function lowerNeed(schema, need, opts) {
  const t = tableOf(schema, need.record);
  const p = new Params(opts.dialect);
  const q = ident(t.name);
  const c = columnOf(t, need.field);
  const where = [`${q}.${ident(c.name)} = ${p.add(plainOfCell(need.value), c.kind)}`, ...visibility(t, q, opts.ctx, p)];
  return { sql: `SELECT ${t.columns.map((x) => `${q}.${ident(x.name)}`).join(', ')} FROM ${q} WHERE ${where.join(' AND ')}`, params: p.list };
}

/** The key condition of a write, the tenant first for a per-tenant record. @param {Table} t @param {any[]} key @param {string|null} tenant @param {Params} p */
function keyWhere(t, key, tenant, p) {
  const parts = t.tenant ? [`${ident(TENANT_COLUMN)} = ${p.add(tenant, 'text')}`] : [];
  for (const k of t.key) {
    const cell = list(key).find(([n]) => n === k);
    const c = columnOf(t, k);
    parts.push(`${ident(c.name)} = ${p.add(cell ? plainOfCell(cell[1]) : null, c.kind)}`);
  }
  return parts;
}

/**
 * Lower one write of a change set (the shape of the step's JSON: {op, record, row|key, set, version}) made in a
 * tenant. An insert names the given fields in the record's field order and the version field (1) when not given;
 * an update sets the fields and bumps the version, checking it when the write states one; an upsert is an insert
 * with a conflict clause on the key that sets the fields and bumps the version.
 * @param {{tables: Map<string, Table>}} schema @param {any} w @param {string|null} tenant @param {Dialect} dialect @returns {Lowered}
 */
export function lowerWrite(schema, w, tenant, dialect) {
  const t = tableOf(schema, w.record);
  const p = new Params(dialect);
  const q = ident(t.name);
  const insertPart = () => {
    const cols = t.tenant ? [ident(TENANT_COLUMN)] : [];
    const vals = t.tenant ? [p.add(tenant, 'text')] : [];
    for (const c of t.columns) {
      const cell = list(w.row).find(([n]) => n === c.field);
      if (cell) { cols.push(ident(c.name)); vals.push(p.add(plainOfCell(cell[1]), c.kind)); } else if (t.version === c.field) { cols.push(ident(c.name)); vals.push('1'); }
    }
    return `INSERT INTO ${q} (${cols.join(', ')}) VALUES (${vals.join(', ')})`;
  };
  /** @param {string} qualifier */
  const setPart = (qualifier) => {
    const sets = list(w.set).map(([n, cell]) => { const c = columnOf(t, n); return `${ident(c.name)} = ${p.add(plainOfCell(cell), c.kind)}`; });
    if (t.version) { const v = ident(columnOf(t, t.version).name); sets.push(`${v} = ${qualifier}${v} + 1`); }
    return sets;
  };
  if (w.op === 'insert') return { sql: insertPart(), params: p.list };
  if (w.op === 'update') {
    const sets = setPart('');
    const where = keyWhere(t, w.key, tenant, p);
    if (w.version !== null && w.version !== undefined && t.version) where.push(`${ident(columnOf(t, t.version).name)} = ${p.add(w.version, 'int')}`);
    return { sql: `UPDATE ${q} SET ${sets.join(', ')} WHERE ${where.join(' AND ')}`, params: p.list };
  }
  if (w.op === 'delete') return { sql: `DELETE FROM ${q} WHERE ${keyWhere(t, w.key, tenant, p).join(' AND ')}`, params: p.list };
  if (w.op === 'upsert') {
    const ins = insertPart();
    const target = [...(t.tenant ? [TENANT_COLUMN] : []), ...t.key.map((k) => columnOf(t, k).name)].map(ident).join(', ');
    const sets = setPart(`${q}.`);
    return { sql: `${ins} ON CONFLICT (${target}) DO ${sets.length ? `UPDATE SET ${sets.join(', ')}` : 'NOTHING'}`, params: p.list };
  }
  throw new SqlError(`a write of kind ${JSON.stringify(w.op)} has no SQL here`);
}

/**
 * Transaction control. PostgreSQL begins at the stated isolation level (its default, read committed, is a plain
 * BEGIN). SQLite runs every transaction serializably and has no isolation level to state: a transaction that writes
 * or takes a lock begins IMMEDIATE, taking the database's write lock at BEGIN as the library's writer model does
 * (sqlite__begin-write), and one that only reads begins DEFERRED, its snapshot taken at its first read.
 * @param {{kind: 'begin'|'commit'|'rollback', isolation?: string|null, writes?: boolean}} s @param {Dialect} dialect @returns {Lowered}
 */
export function lowerControl(s, dialect) {
  if (s.kind === 'commit') return { sql: 'COMMIT', params: [] };
  if (s.kind === 'rollback') return { sql: 'ROLLBACK', params: [] };
  if (dialect === 'sqlite') return { sql: s.writes ? 'BEGIN IMMEDIATE' : 'BEGIN', params: [] };
  return { sql: s.isolation ? `BEGIN ISOLATION LEVEL ${s.isolation.replace('-', ' ').toUpperCase()}` : 'BEGIN', params: [] };
}

/**
 * A lowered statement with its parameters written in: the text a trace shows with the values expanded, and the
 * text a simple-protocol client would send.
 * @param {Lowered} l @param {Dialect} dialect
 */
export function expandedSql(l, dialect) {
  let i = 0;
  if (dialect === 'postgres') return l.sql.replace(/\$(\d+)/g, (_, n) => { const x = l.params[Number(n) - 1]; return literal(x.value, x.kind); });
  return l.sql.replace(/\?/g, () => { const x = l.params[i++]; return sqliteLiteral(x); });
}

/** A parameter as SQLite's sqlite3_expanded_sql writes it: booleans are the integers they are bound as. @param {Param} x */
export function sqliteLiteral(x) {
  if (x.value === null) return 'NULL';
  if (x.kind === 'bool') return x.value === true || x.value === 'true' ? '1' : '0';
  if (x.kind === 'int') return String(x.value);
  if (x.kind === 'num') return String(x.value);
  return `'${String(x.value).replace(/'/g, "''")}'`;
}

/** A parameter as its driver binds it: node:sqlite takes integers as BigInt and booleans as 0 or 1; PostgreSQL text. @param {Param} x @param {Dialect} dialect */
export function bindValue(x, dialect) {
  if (x.value === null) return null;
  if (dialect === 'sqlite') {
    if (x.kind === 'bool') return x.value === true || x.value === 'true' ? 1n : 0n;
    if (x.kind === 'int') return BigInt(/** @type {any} */ (x.value));
    if (x.kind === 'num') return Number(x.value);
    return String(x.value);
  }
  if (x.kind === 'bool') return x.value === true || x.value === 'true' ? 'true' : 'false';
  return String(x.value);
}

/** The parameters of a statement as one line: $1 = 'x', $2 = 5 (PostgreSQL) or 1: 'x', 2: 5 (SQLite). @param {Lowered} l @param {Dialect} dialect */
export function paramsText(l, dialect) {
  return l.params.map((x, i) => `${dialect === 'postgres' ? `$${i + 1} =` : `?${i + 1} =`} ${dialect === 'sqlite' ? sqliteLiteral(x) : literal(x.value, x.kind)}`).join(', ');
}
