// Relational schema snapshots and HTTP route tables derived from stored Spec IR modules (docs/spec-ir.md,
// section 8.4), and the migration intent between two snapshots. Reads struct.data, struct.query and
// struct.http ops only, so it serves every plugin that lifts a schema or router to them.

import { createHash } from 'node:crypto';
import { decodeIr, isCompactIr } from './ir-compact.js';

/** Modules as stored may be compact documents; the derivations walk decoded modules. @param {any[]} modules */
const decoded = (modules) => modules.map((m) => (isCompactIr(m) ? decodeIr(m) : m));

/**
 * @typedef {{op: string, args?: any[], attrs?: Record<string, any>, regions?: any[]}} Op
 * @typedef {Record<string, string>} Names uid -> spelled name (from the spelling layer)
 */

const isObj = (/** @type {any} */ x) => x !== null && typeof x === 'object' && !Array.isArray(x);
const isOp = (/** @type {any} */ x) => isObj(x) && typeof x.op === 'string';

/** JSON with keys sorted at every level. @param {any} v @returns {any} */
const sorted = (v) => (Array.isArray(v) ? v.map(sorted) : isObj(v) ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, sorted(v[k])])) : v);

/** An index over modules: decls by uid, and the module that declares each. @param {any[]} modules */
function indexModules(modules) {
  /** @type {Map<string, {decl: any, module: any}>} */
  const decls = new Map();
  for (const m of modules) for (const d of m.decls ?? []) if (typeof d.uid === 'string') decls.set(d.uid, { decl: d, module: m });
  return decls;
}

/** The term a closure returns: a single `eff.return` body, or the region's last statement. @param {any} clo */
function closureResult(clo) {
  const body = clo?.regions?.[0]?.body ?? [];
  const last = body[body.length - 1];
  return isOp(last) && last.op === 'eff.return' ? last.args?.[0] : last;
}

/** Unwrap ops that only change the static type of a value. @param {any} t */
function plain(t) {
  while (isOp(t) && ['core.assume', 'eff.widen', 'core.id'].includes(t.op) && t.args?.length === 1) t = t.args[0];
  return t;
}

/** The namespace name a term refers to. @param {Map<string, {decl: any, module: any}>} decls @param {any} t @returns {string | undefined} */
function namespaceName(decls, t) {
  t = plain(t);
  // `schema.table` as a value (`schema.table.withRLS(...)`) is a record over the namespace alone
  if (isOp(t) && t.op === 'struct.data.record' && t.attrs?.table === undefined) return namespaceName(decls, t.args?.[0]);
  const d = isObj(t) && typeof t.ref === 'string' ? decls.get(t.ref)?.decl : undefined;
  const v = d?.kind === 'const' ? plain(d.value) : undefined;
  return isOp(v) && v.op === 'struct.data.namespace' ? v.attrs?.name : undefined;
}

/**
 * A literal value from a term: literals, lists and records (keys by their spelled names), refs to constant
 * declarations, followed across modules. Anything else is undefined.
 * @param {any} t @param {Map<string, {decl: any, module: any}>} decls @param {Names} names @param {number} [depth]
 * @returns {any}
 */
export function literalOf(t, decls, names, depth = 0) {
  t = plain(t);
  if (depth > 20 || t === undefined) return undefined;
  if (isObj(t) && 'lit' in t) return t.lit;
  if (isObj(t) && typeof t.ref === 'string') {
    const d = decls.get(t.ref)?.decl;
    return d?.kind === 'const' ? literalOf(d.value, decls, names, depth + 1) : undefined;
  }
  if (!isOp(t)) return undefined;
  if (t.op === 'core.list') {
    const out = (t.args ?? []).map((/** @type {any} */ a) => literalOf(a, decls, names, depth + 1));
    return out.every((x) => x !== undefined) ? out : undefined;
  }
  if (t.op === 'core.record') {
    const fields = t.attrs?.fields ?? [];
    /** @type {Record<string, any>} */
    const out = {};
    for (const [i, f] of fields.entries()) {
      const v = literalOf(t.args?.[i], decls, names, depth + 1);
      out[names[f] ?? f] = v === undefined ? { term: termText(t.args?.[i], names) } : v;
    }
    return out;
  }
  return undefined;
}

/** A short text for a term that is not a literal: raw SQL with its holes, a ref's name, or the op. @param {any} t @param {Names} names @param {(t: any) => string|undefined} [hole] */
export function termText(t, names, hole) {
  t = plain(t);
  const h = hole?.(t);
  if (h !== undefined) return h;
  if (isObj(t) && 'lit' in t) return JSON.stringify(t.lit);
  if (isObj(t) && typeof t.ref === 'string') return names[t.ref] ?? t.ref;
  if (!isOp(t)) return '?';
  if (t.op === 'cap.persist.rel.raw-fragment' && Array.isArray(t.attrs?.parts)) {
    const parts = t.attrs.parts;
    return parts.map((/** @type {string} */ p, /** @type {number} */ i) => (i < parts.length - 1 ? p + sqlHole(t.args?.[i], names, hole) : p)).join('');
  }
  if (t.op === 'core.get' && typeof t.attrs?.field === 'string') return `${termText(t.args?.[0], names, hole)}.${names[t.attrs.field] ?? t.attrs.field}`;
  return `(${t.op}${(t.args ?? []).map((/** @type {any} */ a) => ` ${termText(a, names, hole)}`).join('')})`;
}

/** @param {any} a @param {Names} names @param {(t: any) => string|undefined} [hole] */
function sqlHole(a, names, hole) {
  const t = plain(a);
  if (isObj(t) && 'lit' in t) return typeof t.lit === 'string' ? `'${t.lit.replaceAll("'", "''")}'` : String(t.lit);
  return termText(t, names, hole);
}

/**
 * The relational schema the modules declare: namespaces, enums and tables with columns, keys, references,
 * indexes, checks, unique constraints and policies. `names` maps uids to spelled names (record keys of option
 * objects, the field names of a table); without it keys stay uids.
 * @param {any[]} modules @param {{names?: Names}} [opts]
 */
export function schemaSnapshot(modules, opts = {}) {
  modules = decoded(modules);
  const names = opts.names ?? {};
  const decls = indexModules(modules);
  /** @type {Record<string, any>} */
  const tables = {};
  /** @type {Record<string, any>} */
  const enums = {};
  /** @type {Set<string>} */
  const namespaces = new Set();
  /** @type {Array<{where: string, what: string}>} */
  const unresolved = [];
  /** @type {Map<string, any>} */
  const memo = new Map();

  /** The namespace a term names: a ref to a namespace declaration. @param {any} t */
  const namespaceOf = (t) => namespaceName(decls, t);

  /** A declaration's value as an enum: {namespace, name, values}. @param {string} uid */
  const enumOf = (uid) => {
    const d = decls.get(uid)?.decl;
    const v = d?.kind === 'const' ? plain(d.value) : undefined;
    if (!isOp(v) || v.op !== 'struct.data.enum') return undefined;
    const withNs = v.args?.length === 2;
    const values = literalOf(withNs ? v.args[1] : v.args?.[0], decls, names);
    return { namespace: (withNs ? namespaceOf(v.args[0]) : undefined) ?? 'public', name: v.attrs?.name, values: Array.isArray(values) ? values : undefined };
  };

  /** A table declaration (by decl uid): its record op, namespace, field uids and column terms. @param {string} uid */
  const recordOf = (uid) => {
    if (memo.has(uid)) return memo.get(uid);
    const d = decls.get(uid)?.decl;
    let v = d?.kind === 'const' ? plain(d.value) : undefined;
    let r;
    if (isOp(v) && v.op === 'struct.data.record') {
      const nsArg = v.args?.length && !(isOp(plain(v.args[0])) && plain(v.args[0]).op === 'core.record') ? v.args[0] : undefined;
      const rest = nsArg ? v.args.slice(1) : v.args ?? [];
      const cols = plain(rest[0]);
      r = { op: v, decl: d, module: decls.get(uid)?.module, namespace: (nsArg ? namespaceOf(nsArg) : undefined) ?? 'public', table: v.attrs?.table,
        fields: isOp(cols) && cols.op === 'core.record' ? cols.attrs?.fields ?? [] : [], columns: isOp(cols) && cols.op === 'core.record' ? cols.args ?? [] : [], extras: rest[1] };
    }
    memo.set(uid, r);
    return r;
  };

  /** The table and column a field of a table declaration names. @param {string} tableUid @param {string} field */
  const columnRef = (tableUid, field) => {
    const r = recordOf(tableUid);
    if (!r) return undefined;
    const i = r.fields.indexOf(field);
    const c = i >= 0 ? columnOf(r.columns[i], `${r.table}.${names[field] ?? field}`) : undefined;
    return c ? { table: `${r.namespace}.${r.table}`, column: c.name } : undefined;
  };

  /**
   * One column: the field op at the bottom of a chain of modifiers, each wrapping the column it extends.
   * @param {any} t @param {string} where @returns {any}
   */
  const columnOf = (t, where) => {
    t = plain(t);
    if (!isOp(t)) { unresolved.push({ where, what: 'column is not an op' }); return undefined; }
    const inner = () => columnOf(t.args?.[0], where);
    switch (t.op) {
      case 'struct.data.field': {
        const params = literalOf(t.args?.[0], decls, names);
        return { name: t.attrs?.column, type: t.attrs?.type, ...(isObj(params) && Object.keys(params).length ? { typeParams: params } : {}) };
      }
      case 'eff.apply': {
        const callee = plain(t.args?.[0]);
        const e = isObj(callee) && typeof callee.ref === 'string' ? enumOf(callee.ref) : undefined;
        const name = literalOf(t.args?.[1], decls, names);
        if (e) return { name, type: 'enum', enum: `${e.namespace}.${e.name}` };
        break;
      }
      case 'struct.data.key': { const c = inner(); return c && { ...c, primaryKey: true }; }
      case 'struct.data.constraint': {
        const c = inner();
        if (!c) return c;
        const k = t.attrs?.kind;
        const arg = t.args?.[1];
        if (k === 'not-null') return { ...c, notNull: true };
        if (k === 'default') {
          const v = literalOf(arg, decls, names);
          return { ...c, default: v !== undefined ? { value: v } : { expression: termText(arg, names) } };
        }
        if (k === 'default-now') return { ...c, default: { now: true } };
        if (k === 'default-random') return { ...c, default: { random: true } };
        if (k === 'default-fn') return { ...c, default: { computed: true } };
        if (k === 'on-update-fn') return { ...c, onUpdate: { computed: true } };
        if (k === 'array') return { ...c, array: true };
        if (k === 'unique') return { ...c, unique: true };
        if (k === 'value-type') return { ...c, valueType: true };
        if (k === 'identity' || k === 'identity-by-default') return { ...c, identity: k === 'identity' ? 'always' : 'by-default' };
        if (k === 'generated') return { ...c, generated: termText(arg, names) };
        return { ...c, [`constraint:${k}`]: true };
      }
      case 'struct.data.reference': {
        const c = inner();
        if (!c) return c;
        const target = plain(closureResult(plain(t.args?.[1])));
        const ref = isOp(target) && target.op === 'core.get' && isObj(plain(target.args?.[0])) && typeof plain(target.args[0]).ref === 'string'
          ? columnRef(plain(target.args[0]).ref, target.attrs.field) : undefined;
        if (!ref) unresolved.push({ where, what: 'reference target' });
        const o = literalOf(t.args?.[2], decls, names);
        return { ...c, references: { ...(ref ?? { table: '?', column: '?' }), ...(isObj(o) ? pick(o, ['name', 'onDelete', 'onUpdate']) : {}) } };
      }
      default:
    }
    unresolved.push({ where, what: `column op ${t.op}` });
    return undefined;
  };

  for (const [uid, { decl }] of decls) {
    if (decl.kind !== 'const') continue;
    const v = plain(decl.value);
    if (!isOp(v)) continue;
    if (v.op === 'struct.data.namespace' && typeof v.attrs?.name === 'string') namespaces.add(v.attrs.name);
    if (v.op === 'struct.data.enum') {
      const e = enumOf(uid);
      if (e?.name) enums[`${e.namespace}.${e.name}`] = { namespace: e.namespace, name: e.name, ...(e.values ? { values: e.values } : {}) };
      if (e && !e.values) unresolved.push({ where: `${e.namespace}.${e.name}`, what: 'enum values' });
    }
    if (v.op !== 'struct.data.record') continue;
    const r = recordOf(uid);
    if (!r?.table) { unresolved.push({ where: uid, what: 'table name' }); continue; }
    const key = `${r.namespace}.${r.table}`;
    /** @type {Record<string, any>} */
    const columns = {};
    /** @type {Record<string, string>} field name -> column name */
    const byField = {};
    const order = [];
    for (const [i, f] of r.fields.entries()) {
      const c = columnOf(r.columns[i], `${key}.${names[f] ?? f}`);
      if (!c?.name) continue;
      const { name, ...rest } = c;
      columns[name] = rest;
      byField[f] = name;
      order.push(name);
    }
    const t = { namespace: r.namespace, name: r.table, ...(v.attrs?.rls ? { rls: true } : {}), columns, columnOrder: order,
      fields: Object.fromEntries(Object.entries(byField).map(([f, c]) => [names[f] ?? f, c])),
      indexes: {}, checks: {}, uniques: {}, foreignKeys: [], policies: {}, decl: { module: r.module?.path, uid } };
    readExtras(r, t, byField, key);
    tables[key] = t;
  }

  /** Table-level entries: a closure over the table returning a list (or a record) of entries. @param {any} r @param {any} t @param {Record<string, string>} byField @param {string} key */
  function readExtras(r, t, byField, key) {
    const clo = plain(r.extras);
    if (!isOp(clo)) return;
    const param = clo.regions?.[0]?.params?.[0]?.uid;
    let res = plain(closureResult(clo));
    const entries = isOp(res) && (res.op === 'core.list' || res.op === 'core.record') ? res.args ?? [] : [];
    /** A column of this table, from `table.field`. @param {any} x */
    const colOf = (x) => {
      x = plain(x);
      return isOp(x) && x.op === 'core.get' && isObj(plain(x.args?.[0])) && plain(x.args[0]).ref === param ? byField[x.attrs.field] : undefined;
    };
    /** @param {any} x */
    const hole = (x) => { const c = colOf(x); return c !== undefined ? `"${c}"` : undefined; };
    const sqlOf = (/** @type {any} */ x) => termText(x, names, hole);
    /** One index part: a column, optionally sorted, or an expression. @param {any} x @returns {any} */
    const part = (x) => {
      x = plain(x);
      if (isOp(x) && x.op === 'struct.query.sort') return { ...part(x.args?.[0]), ...(x.attrs?.dir ? { dir: x.attrs.dir } : {}), ...(x.attrs?.nulls ? { nulls: x.attrs.nulls } : {}) };
      const c = colOf(x);
      return c !== undefined ? { column: c } : { expression: sqlOf(x) };
    };
    /** Columns named by a literal-ish list of `table.field` terms. @param {any} x */
    const colList = (x) => (isOp(plain(x)) && plain(x).op === 'core.list' ? plain(x).args.map((/** @type {any} */ a) => colOf(a) ?? termText(a, names)) : []);
    for (const e0 of entries) {
      let e = plain(e0);
      /** @type {any[]} */
      const steps = [];
      while (isOp(e) && e.attrs?.step) { steps.unshift(e); e = plain(e.args?.[0]); }
      if (!isOp(e)) continue;
      if (e.op === 'struct.data.index') {
        const ix = { unique: !!e.attrs?.unique, columns: /** @type {any[]} */ ([]) };
        for (const s of steps) {
          if (s.attrs.step === 'on' || s.attrs.step === 'on-only') ix.columns.push(...(s.args ?? []).slice(1).map(part));
          else if (s.attrs.step === 'where') Object.assign(ix, { where: sqlOf(s.args?.[1]) });
          else if (s.attrs.step === 'using') Object.assign(ix, { using: literalOf(s.args?.[1], decls, names) ?? sqlOf(s.args?.[1]) });
          else Object.assign(ix, { [s.attrs.step]: true });
        }
        t.indexes[e.attrs?.name ?? `#${Object.keys(t.indexes).length}`] = ix;
      } else if (e.op === 'struct.data.constraint' && e.attrs?.kind === 'check') {
        t.checks[e.attrs?.name ?? `#${Object.keys(t.checks).length}`] = sqlOf(e.args?.[0]);
      } else if (e.op === 'struct.data.constraint' && e.attrs?.kind === 'unique') {
        const cols = steps.flatMap((s) => (s.args ?? []).slice(1).map((/** @type {any} */ a) => colOf(a) ?? termText(a, names)));
        t.uniques[e.attrs?.name ?? `#${Object.keys(t.uniques).length}`] = cols;
      } else if (e.op === 'struct.data.key') {
        const o = literalOrTerms(e.args?.[0]);
        t.primaryKey = { columns: colList(o.raw.columns), ...(typeof o.lit.name === 'string' ? { name: o.lit.name } : {}) };
      } else if (e.op === 'struct.data.reference') {
        const o = literalOrTerms(e.args?.[0]);
        const foreign = isOp(plain(o.raw.foreignColumns)) ? plain(o.raw.foreignColumns).args.map((/** @type {any} */ a) => {
          const g = plain(a);
          return isOp(g) && g.op === 'core.get' && isObj(plain(g.args?.[0])) && typeof plain(g.args[0]).ref === 'string' ? columnRef(plain(g.args[0]).ref, g.attrs.field) : undefined;
        }) : [];
        const fk = { columns: colList(o.raw.columns), references: { table: foreign[0]?.table ?? '?', columns: foreign.map((/** @type {any} */ f) => f?.column ?? '?') },
          ...(typeof o.lit.name === 'string' ? { name: o.lit.name } : {}) };
        for (const s of steps) {
          const v = literalOf(s.args?.[1], decls, names);
          if (s.attrs.step === 'on-delete') Object.assign(fk, { onDelete: v });
          if (s.attrs.step === 'on-update') Object.assign(fk, { onUpdate: v });
        }
        t.foreignKeys.push(fk);
      } else if (e.op === 'struct.data.policy') {
        const o = literalOrTerms(e.args?.[0]);
        /** @type {Record<string, any>} */
        const p = {};
        for (const [k, raw] of Object.entries(o.raw)) p[k] = o.lit[k] !== undefined && !isObj(o.lit[k]?.term) ? o.lit[k] : sqlOf(raw);
        t.policies[e.attrs?.name ?? `#${Object.keys(t.policies).length}`] = p;
      } else {
        unresolved.push({ where: key, what: `table entry ${e.op}` });
      }
    }
  }

  /** A record term's members both as literals and as raw terms, by spelled name. @param {any} x */
  function literalOrTerms(x) {
    x = plain(x);
    /** @type {Record<string, any>} */
    const raw = {};
    if (isOp(x) && x.op === 'core.record') for (const [i, f] of (x.attrs?.fields ?? []).entries()) raw[names[f] ?? f] = x.args?.[i];
    const lit = literalOf(x, decls, names);
    return { raw, lit: isObj(lit) ? lit : {} };
  }

  return sorted({ snapshot: 'exegra-relational', version: 1, namespaces: [...namespaces].sort(), enums, tables, unresolved });
}

/** @param {Record<string, any>} o @param {string[]} keys */
function pick(o, keys) { return Object.fromEntries(keys.filter((k) => o[k] !== undefined).map((k) => [k, o[k]])); }

/** The snapshot's content hash: everything but where each table is declared. @param {any} snap */
export function snapshotHash(snap) {
  const strip = { ...snap, tables: Object.fromEntries(Object.entries(snap.tables ?? {}).map(([k, t]) => { const { decl, fields, ...rest } = t; return [k, rest]; })), unresolved: [] };
  return createHash('sha256').update(JSON.stringify(sorted(strip))).digest('hex').slice(0, 16);
}

const same = (/** @type {any} */ a, /** @type {any} */ b) => JSON.stringify(sorted(a)) === JSON.stringify(sorted(b));

/**
 * The migration intent from one snapshot to another: ordered neutral steps (create before alter before
 * drop, namespaces and enums around tables), as a `struct.data.migration` op between the two schema hashes.
 * @param {any} from @param {any} to
 */
export function diffSnapshots(from, to) {
  /** @type {any[]} */
  const steps = [];
  const add = (/** @type {string} */ kind, /** @type {any} */ body) => steps.push({ kind, ...body });
  for (const n of to.namespaces) if (!from.namespaces.includes(n)) add('create-namespace', { namespace: n });
  for (const [k, e] of Object.entries(to.enums)) {
    const old = from.enums[k];
    if (!old) add('create-enum', { enum: k, values: e.values ?? [] });
    else if (!same(old.values, e.values)) {
      const added = (e.values ?? []).filter((/** @type {any} */ v) => !(old.values ?? []).includes(v));
      const removed = (old.values ?? []).filter((/** @type {any} */ v) => !(e.values ?? []).includes(v));
      add('alter-enum', { enum: k, ...(added.length ? { add: added } : {}), ...(removed.length ? { remove: removed } : {}) });
    }
  }
  for (const [k, t] of Object.entries(to.tables)) {
    const old = from.tables[k];
    if (!old) {
      const { decl, fields, columnOrder, ...def } = t;
      add('create-table', { table: k, definition: { ...def, columns: Object.fromEntries(columnOrder.map((/** @type {string} */ c) => [c, t.columns[c]])) } });
      continue;
    }
    for (const c of t.columnOrder) if (!old.columns[c]) add('add-column', { table: k, column: c, definition: t.columns[c] });
    for (const c of t.columnOrder) {
      const a = old.columns[c];
      const b = t.columns[c];
      if (!a || same(a, b)) continue;
      /** @type {Record<string, any>} */
      const changes = {};
      for (const p of new Set([...Object.keys(a), ...Object.keys(b)])) if (!same(a[p], b[p])) changes[p] = { from: a[p] ?? null, to: b[p] ?? null };
      add('alter-column', { table: k, column: c, changes });
    }
    if (!same(old.primaryKey, t.primaryKey)) add('alter-primary-key', { table: k, from: old.primaryKey ?? null, to: t.primaryKey ?? null });
    for (const [kind, prop] of /** @type {Array<[string, string]>} */ ([['index', 'indexes'], ['check', 'checks'], ['unique', 'uniques'], ['policy', 'policies']])) {
      for (const [n, v] of Object.entries(t[prop])) {
        if (!(n in old[prop])) add(`add-${kind}`, { table: k, name: n, definition: v });
        else if (!same(old[prop][n], v)) { add(`drop-${kind}`, { table: k, name: n }); add(`add-${kind}`, { table: k, name: n, definition: v }); }
      }
    }
    const fkKey = (/** @type {any} */ f) => f.name ?? `${f.columns.join(',')}->${f.references.table}`;
    const oldFks = new Map(old.foreignKeys.map((/** @type {any} */ f) => [fkKey(f), f]));
    const newFks = new Map(t.foreignKeys.map((/** @type {any} */ f) => [fkKey(f), f]));
    for (const [n, f] of newFks) if (!oldFks.has(n) || !same(oldFks.get(n), f)) add('add-foreign-key', { table: k, definition: f });
    for (const [n] of oldFks) if (!newFks.has(n) || !same(oldFks.get(n), newFks.get(n))) add('drop-foreign-key', { table: k, name: n });
    if (!!old.rls !== !!t.rls) add(t.rls ? 'enable-rls' : 'disable-rls', { table: k });
    for (const [kind, prop] of /** @type {Array<[string, string]>} */ ([['index', 'indexes'], ['check', 'checks'], ['unique', 'uniques'], ['policy', 'policies']]))
      for (const n of Object.keys(old[prop])) if (!(n in t[prop])) add(`drop-${kind}`, { table: k, name: n });
    for (const c of old.columnOrder) if (!t.columns[c]) add('drop-column', { table: k, column: c });
  }
  for (const k of Object.keys(from.tables)) if (!to.tables[k]) add('drop-table', { table: k });
  for (const k of Object.keys(from.enums)) if (!to.enums[k]) add('drop-enum', { enum: k });
  for (const n of from.namespaces) if (!to.namespaces.includes(n)) add('drop-namespace', { namespace: n });
  return { op: 'struct.data.migration', attrs: { from: snapshotHash(from), to: snapshotHash(to), steps: sorted(steps) } };
}
/**
 * The HTTP routes the modules declare: method, full path (module and group prefixes applied), the hook
 * literals in force (enclosing guards' first), its schemas, the middleware kinds in force, and where it is
 * declared. A middleware given a closure scopes to the routes inside it; without one it applies to the routes
 * chained after it.
 * @param {any[]} modules @param {{names?: Names}} [opts]
 */
export function routeTable(modules, opts = {}) {
  modules = decoded(modules);
  const names = opts.names ?? {};
  const decls = indexModules(modules);
  /** @type {any[]} */
  const routes = [];
  const seen = new Set();
  /** @typedef {{prefix: string, middleware: string[], hook: Record<string, any>, module?: string}} Scope */
  /** @type {Scope} */
  const top = { prefix: '', middleware: [], hook: {} };

  /** A hook record's fully literal members. @param {any} t @returns {Record<string, any>} */
  const hookOf = (t) => {
    const o = literalOf(t, decls, names);
    const pure = (/** @type {any} */ v) => (Array.isArray(v) ? v.every(pure) : isObj(v) ? !('term' in v) && Object.values(v).every(pure) : true);
    return isObj(o) ? Object.fromEntries(Object.entries(o).filter(([, v]) => pure(v))) : {};
  };
  const scopedClosure = (/** @type {any} */ t) => (t.args ?? []).some((/** @type {any} */ a) => isOp(plain(a)) && plain(a).op === 'eff.clo');

  /** What a receiver chain contributes on top of `outer`. @param {any} t @param {Scope} outer @returns {Scope} */
  const chain = (t, outer) => {
    t = plain(t);
    if (!isOp(t)) return outer;
    if (t.op === 'struct.http.module' && !t.attrs?.group) {
      const o = literalOf(t.args?.[0], decls, names);
      return { ...outer, prefix: outer.prefix + (isObj(o) && typeof o.prefix === 'string' ? o.prefix : ''), ...(isObj(o) && typeof o.name === 'string' ? { module: o.name } : {}) };
    }
    if (t.op === 'struct.http.middleware') {
      const c = chain(t.args?.[0], outer);
      if (scopedClosure(t)) return c;
      return { ...c, middleware: [...c.middleware, t.attrs?.kind ?? 'use'], hook: t.attrs?.kind === 'guard' ? { ...c.hook, ...hookOf(t.args?.[1]) } : c.hook };
    }
    if (t.op === 'struct.http.route' || (t.op === 'struct.http.module' && t.attrs?.group)) return chain(t.args?.[0], outer);
    return outer;
  };

  /** A schema term as data: `cap.json.schema` ops with their kind, arguments and options. @param {any} t @returns {any} */
  const schemaOf = (t) => {
    t = plain(t);
    if (isOp(t) && t.op === 'cap.json.schema') return { kind: t.attrs?.kind, args: (t.args ?? []).map((/** @type {any} */ a) => schemaOf(a) ?? literalOf(a, decls, names) ?? termText(a, names)) };
    if (isOp(t) && t.op === 'core.record') {
      /** @type {Record<string, any>} */
      const o = {};
      let any = false;
      for (const [i, f] of (t.attrs?.fields ?? []).entries()) {
        const s = schemaOf(t.args?.[i]);
        if (s !== undefined) any = true;
        o[names[f] ?? f] = s ?? literalOf(t.args?.[i], decls, names) ?? termText(t.args?.[i], names);
      }
      return any ? o : undefined;
    }
    if (isObj(t) && typeof t.ref === 'string') {
      const d = decls.get(t.ref)?.decl;
      return d?.kind === 'const' ? schemaOf(d.value) : undefined;
    }
    return undefined;
  };

  /** Visit a term, collecting routes in the scope of enclosing groups and guards. @param {any} t @param {Scope} outer @param {string} where */
  const visit = (t, outer, where) => {
    if (Array.isArray(t)) { t.forEach((x) => visit(x, outer, where)); return; }
    if (!isObj(t)) return;
    if (isOp(t) && t.op === 'struct.http.route' && !seen.has(t)) {
      seen.add(t);
      const c = chain(t.args?.[0], outer);
      const pathAt = t.attrs?.method ? 1 : 2;
      const method = t.attrs?.method ?? literalOf(t.args?.[1], decls, names);
      const path = literalOf(t.args?.[pathAt], decls, names);
      const hookTerm = plain(t.args?.[pathAt + 2]);
      /** @type {Record<string, any>} */
      const schemas = {};
      if (isOp(hookTerm) && hookTerm.op === 'core.record')
        for (const [i, f] of (hookTerm.attrs?.fields ?? []).entries()) {
          const s = schemaOf(hookTerm.args?.[i]);
          if (s !== undefined) schemas[names[f] ?? f] = s;
        }
      const hook = { ...c.hook, ...hookOf(hookTerm) };
      routes.push(sorted({ method: typeof method === 'string' ? method : '?', path: typeof path === 'string' ? c.prefix + path : `${c.prefix}{${termText(t.args?.[pathAt], names)}}`,
        ...(c.module ? { module: c.module } : {}), middleware: c.middleware, hook, ...(Object.keys(schemas).length ? { schemas } : {}), where }));
    }
    if (isOp(t) && ((t.op === 'struct.http.module' && t.attrs?.group) || (t.op === 'struct.http.middleware' && scopedClosure(t)))) {
      const c = chain(t.args?.[0], outer);
      const group = t.op === 'struct.http.module';
      const prefix = group ? literalOf(t.args?.[1], decls, names) : undefined;
      const kind = t.attrs?.kind ?? 'use';
      /** @type {Scope} */
      const inner = group ? { ...c, prefix: c.prefix + (typeof prefix === 'string' ? prefix : '') }
        : { ...c, middleware: [...c.middleware, kind], hook: kind === 'guard' ? { ...c.hook, ...hookOf(t.args?.[1]) } : c.hook };
      visit(t.args?.[0], outer, where);
      visit(t.args?.slice(1), inner, where);
      return;
    }
    for (const a of t.args ?? []) visit(a, outer, where);
    for (const r of t.regions ?? []) visit(r.body, outer, where);
    if (!isOp(t)) for (const v of Object.values(t)) if (isObj(v) || Array.isArray(v)) visit(v, outer, where);
  };

  for (const m of modules) for (const d of m.decls ?? []) visit(d.kind === 'const' ? d.value : d.body ?? d.clauses ?? null, top, `${m.path}#${d.uid}`);
  routes.sort((a, b) => (a.path + a.method).localeCompare(b.path + b.method));
  return { routes: 'exegra-http', version: 1, items: routes };
}

const QUERY_CHAIN = new Set(['select', 'from', 'filter', 'join-on', 'order', 'group', 'limit', 'offset', 'values', 'set', 'on-conflict', 'returning', 'insert', 'update', 'delete', 'run']);

/**
 * The queries each declaration runs: one shape per builder chain, its kind, the tables it reads and writes
 * (by the record declarations its chain names), joins, and which clauses it uses.
 * @param {any[]} modules @param {{names?: Names}} [opts]
 */
export function queryShapes(modules, opts = {}) {
  modules = decoded(modules);
  const names = opts.names ?? {};
  const decls = indexModules(modules);
  /** @param {any} t */
  const tableOf = (t) => {
    t = plain(t);
    const d = isObj(t) && typeof t.ref === 'string' ? decls.get(t.ref)?.decl : undefined;
    const v = d?.kind === 'const' ? plain(d.value) : undefined;
    if (!isOp(v) || v.op !== 'struct.data.record') return undefined;
    return `${(v.args?.length ? namespaceName(decls, v.args[0]) : undefined) ?? 'public'}.${v.attrs?.table}`;
  };
  const step = (/** @type {any} */ t) => (isOp(t) && t.op.startsWith('struct.query.') && QUERY_CHAIN.has(t.op.slice(13)) ? t.op.slice(13) : undefined);
  /** @type {any[]} */
  const out = [];
  /** @param {any} t @param {string} where @param {boolean} inChain */
  const visit = (t, where, inChain) => {
    if (Array.isArray(t)) { t.forEach((x) => visit(x, where, false)); return; }
    if (!isObj(t)) return;
    const s = step(t);
    if (s && !inChain) {
      /** @type {any} */
      const shape = { kind: 'select', reads: new Set(), writes: new Set(), clauses: new Set(), where };
      for (let c = t; step(c); c = plain(c.args?.[0])) {
        const k = step(c);
        shape.clauses.add(k);
        if (k === 'from' || k === 'join-on') { const tb = tableOf(c.args?.[1]); if (tb) shape.reads.add(tb); }
        if (k === 'insert' || k === 'update' || k === 'delete') { shape.kind = k; const tb = tableOf(c.args?.[1]); if (tb) shape.writes.add(tb); }
        if (k === 'run') shape.kind = 'run';
        for (const a of (c.args ?? []).slice(1)) visit(a, where, false);
      }
      out.push(sorted({ ...shape, reads: [...shape.reads].sort(), writes: [...shape.writes].sort(), clauses: [...shape.clauses].sort() }));
      return;
    }
    for (const a of t.args ?? []) visit(a, where, !!s);
    for (const r of t.regions ?? []) visit(r.body, where, false);
    if (!isOp(t)) for (const v of Object.values(t)) if (isObj(v) || Array.isArray(v)) visit(v, where, false);
  };
  for (const m of modules) for (const d of m.decls ?? []) visit(d.kind === 'const' ? d.value : d.body ?? d.clauses ?? null, `${m.path}#${names[d.uid] ?? d.uid}`, false);
  return { queries: 'exegra-query-shapes', version: 1, items: out };
}
