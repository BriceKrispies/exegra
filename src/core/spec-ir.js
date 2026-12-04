// The Spec IR's stored container (docs/spec-ir.md, section 3): the shape check, the stored-form guard
// (no low ops, every dialect registered and declared) and the coverage tier of each declaration.

export const SPEC_IR_VERSION = '1.0.0';

/** @typedef {'core'|'effect'|'capability'|'structure'|'binding'|'low'} DialectClass */
/** @typedef {'neutral'|'library-bound'|'foreign'} Tier */
/**
 * @typedef {{name: string, version: string, cls: DialectClass, model?: 'lean'|'oracle'|'assumed', opaqueOps?: string[]}} Dialect
 * @typedef {{code: string, severity: 'error', message: string, path: string}} IrFinding
 * @typedef {{uid: string, tier: Tier, lines: number, bindingDensity: number, modelled: boolean}} DeclReport
 */

export const DIALECT_CLASSES = ['core', 'effect', 'capability', 'structure', 'binding', 'low'];
export const DECL_KINDS = ['type', 'effect', 'fn', 'handler', 'const', 'struct', 'binding', 'foreign'];
export const FOREIGN_REASONS = ['meta-object-protocol', 'dynamic-code', 'host-object-model', 'frame-timing', 'dynamic-sql', 'other-with-review'];

const UID_RE = /^u-[0-9a-f]{12}$/;
const SEMVER_RE = /^(\d+)\.(\d+)\.(\d+)$/;
const OP_RE = /^[a-z][a-z0-9-]*(\.[a-z0-9-]+)+$/;
const ATOM_TYPES = ['unit', 'bool', 'num', 'f64', 'str', 'bytes', 'instant', 'date', 'duration', 'zone', 'uuid', 'dyn'];

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {string} op */
export const dialectOf = (op) => op.slice(0, op.lastIndexOf('.'));

/** @param {string} a @param {string} b @returns {number} */
function compareSemver(a, b) {
  const x = SEMVER_RE.exec(a), y = SEMVER_RE.exec(b);
  if (!x || !y) return NaN;
  for (let i = 1; i <= 3; i++) if (Number(x[i]) !== Number(y[i])) return Number(x[i]) - Number(y[i]);
  return 0;
}

/**
 * The standard dialects Exegra registers: core, effects, the capability library and the structure kinds.
 * Binding packs and low dialects are registered by plugins.
 * @returns {Map<string, Dialect>}
 */
export function standardRegistry() {
  /** @type {Dialect[]} */
  const ds = [
    { name: 'core', version: '1.0.0', cls: 'core' },
    { name: 'eff', version: '1.0.0', cls: 'effect' },
  ];
  /** @type {Array<[string, 'lean'|'oracle'|'assumed', string[]?]>} */
  const caps = [
    ['json', 'lean'], ['time', 'lean'], ['random', 'oracle'], ['crypto', 'assumed'], ['st', 'lean'], ['div', 'lean'],
    ['fail', 'lean'], ['fault', 'lean'], ['async', 'lean'], ['persist.rel', 'lean', ['cap.persist.rel.raw']],
    ['persist.schema', 'lean'], ['persist.blob', 'lean'], ['messaging', 'lean'], ['http.serve', 'lean'],
    ['http.client', 'oracle'], ['identity', 'lean'], ['observe', 'lean'], ['config', 'lean'], ['stream', 'lean'],
    ['i18n', 'lean'], ['ui.host', 'lean'], ['ui.context', 'lean'], ['fs', 'oracle'], ['process', 'oracle'],
  ];
  for (const [id, model, opaque] of caps) ds.push({ name: `cap.${id}`, version: '1.0.0', cls: 'capability', model, ...(opaque ? { opaqueOps: opaque } : {}) });
  for (const id of ['data', 'query', 'http', 'event', 'ui', 'config', 'mach', 'i18n', 'infra']) ds.push({ name: `struct.${id}`, version: '1.0.0', cls: 'structure' });
  ds.push({ name: 'struct.style', version: '1.0.0', cls: 'structure', opaqueOps: ['struct.style.raw'] });
  return new Map(ds.map((d) => [d.name, d]));
}

/** Every op of a list, depth first, through args and regions. @param {any[]} ops @returns {Generator<any>} */
function* walkOps(ops) {
  for (const o of ops) {
    if (!isObj(o)) continue;
    yield o;
    for (const a of Array.isArray(o.args) ? o.args : []) if (isObj(a) && 'op' in a) yield* walkOps([a]);
    for (const r of Array.isArray(o.regions) ? o.regions : []) if (isObj(r) && Array.isArray(r.body)) yield* walkOps(r.body);
  }
}

/** The ops a declaration holds. @param {any} d @returns {any[]} */
function declOps(d) {
  switch (d.kind) {
    case 'fn': return isObj(d.body) && Array.isArray(d.body.body) ? d.body.body : [];
    case 'const': return isObj(d.value) ? [d.value] : [];
    case 'struct': return Array.isArray(d.body) ? d.body : [];
    case 'handler': return (Array.isArray(d.clauses) ? d.clauses : []).flatMap((/** @type {any} */ c) => (isObj(c) && isObj(c.body) && Array.isArray(c.body.body) ? c.body.body : []));
    default: return [];
  }
}

/** Whether a type mentions a binding-owned opaque type anywhere. @param {any} t @returns {boolean} */
function tyHasForeign(t) {
  if (!isObj(t)) return false;
  if (t.k === 'foreign') return true;
  const kids = [t.of, t.key, t.value, t.ok, t.err, t.ret, ...(t.params ?? []), ...(t.args ?? []),
    ...(t.fields ?? []).map((/** @type {any} */ f) => f?.ty), ...(t.variants ?? []).map((/** @type {any} */ v) => v?.ty)];
  return kids.some(tyHasForeign);
}

/** The types in a declaration's signature. @param {any} d @returns {any[]} */
function signatureTypes(d) {
  if (d.kind === 'fn') return [...(Array.isArray(d.params) ? d.params.map((/** @type {any} */ p) => p?.ty) : []), d.ret];
  if (d.kind === 'const' || d.kind === 'type') return [d.ty];
  return [];
}

/**
 * Shape and stored-form findings for one module document. Empty means it may be stored.
 * @param {any} doc @param {Map<string, Dialect>} [registry]
 * @returns {IrFinding[]}
 */
export function validateModule(doc, registry = standardRegistry()) {
  /** @type {IrFinding[]} */
  const findings = [];
  /** @param {string} code @param {string} path @param {string} message */
  const err = (code, path, message) => findings.push({ code, severity: 'error', message, path });
  if (!isObj(doc)) { err('spec-ir.format', '', 'A module is a JSON object {ir, uid, path, dialects, imports, decls}.'); return findings; }

  const ir = SEMVER_RE.exec(String(doc.ir));
  if (!ir) err('spec-ir.format', 'ir', `ir ${JSON.stringify(doc.ir)} is not a semver.`);
  else if (ir[1] !== SEMVER_RE.exec(SPEC_IR_VERSION)?.[1] || compareSemver(doc.ir, SPEC_IR_VERSION) > 0) err('spec-ir.version', 'ir', `Container ${doc.ir} is not accepted; this store reads ${SPEC_IR_VERSION} and older minors of the same major.`);
  if (typeof doc.path !== 'string' || !doc.path) err('spec-ir.format', 'path', 'A module has a logical path.');
  if (!Array.isArray(doc.imports)) err('spec-ir.format', 'imports', 'imports is a list of {module, names}.');
  else doc.imports.forEach((/** @type {any} */ im, /** @type {number} */ i) => {
    if (!isObj(im) || !UID_RE.test(String(im.module)) || !Array.isArray(im.names) || !im.names.every((/** @type {any} */ n) => UID_RE.test(String(n)))) err('spec-ir.format', `imports/${i}`, 'An import is {module: uid, names: [uid]}.');
  });

  /** @type {Record<string, string>} */
  const header = isObj(doc.dialects) ? doc.dialects : {};
  if (!isObj(doc.dialects)) err('spec-ir.format', 'dialects', 'dialects maps every dialect the module uses to its version.');
  for (const [name, version] of Object.entries(header)) {
    const reg = registry.get(name);
    if (!reg) { err('spec-ir.dialect-unknown', `dialects/${name}`, `Dialect ${name} is not registered.`); continue; }
    if (reg.cls === 'low') err('spec-ir.low-op', `dialects/${name}`, `${name} is a low dialect; it exists only inside a lifter and is never stored.`);
    const v = SEMVER_RE.exec(String(version)), r = SEMVER_RE.exec(reg.version);
    if (!v) err('spec-ir.format', `dialects/${name}`, `Version ${JSON.stringify(version)} of ${name} is not a semver.`);
    else if (r && (v[1] !== r[1] || compareSemver(String(version), reg.version) > 0)) err('spec-ir.version', `dialects/${name}`, `${name} ${version} is not accepted; the registry has ${reg.version}.`);
  }

  /** @type {Map<string, string>} */
  const uids = new Map();
  /** @param {any} u @param {string} path @param {boolean} required */
  const uid = (u, path, required) => {
    if (u === undefined && !required) return;
    if (!UID_RE.test(String(u))) { err('spec-ir.uid', path, `${JSON.stringify(u)} is not a uid ("u-" and 12 lower-case hex digits).`); return; }
    if (uids.has(u)) err('spec-ir.uid-duplicate', path, `${u} is also used at ${uids.get(u)}.`);
    else uids.set(u, path);
  };
  /** @param {any} label @param {string} path */
  const rowLabel = (label, path) => {
    if (typeof label !== 'string') { err('spec-ir.format', path, 'A row label is a string.'); return; }
    if (UID_RE.test(label)) return;
    const reg = registry.get(label);
    if (!reg) err('spec-ir.dialect-unknown', path, `Row label ${label} is neither a declared effect's uid nor a registered dialect.`);
    else if (header[label] === undefined) err('spec-ir.dialect-undeclared', path, `${label} is not in the module header.`);
  };
  /** @param {any} row @param {string} path */
  const checkRow = (row, path) => {
    if (!isObj(row) || !Array.isArray(row.effects)) { err('spec-ir.format', path, 'A row is {effects: [label], tail?}.'); return; }
    row.effects.forEach((/** @type {any} */ l, /** @type {number} */ i) => rowLabel(l, `${path}/effects/${i}`));
    if (row.tail !== undefined && typeof row.tail !== 'string') err('spec-ir.format', `${path}/tail`, 'A row tail is a row variable name.');
  };
  /** @param {any} t @param {string} path */
  const checkTy = (t, path) => {
    if (!isObj(t) || typeof t.k !== 'string') { err('spec-ir.type', path, 'A type is an object with a kind k.'); return; }
    const sub = (/** @type {any} */ x, /** @type {string} */ p) => checkTy(x, `${path}/${p}`);
    switch (t.k) {
      case 'int': return;
      case 'dec': if (!Number.isInteger(t.scale) || t.scale < 0) err('spec-ir.type', path, 'dec has a non-negative integer scale.'); return;
      case 'list': case 'set': case 'option': return sub(t.of, 'of');
      case 'map': case 'omap': sub(t.key, 'key'); return sub(t.value, 'value');
      case 'result': sub(t.ok, 'ok'); return sub(t.err, 'err');
      case 'record': case 'sum': {
        const key = t.k === 'record' ? 'fields' : 'variants';
        if (!Array.isArray(t[key])) { err('spec-ir.type', path, `${t.k} has ${key}: [{uid, ty}].`); return; }
        t[key].forEach((/** @type {any} */ m, /** @type {number} */ i) => { if (!isObj(m)) { err('spec-ir.type', `${path}/${key}/${i}`, 'A member is {uid, ty}.'); return; } uid(m.uid, `${path}/${key}/${i}/uid`, true); sub(m.ty, `${key}/${i}/ty`); });
        return;
      }
      case 'refine': sub(t.of, 'of'); if (t.pred === undefined) err('spec-ir.type', path, 'refine has a pred.'); return;
      case 'named': case 'abstract':
        if (!UID_RE.test(String(t.ref))) err('spec-ir.type', path, `${t.k} refers to a declared type by uid.`);
        (t.args ?? []).forEach((/** @type {any} */ a, /** @type {number} */ i) => sub(a, `args/${i}`));
        return;
      case 'var': if (typeof t.name !== 'string') err('spec-ir.type', path, 'A type variable has a name.'); return;
      case 'fn':
        if (!Array.isArray(t.params)) err('spec-ir.type', path, 'fn has params: [ty].');
        else t.params.forEach((/** @type {any} */ p, /** @type {number} */ i) => sub(p, `params/${i}`));
        sub(t.ret, 'ret'); checkRow(t.row, `${path}/row`); return;
      case 'foreign':
        if (typeof t.binding !== 'string' || !t.binding.includes('.')) err('spec-ir.type', path, 'foreign names a binding type as package.Type.');
        return;
      default: if (!ATOM_TYPES.includes(t.k)) err('spec-ir.type', path, `Unknown type kind ${t.k}.`);
    }
  };
  /** @param {any} params @param {string} path */
  const checkParams = (params, path) => {
    if (!Array.isArray(params)) { err('spec-ir.format', path, 'params is a list of {uid, ty}.'); return; }
    params.forEach((/** @type {any} */ p, /** @type {number} */ i) => { if (!isObj(p)) { err('spec-ir.format', `${path}/${i}`, 'A parameter is {uid, ty}.'); return; } uid(p.uid, `${path}/${i}/uid`, true); checkTy(p.ty, `${path}/${i}/ty`); });
  };
  /** @param {any} r @param {string} path */
  const checkRegion = (r, path) => {
    if (!isObj(r) || !Array.isArray(r.body)) { err('spec-ir.format', path, 'A region is {params, body: [op]}.'); return; }
    checkParams(r.params, `${path}/params`);
    r.body.forEach((/** @type {any} */ o, /** @type {number} */ i) => checkOp(o, `${path}/body/${i}`));
  };
  /** @param {any} o @param {string} path */
  const checkOp = (o, path) => {
    if (!isObj(o) || typeof o.op !== 'string' || !OP_RE.test(o.op)) { err('spec-ir.format', path, `An op is {op: "dialect.name", ...}; got ${JSON.stringify(isObj(o) ? o.op : o)}.`); return; }
    const dn = dialectOf(o.op);
    const reg = registry.get(dn);
    if (!reg) err('spec-ir.dialect-unknown', path, `${o.op}: dialect ${dn} is not registered.`);
    else if (reg.cls === 'low') err('spec-ir.low-op', path, `${o.op} is a low op and may not be stored; raise it or outline it as a foreign item.`);
    else if (header[dn] === undefined) err('spec-ir.dialect-undeclared', path, `${o.op}: ${dn} is not in the module header.`);
    uid(o.uid, `${path}/uid`, false);
    if (o.args !== undefined) {
      if (!Array.isArray(o.args)) err('spec-ir.format', `${path}/args`, 'args is a list.');
      else o.args.forEach((/** @type {any} */ a, /** @type {number} */ i) => {
        const p = `${path}/args/${i}`;
        if (isObj(a) && 'op' in a) checkOp(a, p);
        else if (isObj(a) && 'ref' in a && Object.keys(a).length === 1) { if (!UID_RE.test(String(a.ref))) err('spec-ir.ref', p, `A reference names a uid; got ${JSON.stringify(a.ref)}.`); }
        else if (isObj(a) && 'lit' in a && Object.keys(a).length === 1) { /* any JSON value */ }
        else err('spec-ir.format', p, 'An argument is an op, {ref: uid} or {lit: value}.');
      });
    }
    if (o.attrs !== undefined && !isObj(o.attrs)) err('spec-ir.format', `${path}/attrs`, 'attrs is an object.');
    if (o.regions !== undefined) {
      if (!Array.isArray(o.regions)) err('spec-ir.format', `${path}/regions`, 'regions is a list.');
      else o.regions.forEach((/** @type {any} */ r, /** @type {number} */ i) => checkRegion(r, `${path}/regions/${i}`));
    }
    if (o.ty !== undefined) checkTy(o.ty, `${path}/ty`);
  };

  uid(doc.uid, 'uid', true);
  if (!Array.isArray(doc.decls)) { err('spec-ir.format', 'decls', 'decls is a list of declarations.'); return findings; }
  doc.decls.forEach((/** @type {any} */ d, /** @type {number} */ i) => {
    const p = `decls/${i}`;
    if (!isObj(d) || !DECL_KINDS.includes(d.kind)) { err('spec-ir.format', p, `A declaration has a kind among ${DECL_KINDS.join(', ')}.`); return; }
    uid(d.uid, `${p}/uid`, true);
    switch (d.kind) {
      case 'type': checkParamNames(d.params, `${p}/params`); checkTy(d.ty, `${p}/ty`); break;
      case 'effect':
        checkParamNames(d.params, `${p}/params`);
        if (!Array.isArray(d.ops)) err('spec-ir.format', `${p}/ops`, 'An effect lists its ops: [{uid, ty}].');
        else d.ops.forEach((/** @type {any} */ e, /** @type {number} */ j) => { uid(e?.uid, `${p}/ops/${j}/uid`, true); checkTy(e?.ty, `${p}/ops/${j}/ty`); });
        break;
      case 'fn': checkParams(d.params, `${p}/params`); checkTy(d.ret, `${p}/ret`); checkRow(d.row, `${p}/row`); checkRegion(d.body, `${p}/body`); break;
      case 'handler':
        if (typeof d.handles !== 'string') err('spec-ir.format', `${p}/handles`, 'A handler names the effect it handles.');
        checkRow(d.row, `${p}/row`);
        if (!Array.isArray(d.clauses)) err('spec-ir.format', `${p}/clauses`, 'A handler has clauses: [{uid, body: region}].');
        else d.clauses.forEach((/** @type {any} */ c, /** @type {number} */ j) => { uid(c?.uid, `${p}/clauses/${j}/uid`, true); checkRegion(c?.body, `${p}/clauses/${j}/body`); });
        break;
      case 'const': checkTy(d.ty, `${p}/ty`); checkOp(d.value, `${p}/value`); break;
      case 'struct': {
        const reg = registry.get(String(d.dialect));
        if (!reg || reg.cls !== 'structure') err('spec-ir.dialect-unknown', `${p}/dialect`, `${d.dialect} is not a registered structure dialect.`);
        else if (header[d.dialect] === undefined) err('spec-ir.dialect-undeclared', `${p}/dialect`, `${d.dialect} is not in the module header.`);
        if (typeof d.entity !== 'string') err('spec-ir.format', `${p}/entity`, 'A structure declaration names its entity kind.');
        if (!Array.isArray(d.body)) err('spec-ir.format', `${p}/body`, 'A structure declaration has a body of ops.');
        else d.body.forEach((/** @type {any} */ o, /** @type {number} */ j) => checkOp(o, `${p}/body/${j}`));
        break;
      }
      case 'binding': {
        const reg = registry.get(String(d.pack));
        if (!reg || reg.cls !== 'binding') err('spec-ir.dialect-unknown', `${p}/pack`, `${d.pack} is not a registered binding pack.`);
        else if (header[d.pack] === undefined) err('spec-ir.dialect-undeclared', `${p}/pack`, `${d.pack} is not in the module header.`);
        if (typeof d.symbol !== 'string') err('spec-ir.format', `${p}/symbol`, 'A binding names its library symbol.');
        checkTy(d.ty, `${p}/ty`); checkRow(d.row, `${p}/row`);
        break;
      }
      case 'foreign':
        checkTy(d.ty, `${p}/ty`); checkRow(d.row, `${p}/row`);
        if (!isObj(d.contract)) err('spec-ir.foreign', `${p}/contract`, 'A foreign item has a contract.');
        if (!isObj(d.anchor) || typeof d.anchor.path !== 'string' || typeof d.anchor.locator !== 'string' || typeof d.anchor.hash !== 'string') err('spec-ir.foreign', `${p}/anchor`, 'A foreign item has an anchor {path, locator, hash}.');
        if (!FOREIGN_REASONS.includes(d.because)) err('spec-ir.foreign', `${p}/because`, `because is one of ${FOREIGN_REASONS.join(', ')}.`);
        break;
    }
  });
  return findings;

  /** @param {any} params @param {string} path */
  function checkParamNames(params, path) {
    if (params !== undefined && (!Array.isArray(params) || !params.every((x) => typeof x === 'string'))) err('spec-ir.format', path, 'Type parameters are a list of names.');
  }
}

/**
 * The local coverage tier of one declaration, from its own ops and signature (docs/spec-ir.md, section 9.1).
 * @param {any} d @param {Map<string, Dialect>} [registry] @param {number} [lines]
 * @returns {DeclReport}
 */
export function classifyDecl(d, registry = standardRegistry(), lines = 1) {
  if (d.kind === 'foreign') return { uid: d.uid, tier: 'foreign', lines, bindingDensity: 0, modelled: false };
  let total = 0, bound = 0, modelled = true;
  for (const o of walkOps(declOps(d))) {
    total++;
    const reg = registry.get(dialectOf(String(o.op)));
    if (reg?.cls === 'binding' || reg?.opaqueOps?.includes(o.op)) bound++;
    if (reg?.cls === 'capability' && reg.model !== 'lean') modelled = false;
  }
  const rows = d.kind === 'fn' || d.kind === 'binding' || d.kind === 'handler' ? (d.row?.effects ?? []) : [];
  for (const l of rows) { const reg = registry.get(l); if (reg?.cls === 'capability' && reg.model !== 'lean') modelled = false; }
  const libRow = rows.some((/** @type {string} */ l) => l.startsWith('lib.'));
  const sigForeign = signatureTypes(d).some(tyHasForeign);
  // A binding entry with `means` is capability-backed: its uses are stored as the op it means.
  const tier = d.kind === 'binding' ? (d.means ? 'neutral' : 'library-bound') : bound > 0 || libRow || sigForeign ? 'library-bound' : 'neutral';
  return { uid: d.uid, tier, lines, bindingDensity: total ? bound / total : 0, modelled: tier === 'neutral' && modelled };
}

/**
 * Lines per tier over stored modules, with the modelled and thin-wrapper sub-shares. Lines come from the
 * spelling layer's anchors; a declaration without an entry counts as one line.
 * @param {any[]} modules @param {Map<string, Dialect>} [registry] @param {Record<string, number>} [linesByUid]
 */
export function census(modules, registry = standardRegistry(), linesByUid = {}) {
  /** @type {Record<Tier, number>} */
  const lines = { neutral: 0, 'library-bound': 0, foreign: 0 };
  let modelled = 0, thinWrapper = 0;
  /** @type {DeclReport[]} */
  const reports = [];
  for (const m of modules) for (const d of m.decls ?? []) {
    const r = classifyDecl(d, registry, linesByUid[d.uid] ?? 1);
    reports.push(r);
    lines[r.tier] += r.lines;
    if (r.modelled) modelled += r.lines;
    if (r.tier === 'library-bound' && r.bindingDensity > 0.5) thinWrapper += r.lines;
  }
  return { reports, lines, modelled, thinWrapper, total: lines.neutral + lines['library-bound'] + lines.foreign };
}
