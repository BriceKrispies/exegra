// The Spec IR's stored container (docs/spec-ir.md): the shape check, the stored-form guard, op catalogues,
// binding packs as data, coverage tiers per outlined unit, and the spelling sidecar schema.

import { parseSig, STANDARD_DIALECTS, ATTR_ADDITIONS, STANDARD_DOMAINS } from './spec-ir-catalogue.js';
import { sha256Hex } from './sha256.js';

export { parseSig } from './spec-ir-catalogue.js';
export const SPEC_IR_VERSION = '1.2.0';
export const SPELLING_VERSION = '1.1.0';

/** @typedef {'core'|'effect'|'capability'|'structure'|'binding'|'gap'|'low'} DialectClass */
/** @typedef {'neutral'|'library-bound'|'foreign'|'unrepresented'} Tier */
/** @typedef {import('./spec-ir-catalogue.js').OpSig & {means?: Means, symbol?: string}} CatalogueOp */
/**
 * @typedef {{op: string, fidelity: 'exact'|'domain', domain?: string, args?: number[], chain?: boolean, term?: any, spec?: string}} Means
 * @typedef {{pack: string, version: string, plugin: string, package: {name: string, range: string}, types?: string[],
 *   entries: Array<{sig: string, symbol: string, means?: Means}>}} BindingPack
 * @typedef {{name: string, version: string, cls: DialectClass, model?: 'lean'|'oracle'|'assumed', ops?: Map<string, CatalogueOp>, pack?: BindingPack}} Dialect
 * @typedef {{code: string, severity: 'error', message: string, path: string}} IrFinding
 * @typedef {{uid: string, tier: Tier, lines: number, bindingDensity: number, modelled: boolean, assumes?: number}} DeclReport
 * @typedef {DeclReport & {decl: string, parent: string|null, kind: 'decl'|'closure'|'statement'|'member'|'gap'|'unrepresented', ownLines: number}} UnitReport
 */

export const DIALECT_CLASSES = ['core', 'effect', 'capability', 'structure', 'binding', 'gap', 'low'];
export const DECL_KINDS = ['type', 'effect', 'fn', 'handler', 'const', 'struct', 'binding', 'foreign', 'init'];
export const FOREIGN_REASONS = ['meta-object-protocol', 'dynamic-code', 'host-object-model', 'frame-timing', 'dynamic-sql', 'other-with-review'];
export const TIERS = /** @type {Tier[]} */ (['neutral', 'library-bound', 'foreign', 'unrepresented']);

const UID_RE = /^u-[0-9a-f]{12}$/;
const SEMVER_RE = /^(\d+)\.(\d+)\.(\d+)$/;
const OP_RE = /^[a-z][a-z0-9-]*(\.[a-z0-9-]+)+$/;
const PACK_RE = /^lib\.[a-z0-9-]+\.[a-z0-9-]+(\.[a-z0-9-]+)*$/;
const ATOM_TYPES = ['unit', 'bool', 'num', 'f64', 'str', 'bytes', 'instant', 'date', 'duration', 'zone', 'uuid', 'dyn'];

/** @param {any} v @returns {v is Record<string, any>} */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {string} op */
export const dialectOf = (op) => op.slice(0, op.lastIndexOf('.'));
/** @param {string} op */
const opName = (op) => op.slice(op.lastIndexOf('.') + 1);

/** @param {string} a @param {string} b @returns {number} */
function compareSemver(a, b) {
  const x = SEMVER_RE.exec(a), y = SEMVER_RE.exec(b);
  if (!x || !y) return NaN;
  for (let i = 1; i <= 3; i++) if (Number(x[i]) !== Number(y[i])) return Number(x[i]) - Number(y[i]);
  return 0;
}

/**
 * The derived uid of an element without a recorded one (section 3.3): from the nearest recorded ancestor's uid and
 * the role path below it.
 * @param {string} anchor @param {string} rolePath
 */
export const deriveOpUid = (anchor, rolePath) => 'u-' + sha256Hex(`${anchor}:${rolePath}`).slice(0, 12);

/**
 * A unit's span from the spelling layer: a line count, or {lines, shared} where shared counts the lines it shares
 * with code of its parent unit.
 * @param {any} v @returns {{lines: number, shared: number}|undefined}
 */
function spanOf(v) {
  if (typeof v === 'number') return { lines: v, shared: 0 };
  if (isObj(v) && typeof v.lines === 'number') return { lines: v.lines, shared: Math.min(v.lines, Math.max(0, Number(v.shared) || 0)) };
  return undefined;
}

/**
 * The standard dialects with their op catalogues: core, effects, the capability library and the structure kinds.
 * Binding packs (registerPack) and low dialects are added by plugins.
 * @returns {Map<string, Dialect>}
 */
export function standardRegistry() {
  /** @type {Map<string, Dialect>} */
  const reg = new Map();
  for (const src of STANDARD_DIALECTS) {
    /** @type {Map<string, CatalogueOp>} */
    const ops = new Map();
    for (const [since, sigs] of Object.entries(src.ops)) for (const text of sigs) {
      const sig = parseSig(text, since);
      if (!sig) throw new Error(`Bad catalogue signature in ${src.name}: ${text}`);
      ops.set(sig.name, sig);
    }
    reg.set(src.name, { name: src.name, version: src.version, cls: src.cls, ...(src.model ? { model: src.model } : {}), ops });
  }
  for (const [since, dialect, op, text] of ATTR_ADDITIONS) {
    const sig = reg.get(dialect)?.ops?.get(op);
    const extra = parseSig(`x/0 ${text}`);
    if (!sig || !extra) throw new Error(`Bad attribute addition ${dialect}.${op} ${text}`);
    for (const [name, a] of Object.entries(extra.attrs)) sig.attrs[name] = { ...a, since };
  }
  return reg;
}

/**
 * Adds an opaque op to a capability's catalogue: a capability-specific host feature, counted as library-bound.
 * @param {Map<string, Dialect>} registry @param {string} dialect @param {string} sigText @returns {CatalogueOp}
 */
export function addOpaqueOp(registry, dialect, sigText) {
  const reg = registry.get(dialect);
  if (!reg || reg.cls !== 'capability') throw new Error(`${dialect} is not a registered capability.`);
  const sig = parseSig(sigText.replace(/\s*!?\s*$/, ' !'), reg.version);
  if (!sig) throw new Error(`Bad signature: ${sigText}`);
  if (reg.ops?.has(sig.name)) throw new Error(`${dialect}.${sig.name} is already in the catalogue.`);
  (reg.ops ??= new Map()).set(sig.name, sig);
  return sig;
}

/**
 * Format and `means` findings for a binding pack (docs/spec-ir.md, section 9.2). Empty means it may be registered.
 * @param {any} pack @param {Map<string, Dialect>} [registry] @returns {IrFinding[]}
 */
export function validatePack(pack, registry = standardRegistry()) {
  /** @type {IrFinding[]} */
  const findings = [];
  /** @param {string} path @param {string} message */
  const err = (path, message) => findings.push({ code: 'spec-ir.pack', severity: 'error', message, path });
  if (!isObj(pack)) { err('', 'A binding pack is {pack, version, plugin, package, entries}.'); return findings; }
  if (typeof pack.pack !== 'string' || !PACK_RE.test(pack.pack)) err('pack', `Pack name ${JSON.stringify(pack.pack)} is not lib.<plugin>.<package>.`);
  else if (pack.pack.split('.')[1] !== pack.plugin) err('plugin', `Pack ${pack.pack} belongs to plugin ${pack.pack.split('.')[1]}, not ${pack.plugin}.`);
  if (!SEMVER_RE.test(String(pack.version))) err('version', 'A pack has a semver version.');
  if (!isObj(pack.package) || typeof pack.package.name !== 'string' || typeof pack.package.range !== 'string') err('package', 'package is {name, range}: the library and the versions the pack was generated from.');
  if (pack.types !== undefined && (!Array.isArray(pack.types) || !pack.types.every((t) => typeof t === 'string'))) err('types', 'types lists the opaque type names the pack owns.');
  if (!Array.isArray(pack.entries)) { err('entries', 'entries is a list of {sig, symbol, means?}.'); return findings; }
  const seen = new Set();
  pack.entries.forEach((/** @type {any} */ e, /** @type {number} */ i) => {
    const p = `entries/${i}`;
    const sig = isObj(e) && typeof e.sig === 'string' ? parseSig(e.sig) : null;
    if (!sig) { err(`${p}/sig`, `Entry signature ${JSON.stringify(e?.sig)} does not parse.`); return; }
    if (seen.has(sig.name)) err(`${p}/sig`, `Entry ${sig.name} is declared twice.`);
    seen.add(sig.name);
    if (typeof e.symbol !== 'string' || !e.symbol) err(`${p}/symbol`, 'An entry names the library symbol it binds.');
    if (e.means === undefined) return;
    const m = e.means;
    if (!isObj(m) || typeof m.op !== 'string' || !OP_RE.test(m.op)) { err(`${p}/means`, 'means is {op, fidelity, domain?, args?, chain?, spec?}.'); return; }
    const target = registry.get(dialectOf(m.op));
    const tsig = target?.ops?.get(opName(m.op));
    if (!target || !tsig || target.cls === 'binding' || target.cls === 'low') err(`${p}/means/op`, `${m.op} is not a core, effect, capability or structure op in the catalogue.`);
    if (m.fidelity !== 'exact' && m.fidelity !== 'domain') err(`${p}/means/fidelity`, 'fidelity is exact or domain.');
    if (m.fidelity === 'domain' && (typeof m.domain !== 'string' || !m.domain)) err(`${p}/means/domain`, 'A domain means names the input domain on which it agrees with the library.');
    if (m.fidelity === 'exact' && m.domain !== undefined) err(`${p}/means/domain`, 'An exact means agrees on every input; it has no domain.');
    else if (m.fidelity === 'domain' && typeof m.domain === 'string' && m.domain && !Object.hasOwn(STANDARD_DOMAINS, m.domain) && !/^[a-z0-9-]+:[a-z0-9-]+$/.test(m.domain)) err(`${p}/means/domain`, `${m.domain} is neither a standard domain (${Object.keys(STANDARD_DOMAINS).join(', ')}) nor namespaced plugin:name.`);
    if (m.term !== undefined) {
      for (const f of checkTerm(m.term, m.op, sig.max, registry)) err(`${p}/means/term${f.path}`, f.message);
      return;
    }
    if (m.args !== undefined && (!Array.isArray(m.args) || !m.args.every((/** @type {any} */ n) => Number.isInteger(n) && n >= 0 && n < sig.max))) err(`${p}/means/args`, 'args lists, for each argument of the meant op, the position of the binding argument it takes.');
    if (tsig && !m.chain) {
      const [lo, hi] = m.args ? [m.args.length, m.args.length] : [sig.min, sig.max];
      if (lo < tsig.min || hi > tsig.max) err(`${p}/means/op`, `${sig.name} passes ${lo === hi ? lo : `${lo} to ${hi}`} arguments; ${m.op} takes ${tsig.min === tsig.max ? tsig.min : `${tsig.min} to ${tsig.max}`}.`);
    }
  });
  return findings;
}

/** @param {any} v @returns {boolean} */
const isHole = (v) => isObj(v) && Object.keys(v).length === 1 && Number.isInteger(v.arg);

/**
 * Findings for a means term: an op template whose holes `{arg: n}` take binding argument n, in an argument, an
 * attribute value or a region slot (a callback whose body becomes the region).
 * @param {any} term @param {string} head @param {number} max @param {Map<string, Dialect>} registry
 * @returns {Array<{path: string, message: string}>}
 */
function checkTerm(term, head, max, registry) {
  /** @type {Array<{path: string, message: string}>} */
  const out = [];
  /** @param {any} h @param {string} path */
  const hole = (h, path) => { if (h.arg < 0 || h.arg >= max) out.push({ path, message: `Hole ${h.arg} names no argument of the binding.` }); };
  /** @param {any} o @param {string} path */
  const walk = (o, path) => {
    if (!isObj(o) || typeof o.op !== 'string' || !OP_RE.test(o.op)) { out.push({ path, message: 'A term node is an op {op, args?, attrs?, regions?}.' }); return; }
    const reg = registry.get(dialectOf(o.op));
    const sig = reg?.ops?.get(opName(o.op));
    if (!reg || !sig || ['binding', 'low', 'gap'].includes(reg.cls)) { out.push({ path, message: `${o.op} is not a core, effect, capability or structure op in the catalogue.` }); return; }
    if (sig.opaque) out.push({ path, message: `${o.op} is opaque; a means cannot rest on an op whose meaning is text.` });
    const args = Array.isArray(o.args) ? o.args : [];
    if (args.length < sig.min || args.length > sig.max) out.push({ path: `${path}/args`, message: `${o.op} takes ${sig.min}${sig.max === sig.min ? '' : sig.max === Infinity ? '+' : `-${sig.max}`} arguments; the term passes ${args.length}.` });
    args.forEach((a, i) => (isHole(a) ? hole(a, `${path}/args/${i}`) : isObj(a) && 'op' in a ? walk(a, `${path}/args/${i}`) : isObj(a) && 'lit' in a ? null : out.push({ path: `${path}/args/${i}`, message: 'A term argument is an op, a {lit} or a hole {arg: n}.' })));
    for (const [k, v] of Object.entries(isObj(o.attrs) ? o.attrs : {})) if (isHole(v)) hole(v, `${path}/attrs/${k}`);
    const regions = Array.isArray(o.regions) ? o.regions : [];
    if (sig.regions && regions.length !== sig.regions.length) out.push({ path: `${path}/regions`, message: `${o.op} has ${sig.regions.length} regions; the term gives ${regions.length}.` });
    regions.forEach((r, i) => (isHole(r) ? hole(r, `${path}/regions/${i}`) : isObj(r) && Array.isArray(r.body) ? r.body.forEach((/** @type {any} */ b, /** @type {number} */ j) => walk(b, `${path}/regions/${i}/body/${j}`)) : out.push({ path: `${path}/regions/${i}`, message: 'A term region is a hole or {params, body}.' })));
  };
  if (!isObj(term) || term.op !== head) out.push({ path: '', message: `The term's head op must be the means op ${head}.` });
  else walk(term, '');
  return out;
}

/** The capability dialects a means rests on: its op, and every op of its term. @param {Means} m @returns {string[]} */
function meansOps(m) {
  /** @type {string[]} */
  const ops = [];
  /** @param {any} o */
  const walk = (o) => {
    if (!isObj(o) || typeof o.op !== 'string') return;
    ops.push(o.op);
    for (const a of Array.isArray(o.args) ? o.args : []) walk(a);
    for (const r of Array.isArray(o.regions) ? o.regions : []) for (const b of isObj(r) && Array.isArray(r.body) ? r.body : []) walk(b);
  };
  if (m.term) walk(m.term); else ops.push(m.op);
  return ops;
}

/**
 * Registers a binding pack as a binding dialect whose catalogue is its entries.
 * @param {Map<string, Dialect>} registry @param {BindingPack} pack @returns {IrFinding[]}
 */
export function registerPack(registry, pack) {
  const findings = validatePack(pack, registry);
  if (findings.length) return findings;
  /** @type {Map<string, CatalogueOp>} */
  const ops = new Map();
  for (const e of pack.entries) {
    const sig = /** @type {import('./spec-ir-catalogue.js').OpSig} */ (parseSig(e.sig));
    ops.set(sig.name, { ...sig, openAttrs: true, symbol: e.symbol, ...(e.means ? { means: e.means } : {}) });
  }
  registry.set(pack.pack, { name: pack.pack, version: pack.version, cls: 'binding', ops, pack });
  return [];
}

/** The ops a declaration holds, each with its position and role path. @param {any} d @returns {Array<[any, 'statement'|'arg', string]>} */
export function declRoots(d) {
  /** @param {any} r @param {string} pre @returns {Array<[any, 'statement', string]>} */
  const body = (r, pre) => (isObj(r) && Array.isArray(r.body) ? r.body.map((/** @type {any} */ o, /** @type {number} */ i) => [o, 'statement', `${pre}body/${i}`]) : []);
  switch (d.kind) {
    case 'fn': case 'init': return body(d.body, '');
    case 'const': return isObj(d.value) ? [[d.value, 'arg', 'value']] : [];
    case 'struct': return Array.isArray(d.body) ? d.body.map((/** @type {any} */ o, /** @type {number} */ i) => [o, 'statement', `body/${i}`]) : [];
    case 'handler': return (Array.isArray(d.clauses) ? d.clauses : []).flatMap((/** @type {any} */ c, /** @type {number} */ i) => body(c?.body, `clauses/${i}/`));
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

/** @param {any} attrs @param {number} n @returns {string|undefined} */
const spreadInRange = (attrs, n) => (Array.isArray(attrs.spread) && attrs.spread.some((/** @type {number} */ i) => i >= n) ? 'a spread position names no argument' : undefined);

/**
 * Constraints between an op's arguments, regions and attributes that a signature line cannot state.
 * @type {Record<string, (o: any, args: number, regions: number, attrs: Record<string, any>) => string|undefined>}
 */
const SHAPES = {
  'core.record-merge': (o, n, r, a) => {
    if (!Array.isArray(a.parts)) return undefined;
    const want = a.parts.reduce((/** @type {number} */ s, /** @type {any} */ p) => s + (p === '[]' ? 2 : 1), 0);
    return want === n ? undefined : `parts take ${want} arguments (a computed key "[]" takes two); got ${n}`;
  },
  'eff.switch': (o, n, r, a) => {
    const clauses = n - 1 + (a.default === undefined ? 0 : 1);
    if (r !== clauses) return `${n - 1} case labels${a.default === undefined ? '' : ' and a default'} need ${clauses} clause regions; got ${r}`;
    return a.default !== undefined && (a.default < 0 || a.default >= clauses) ? 'default is the position of a clause' : undefined;
  },
  'struct.ui.on': (o, n, r, a) => ((a.event === undefined) === (a.port === undefined) ? 'an event attribute names exactly one of event and port' : undefined),
  'struct.style.decl': (o, n, r, a) => ((a.value !== undefined) !== (n > 0) ? undefined : 'a declaration has a literal value or an expression argument, not both'),
  'struct.class.class': (o, n, r, a) => (a.extends === undefined || a.extends === 'error' || UID_RE.test(String(a.extends)) ? undefined : 'extends names a class uid or error'),
  'core.call': (o, n, r, a) => spreadInRange(a, n),
  'eff.apply': (o, n, r, a) => spreadInRange(a, n),
  'core.list': (o, n, r, a) => spreadInRange(a, n),
};

/**
 * Shape, catalogue and stored-form findings for one module document. Empty means it may be stored.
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
  /** A container feature newer than the declared container version is refused. @param {string} since @param {string} path @param {string} what */
  const needs = (since, path, what) => { if (ir && compareSemver(String(doc.ir), since) < 0) err('spec-ir.version', path, `${what} needs container ${since}; the module declares ${doc.ir}.`); };
  /** Uids an import makes visible: declarations and their members. */
  const imported = new Set();
  if (!Array.isArray(doc.imports)) err('spec-ir.format', 'imports', 'imports is a list of {module, names}.');
  else doc.imports.forEach((/** @type {any} */ im, /** @type {number} */ i) => {
    if (!isObj(im) || !UID_RE.test(String(im.module)) || !Array.isArray(im.names) || !im.names.every((/** @type {any} */ n) => UID_RE.test(String(n)))) err('spec-ir.format', `imports/${i}`, 'An import is {module: uid, names: [uid]}.');
    else for (const n of im.names) imported.add(n);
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
  const fieldUids = new Set(), variantUids = new Set();
  /** Member references, resolved once every type is seen. @type {Array<{kind: 'field'|'variant', uid: any, path: string}>} */
  const memberRefs = [];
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
        t[key].forEach((/** @type {any} */ m, /** @type {number} */ i) => {
          if (!isObj(m)) { err('spec-ir.type', `${path}/${key}/${i}`, 'A member is {uid, ty}.'); return; }
          uid(m.uid, `${path}/${key}/${i}/uid`, true);
          (t.k === 'record' ? fieldUids : variantUids).add(m.uid);
          sub(m.ty, `${key}/${i}/ty`);
        });
        if (t.k === 'record' && t.index !== undefined) {
          needs('1.2.0', `${path}/index`, 'An index signature');
          if (!isObj(t.index) || !isObj(t.index.key) || !['str', 'int', 'num'].includes(t.index.key.k)) err('spec-ir.type', `${path}/index`, 'index is {key, value}, with key str, int or num.');
          else sub(t.index.value, 'index/value');
        }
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
    params.forEach((/** @type {any} */ p, /** @type {number} */ i) => {
      if (!isObj(p)) { err('spec-ir.format', `${path}/${i}`, 'A parameter is {uid, ty, rest?}.'); return; }
      uid(p.uid, `${path}/${i}/uid`, true); checkTy(p.ty, `${path}/${i}/ty`);
      if (p.rest === undefined) return;
      needs('1.2.0', `${path}/${i}/rest`, 'A rest parameter');
      if (p.rest !== true || i !== params.length - 1 || !isObj(p.ty) || !['list', 'var'].includes(p.ty.k)) err('spec-ir.format', `${path}/${i}/rest`, 'rest is true, only on the last parameter, whose type is a list.');
    });
  };
  /** @param {any} r @param {string} path */
  const checkRegion = (r, path) => {
    if (!isObj(r) || !Array.isArray(r.body)) { err('spec-ir.format', path, 'A region is {params, body: [op]}.'); return; }
    checkParams(r.params, `${path}/params`);
    r.body.forEach((/** @type {any} */ o, /** @type {number} */ i) => checkOp(o, `${path}/body/${i}`));
  };
  /** @param {string} kind @param {any} v @param {string} path @param {string} what */
  const checkAttr = (kind, v, path, what) => {
    const bad = (/** @type {string} */ expected) => err('spec-ir.op-attrs', path, `${what} is ${expected}; got ${JSON.stringify(v)}.`);
    switch (kind) {
      case 'field': case 'variant': memberRefs.push({ kind, uid: v, path }); return;
      case 'fields': case 'variants':
        if (!Array.isArray(v)) return bad('a list of member uids');
        v.forEach((x, i) => memberRefs.push({ kind: kind === 'fields' ? 'field' : 'variant', uid: x, path: `${path}/${i}` }));
        return;
      case 'uid': if (!UID_RE.test(String(v))) bad('a uid'); return;
      case 'uids': if (!Array.isArray(v) || !v.every((x) => UID_RE.test(String(x)))) bad('a list of uids'); return;
      case 'ints': if (!Array.isArray(v) || !v.every((x) => Number.isInteger(x) && x >= 0)) bad('a list of argument positions'); return;
      case 'types': if (!Array.isArray(v)) return bad('a list of types'); v.forEach((x, i) => checkTy(x, `${path}/${i}`)); return;
      case 'row': checkRow(v, path); return;
      case 'parts':
        if (!Array.isArray(v)) return bad('a list of field uids, "..." and "[]"');
        v.forEach((x, i) => { if (x !== '...' && x !== '[]') memberRefs.push({ kind: 'field', uid: x, path: `${path}/${i}` }); });
        return;
      case 'str': if (typeof v !== 'string') bad('a string'); return;
      case 'num': if (typeof v !== 'number') bad('a number'); return;
      case 'int': if (!Number.isInteger(v)) bad('an integer'); return;
      case 'bool': if (typeof v !== 'boolean') bad('a boolean'); return;
      case 'type': checkTy(v, path); return;
      case 'any': return;
      default: if (!kind.split('|').includes(v)) bad(`one of ${kind.split('|').join(', ')}`);
    }
  };
  /** @param {any} o @param {CatalogueOp} sig @param {string} path */
  const checkAgainst = (o, sig, path) => {
    const n = Array.isArray(o.args) ? o.args.length : 0;
    if (n < sig.min || n > sig.max) err('spec-ir.op-arity', `${path}/args`, `${o.op} takes ${sig.min === sig.max ? sig.min : sig.max === Infinity ? `at least ${sig.min}` : `${sig.min} to ${sig.max}`} arguments; got ${n}.`);
    const regions = Array.isArray(o.regions) ? o.regions : [];
    if (sig.regions) {
      if (regions.length !== sig.regions.length) err('spec-ir.op-regions', `${path}/regions`, `${o.op} has ${sig.regions.length} regions; got ${regions.length}.`);
      else sig.regions.forEach((k, i) => {
        const got = Array.isArray(regions[i]?.params) ? regions[i].params.length : 0;
        if (k >= 0 && got !== k) err('spec-ir.op-regions', `${path}/regions/${i}/params`, `Region ${i} of ${o.op} binds ${k} parameters; got ${got}.`);
      });
    }
    const attrs = isObj(o.attrs) ? o.attrs : {};
    for (const [name, a] of Object.entries(sig.attrs)) if (attrs[name] === undefined && !a.optional) err('spec-ir.op-attrs', `${path}/attrs`, `${o.op} requires attribute ${name}.`);
    for (const [name, v] of Object.entries(attrs)) {
      const a = sig.attrs[name];
      if (a) {
        checkAttr(a.kind, v, `${path}/attrs/${name}`, `${o.op} attribute ${name}`);
        const declared = String(header[dialectOf(o.op)]);
        if (a.since && SEMVER_RE.test(declared) && compareSemver(declared, a.since) < 0) err('spec-ir.version', `${path}/attrs/${name}`, `${o.op} attribute ${name} needs ${dialectOf(o.op)} ${a.since}; the module header declares ${declared}.`);
      } else if (!sig.openAttrs) err('spec-ir.op-attrs', `${path}/attrs/${name}`, `${o.op} has no attribute ${name}.`);
    }
    const shape = SHAPES[o.op]?.(o, n, regions.length, attrs);
    if (shape) err('spec-ir.op-shape', path, `${o.op}: ${shape}`);
  };
  /** @param {any} o @param {string} path */
  const checkOp = (o, path) => {
    if (!isObj(o) || typeof o.op !== 'string' || !OP_RE.test(o.op)) { err('spec-ir.format', path, `An op is {op: "dialect.name", ...}; got ${JSON.stringify(isObj(o) ? o.op : o)}.`); return; }
    const dn = dialectOf(o.op);
    const reg = registry.get(dn);
    if (!reg) err('spec-ir.dialect-unknown', path, `${o.op}: dialect ${dn} is not registered.`);
    else if (reg.cls === 'low') err('spec-ir.low-op', path, `${o.op} is a low op and may not be stored; raise it or outline it as a foreign item.`);
    else if (header[dn] === undefined) err('spec-ir.dialect-undeclared', path, `${o.op}: ${dn} is not in the module header.`);
    else {
      const sig = reg.ops?.get(opName(o.op));
      if (!sig) err('spec-ir.op-unknown', path, `${o.op} is not in the ${dn} ${reg.version} catalogue.`);
      else {
        if (SEMVER_RE.test(String(header[dn])) && compareSemver(String(header[dn]), sig.since) < 0) err('spec-ir.version', path, `${o.op} needs ${dn} ${sig.since}; the module header declares ${header[dn]}.`);
        checkAgainst(o, sig, path);
      }
    }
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
      case 'init':
        needs('1.2.0', `${p}/kind`, 'Module initialisation code');
        checkRow(d.row, `${p}/row`); checkRegion(d.body, `${p}/body`);
        break;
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
        else if (typeof d.entity === 'string' && !reg.ops?.has(d.entity)) err('spec-ir.op-unknown', `${p}/entity`, `${d.entity} is not a declaration kind of ${d.dialect}.`);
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
        if (!isAnchor(d.anchor)) err('spec-ir.foreign', `${p}/anchor`, 'A foreign item has an anchor {path, locator, hash}.');
        if (!FOREIGN_REASONS.includes(d.because)) err('spec-ir.foreign', `${p}/because`, `because is one of ${FOREIGN_REASONS.join(', ')}.`);
        break;
    }
  });

  if (doc.unrepresented !== undefined) {
    if (!Array.isArray(doc.unrepresented)) err('spec-ir.unrepresented', 'unrepresented', 'unrepresented is a list of {uid, anchor, construct, lines?}.');
    else doc.unrepresented.forEach((/** @type {any} */ g, /** @type {number} */ i) => {
      const p = `unrepresented/${i}`;
      if (!isObj(g)) { err('spec-ir.unrepresented', p, 'A gap is {uid, anchor, construct, lines?, note?}.'); return; }
      uid(g.uid, `${p}/uid`, true);
      if (!isAnchor(g.anchor)) err('spec-ir.unrepresented', `${p}/anchor`, 'A gap has an anchor {path, locator, hash}.');
      if (typeof g.construct !== 'string' || !g.construct) err('spec-ir.unrepresented', `${p}/construct`, 'A gap names the source construct the lifter could not represent.');
      if (g.lines !== undefined && (!Number.isInteger(g.lines) || g.lines < 1)) err('spec-ir.unrepresented', `${p}/lines`, 'lines is a positive integer.');
    });
  }

  for (const r of memberRefs) {
    const known = (r.kind === 'field' ? fieldUids : variantUids).has(r.uid) || imported.has(r.uid);
    if (!UID_RE.test(String(r.uid))) err('spec-ir.ref', r.path, `A ${r.kind} reference names a uid; got ${JSON.stringify(r.uid)}.`);
    else if (!known) err(`spec-ir.${r.kind}-unknown`, r.path, `${r.uid} is not a ${r.kind} of a record or sum type in this module or its imports.`);
  }
  return findings;

  /** @param {any} params @param {string} path */
  function checkParamNames(params, path) {
    if (params !== undefined && (!Array.isArray(params) || !params.every((x) => typeof x === 'string'))) err('spec-ir.format', path, 'Type parameters are a list of names.');
  }
}

/** @param {any} a */
const isAnchor = (a) => isObj(a) && typeof a.path === 'string' && typeof a.locator === 'string' && typeof a.hash === 'string';

/**
 * Tiers per outlined unit of one declaration (docs/spec-ir.md, section 9.2). A unit is the declaration itself, or
 * a closure, a statement or a record member with a recorded uid and a line count; each op counts toward its
 * innermost unit, and a unit owns its lines minus those of its child units.
 * @param {any} d @param {Map<string, Dialect>} [registry] @param {Record<string, number|{lines: number, shared?: number}>} [linesByUid]
 * @returns {UnitReport[]}
 */
export function classifyUnits(d, registry = standardRegistry(), linesByUid = {}) {
  const rootSpan = spanOf(linesByUid[d.uid]) ?? { lines: 1, shared: 0 };
  if (d.kind === 'foreign') return [{ uid: d.uid, decl: d.uid, parent: null, kind: 'decl', tier: 'foreign', lines: rootSpan.lines, ownLines: rootSpan.lines, bindingDensity: 0, modelled: false, assumes: 0 }];
  /** @typedef {{uid: string, parent: string|null, kind: UnitReport['kind'], lines: number, shared: number, total: number, bound: number, assumes: number, unmodelled: boolean, forced: boolean}} Acc */
  /** @type {Acc[]} */
  const units = [];
  /** @param {string} uid @param {string|null} parent @param {UnitReport['kind']} kind @param {{lines: number, shared: number}} span @returns {Acc} */
  const unit = (uid, parent, kind, span) => { const u = { uid, parent, kind, ...span, total: 0, bound: 0, assumes: 0, unmodelled: false, forced: false }; units.push(u); return u; };
  const root = unit(d.uid, null, 'decl', rootSpan);
  const performed = new Set();
  /** @param {string} name @param {Acc} u */
  const capUse = (name, u) => { const reg = registry.get(dialectOf(name)); if (reg?.cls === 'capability') { performed.add(reg.name); if (reg.model !== 'lean') u.unmodelled = true; } };
  /** @param {any} o @param {Acc} u */
  const tally = (o, u) => {
    // A closure is a binder, not an operation: it does not dilute its body's binding density.
    if (o.op === 'eff.clo') return;
    u.total++;
    if (o.op === 'core.assume') u.assumes++;
    const reg = registry.get(dialectOf(String(o.op)));
    const sig = reg?.ops?.get(opName(String(o.op)));
    if (reg?.cls === 'binding') {
      // An exact means counts as the ops it means; a domain means stays library-bound until the lifter proves the domain.
      if (sig?.means?.fidelity !== 'exact') { u.bound++; return; }
      for (const m of meansOps(sig.means)) capUse(m, u);
      return;
    }
    if (sig?.opaque) u.bound++;
    capUse(String(o.op), u);
  };
  /** @param {any} o @param {Acc} u @param {'statement'|'member'|'arg'} pos @param {string} anchor @param {string} path */
  const visit = (o, u, pos, anchor, path) => {
    if (!isObj(o)) return;
    if (typeof o.uid === 'string') { anchor = o.uid; path = ''; }
    let here = u;
    if (registry.get(dialectOf(String(o.op)))?.cls === 'gap') {
      // Unraised source is a unit wherever it sits, with or without a recorded uid.
      const uid = typeof o.uid === 'string' ? o.uid : deriveOpUid(anchor, path);
      const lines = Number.isInteger(o.attrs?.lines) ? o.attrs.lines : 1;
      here = unit(uid, u.uid, 'gap', spanOf(linesByUid[uid]) ?? { lines, shared: 0 });
    } else if (typeof o.uid === 'string' && linesByUid[o.uid] !== undefined && (o.op === 'eff.clo' || pos !== 'arg')) {
      here = unit(o.uid, u.uid, o.op === 'eff.clo' || pos === 'arg' ? 'closure' : pos, /** @type {{lines: number, shared: number}} */ (spanOf(linesByUid[o.uid])));
    }
    tally(o, here);
    const at = (/** @type {string} */ p) => (path ? `${path}/${p}` : p);
    (Array.isArray(o.args) ? o.args : []).forEach((/** @type {any} */ a, /** @type {number} */ i) => { if (isObj(a) && 'op' in a) visit(a, here, o.op === 'core.record' || o.op === 'core.record-merge' ? 'member' : 'arg', anchor, at(`args/${i}`)); });
    (Array.isArray(o.regions) ? o.regions : []).forEach((/** @type {any} */ r, /** @type {number} */ i) => (isObj(r) && Array.isArray(r.body) ? r.body : []).forEach((/** @type {any} */ b, /** @type {number} */ j) => visit(b, here, 'statement', anchor, at(`regions/${i}/body/${j}`))));
  };
  for (const [o, pos, path] of declRoots(d)) visit(o, root, pos, d.uid, path);

  const rows = ['fn', 'binding', 'handler', 'init'].includes(d.kind) ? (d.row?.effects ?? []) : [];
  const anyBound = units.some((u) => u.bound > 0);
  // Row labels are derived from the body; one counts on the remainder only where no op of the body accounts for it.
  if (signatureTypes(d).some(tyHasForeign) || (!anyBound && rows.some((/** @type {string} */ l) => l.startsWith('lib.')))) root.forced = true;
  for (const l of rows) { const reg = registry.get(l); if (reg?.cls === 'capability' && reg.model !== 'lean' && !performed.has(l)) root.unmodelled = true; }

  return units.map((u) => {
    // A line holding code of both a unit and its child (a call that opens a closure) belongs to the outer unit.
    const childLines = units.filter((c) => c.parent === u.uid).reduce((s, c) => s + Math.max(0, c.lines - c.shared), 0);
    /** @type {Tier} */
    const tier = u.kind === 'gap' ? 'unrepresented' : u === root && d.kind === 'binding' ? (d.means ? 'neutral' : 'library-bound') : u.bound > 0 || u.forced ? 'library-bound' : 'neutral';
    return { uid: u.uid, decl: d.uid, parent: u.parent, kind: u.kind, tier, lines: u.lines, ownLines: Math.max(0, u.lines - u.shared - childLines),
      bindingDensity: u.total ? u.bound / u.total : 0, modelled: tier === 'neutral' && !u.unmodelled, assumes: u.assumes };
  });
}

/**
 * The local coverage tier of one whole declaration, from its own ops and signature (docs/spec-ir.md, section 9.1).
 * @param {any} d @param {Map<string, Dialect>} [registry] @param {number} [lines]
 * @returns {DeclReport}
 */
export function classifyDecl(d, registry = standardRegistry(), lines = 1) {
  const [r] = classifyUnits(d, registry, { [d.uid]: lines });
  return { uid: r.uid, tier: r.tier, lines: r.lines, bindingDensity: r.bindingDensity, modelled: r.modelled, assumes: r.assumes ?? 0 };
}

/**
 * Lines per tier over stored modules, with the modelled, thin-wrapper and assumed sub-shares. Lines come from the spelling
 * layer's anchors, per declaration and per outlined unit; a declaration without an entry counts as one line.
 * @param {any[]} modules @param {Map<string, Dialect>} [registry] @param {Record<string, number|{lines: number, shared?: number}>} [linesByUid]
 * @param {{granularity?: 'unit'|'decl'}} [options]
 */
export function census(modules, registry = standardRegistry(), linesByUid = {}, options = {}) {
  /** @type {Record<Tier, number>} */
  const lines = { neutral: 0, 'library-bound': 0, foreign: 0, unrepresented: 0 };
  let modelled = 0, thinWrapper = 0, assumed = 0;
  /** @type {UnitReport[]} */
  const reports = [];
  for (const m of modules) {
    for (const d of m.decls ?? []) {
      const units = classifyUnits(d, registry, options.granularity === 'decl' ? { [d.uid]: linesByUid[d.uid] ?? 1 } : linesByUid);
      for (const r of units) {
        reports.push(r);
        lines[r.tier] += r.ownLines;
        if (r.modelled) modelled += r.ownLines;
        if (r.tier === 'library-bound' && r.bindingDensity > 0.5) thinWrapper += r.ownLines;
        if ((r.assumes ?? 0) > 0) assumed += r.ownLines;
      }
    }
    for (const g of m.unrepresented ?? []) {
      const n = g.lines ?? spanOf(linesByUid[g.uid])?.lines ?? 1;
      reports.push({ uid: g.uid, decl: g.uid, parent: null, kind: 'unrepresented', tier: 'unrepresented', lines: n, ownLines: n, bindingDensity: 0, modelled: false });
      lines.unrepresented += n;
    }
  }
  return { reports, lines, modelled, thinWrapper, assumed, total: TIERS.reduce((s, t) => s + lines[t], 0) };
}

/**
 * Replaces every sugar op (a catalogue line marked `~`) by its definition in core, effect and cap.st ops
 * (docs/spec-ir.md, section 6.3). Sugar is stored so the printer reproduces what was written; its meaning is the
 * desugared form. Binders the definitions introduce get uids derived from the sugar op's site.
 * @param {any} module @param {Map<string, Dialect>} [registry] @returns {any}
 */
export function desugar(module, registry = standardRegistry()) {
  const out = structuredClone(module);
  let usedCore = false;
  /** @param {any} a */
  const stmt = (a) => (isObj(a) && 'op' in a ? a : { op: 'core.id', args: [a] });
  /** @param {any} a @param {string} uid @param {any} ty @param {(r: any) => any} k */
  const once = (a, uid, ty, k) => {
    if (isObj(a) && 'ref' in a) return k(a);
    usedCore = true;
    return { op: 'core.let', args: [a], regions: [{ params: [{ uid, ty }], body: [k({ ref: uid })] }] };
  };
  /** @param {any} r @param {(cur: any) => any} f */
  const update = (r, f) => ({ op: 'cap.st.set', args: [r, f({ op: 'cap.st.get', args: [r] })] });
  /** @param {any} o @param {string} binder @returns {any} */
  const expand = (o, binder) => {
    const a = Array.isArray(o.args) ? o.args : [];
    const any = { k: 'var', name: 'a' };
    switch (o.op) {
      case 'core.truthy-and': case 'core.truthy-or':
        usedCore = true;
        return once(a[0], binder, o.ty ?? any, (x) => {
          const pass = { params: [], body: [stmt(a[1])] }, keep = { params: [], body: [stmt(x)] };
          return { op: 'core.ite', args: [{ op: 'core.truthy', args: [x] }], regions: o.op === 'core.truthy-and' ? [pass, keep] : [keep, pass] };
        });
      case 'core.when':
        return { op: 'core.ite', args: a, regions: [o.regions?.[0] ?? { params: [], body: [] }, { params: [], body: [] }] };
      case 'cap.st.set-field': usedCore = true; return once(a[0], binder, any, (r) => update(r, (cur) => ({ op: 'core.with', args: [cur, a[1]], attrs: { field: o.attrs?.field } })));
      case 'cap.st.set-key': usedCore = true; return once(a[0], binder, any, (r) => update(r, (cur) => ({ op: 'core.map-put', args: [cur, a[1], a[2]] })));
      case 'cap.st.delete-key': usedCore = true; return once(a[0], binder, any, (r) => update(r, (cur) => ({ op: 'core.map-remove', args: [cur, a[1]] })));
      case 'cap.st.push': usedCore = true; return once(a[0], binder, any, (r) => update(r, (cur) => ({ op: 'core.list-concat', args: [cur, { op: 'core.list', args: a.slice(1) }] })));
      case 'cap.st.set-add': usedCore = true; return once(a[0], binder, any, (r) => update(r, (cur) => ({ op: 'core.set-add', args: [cur, a[1]] })));
      default: throw new Error(`No desugaring for ${o.op}.`);
    }
  };
  /** @param {any} o @param {string} anchor @param {string} path @returns {any} */
  const walk = (o, anchor, path) => {
    if (!isObj(o) || typeof o.op !== 'string') return o;
    if (typeof o.uid === 'string') { anchor = o.uid; path = ''; }
    const at = (/** @type {string} */ p) => (path ? `${path}/${p}` : p);
    if (Array.isArray(o.args)) o.args = o.args.map((/** @type {any} */ a, /** @type {number} */ i) => walk(a, anchor, at(`args/${i}`)));
    if (Array.isArray(o.regions)) o.regions.forEach((/** @type {any} */ r, /** @type {number} */ i) => { if (isObj(r) && Array.isArray(r.body)) r.body = r.body.map((/** @type {any} */ b, /** @type {number} */ j) => walk(b, anchor, at(`regions/${i}/body/${j}`))); });
    const sig = registry.get(dialectOf(o.op))?.ops?.get(opName(o.op));
    if (!sig?.sugar) return o;
    const e = expand(o, deriveOpUid(anchor, `${path}/desugar`));
    if (typeof o.uid === 'string') e.uid = o.uid;
    return e;
  };
  for (const d of Array.isArray(out.decls) ? out.decls : []) {
    if ((d.kind === 'fn' || d.kind === 'init') && isObj(d.body) && Array.isArray(d.body.body)) d.body.body = d.body.body.map((/** @type {any} */ o, /** @type {number} */ i) => walk(o, d.uid, `body/${i}`));
    else if (d.kind === 'const') d.value = walk(d.value, d.uid, 'value');
    else if (d.kind === 'struct' && Array.isArray(d.body)) d.body = d.body.map((/** @type {any} */ o, /** @type {number} */ i) => walk(o, d.uid, `body/${i}`));
    else if (d.kind === 'handler') (d.clauses ?? []).forEach((/** @type {any} */ c, /** @type {number} */ i) => { if (isObj(c?.body) && Array.isArray(c.body.body)) c.body.body = c.body.body.map((/** @type {any} */ o, /** @type {number} */ j) => walk(o, d.uid, `clauses/${i}/body/${j}`)); });
  }
  if (usedCore && isObj(out.dialects) && out.dialects.core === undefined) out.dialects.core = registry.get('core')?.version;
  return out;
}

// The spelling sidecar (docs/spec-ir.md, section 10).

const PROFILE_KEYS = ['profile', 'id', 'version', 'plugin', 'formatter', 'layout', 'defaults', 'rules', 'naming', 'effects', 'representations', 'ext'];
const PROFILE_KEYS_11 = ['features', 'forms', 'bindings', 'layoutRules'];
const SIDECAR_KEYS = ['spelling', 'module', 'profile', 'names', 'deviations', 'layout', 'residue', 'ext'];
const SIDECAR_KEYS_11 = ['rules', 'layoutRules', 'bindings'];
const WHEN_KEYS = ['op', 'dialect', 'kind', 'parent', 'role', 'in'];
const WHEN_KEYS_11 = ['prev', 'position', 'attrs', 'f'];
const POSITIONS = ['first', 'middle', 'last', 'only'];
const LAYOUT_KINDS = ['comment', 'blank', 'expanded', 'collapsed'];
/** Policy per layout fact kind; `formatter` is the 1.0 spelling of `regenerate`. */
const LAYOUT_POLICIES = /** @type {Record<string, string[]>} */ ({
  expanded: ['regenerate', 'formatter', 'record'], collapsed: ['regenerate', 'formatter', 'record'],
  blank: ['between-declarations', 'rules', 'record'], comment: ['record'],
});
const ENTRY_SHAPES = ['call', 'method', 'new', 'property', 'chain', 'tagged'];
const ENTRY_KEYS = ['shape', 'name', 'ns', 'receiver', 'optionalReceiver', 'typeArgs'];
const ROLE_PATH_RE = /^[a-z]+\/\d+(\/[a-z]+\/\d+)*$/;
const FORM_RE = /^([a-z][a-z0-9-]*:)?[a-z][a-z0-9.-]*$/;
const NAME_SITE_RE = /^(u-[0-9a-f]{12}):([a-z][a-zA-Z]*|\d+)(\/([a-z][a-zA-Z]*|\d+))*$/;

/**
 * @typedef {{op?: string, dialect?: string, kind?: string, parent?: string, role?: string, ancestors?: string[],
 *   prev?: string, position?: string, attrs?: Record<string, any>, features?: Record<string, any>}} SpellingSite
 */

/** @param {any} a @param {any} b */
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
/** @param {any} doc @param {string} key */
const schemaAtLeast = (doc, key) => compareSemver(String(doc?.[key]), '1.1.0') >= 0;

/**
 * Shared checks of the profile and the sidecar: rules, layout rules, form values and binding tables.
 * @param {(code: string, path: string, message: string) => void} err @param {any} profile @param {boolean} v11
 * @param {Map<string, Dialect>|undefined} registry
 */
function spellingChecks(err, profile, v11, registry) {
  const forms = isObj(profile?.forms) ? profile.forms : null;
  const features = isObj(profile?.features) ? profile.features : {};
  const later = (/** @type {string} */ path, /** @type {string} */ what) => err('spelling.format', path, `${what} needs spelling schema 1.1.0.`);
  return {
    /** @param {string} form @param {string} path */
    form(form, path) {
      if (typeof form !== 'string' || !FORM_RE.test(form)) { err('spelling.format', path, `${JSON.stringify(form)} is not a form name.`); return false; }
      if (forms && !Object.hasOwn(forms, form)) { err('spelling.form-unknown', path, `${form} is not in the profile's form catalogue: no printer reads it.`); return false; }
      return true;
    },
    /** @param {string} form @param {any} value @param {string} path */
    value(form, value, path) {
      const decl = forms?.[form];
      if (isObj(value) && Object.keys(value).length === 1 && 'sym' in value) {
        if (!v11) return later(path, 'A symbolic value');
        if (typeof value.sym !== 'string') err('spelling.format', path, 'A symbolic value is {sym: name}.');
        else if (Array.isArray(decl?.symbols) && !decl.symbols.includes(value.sym)) err('spelling.form-value', path, `${form} declares no symbol ${value.sym}.`);
        return;
      }
      if (Array.isArray(decl?.values) && !decl.values.some((/** @type {any} */ v) => same(v, value))) err('spelling.form-value', path, `${JSON.stringify(value)} is not a value of ${form}.`);
    },
    /** @param {any} when @param {string} path */
    when(when, path) {
      if (!isObj(when)) { err('spelling.format', path, 'when is an object.'); return; }
      for (const [k, v] of Object.entries(when)) {
        const p = `${path}/${k}`;
        if (WHEN_KEYS_11.includes(k) && !v11) { later(p, `Rule condition ${k}`); continue; }
        if (k === 'attrs') { if (!isObj(v)) err('spelling.format', p, 'attrs matches op attributes: {name: value}.'); continue; }
        if (k === 'f') {
          if (!isObj(v)) { err('spelling.format', p, 'f matches plugin-declared context features: {feature: value}.'); continue; }
          for (const [fk, fv] of Object.entries(v)) {
            const decl = features[fk];
            if (!isObj(decl)) err('spelling.feature', `${p}/${fk}`, `${fk} is not a context feature the profile declares.`);
            else if (Array.isArray(decl.values) && !decl.values.some((/** @type {any} */ x) => same(x, fv))) err('spelling.feature', `${p}/${fk}`, `${JSON.stringify(fv)} is not a value of feature ${fk}.`);
          }
          continue;
        }
        if (![...WHEN_KEYS, ...WHEN_KEYS_11].includes(k) || typeof v !== 'string') err('spelling.format', p, `A rule matches on ${[...WHEN_KEYS, 'prev', 'position'].join(', ')} (strings), attrs and f.`);
        else if (k === 'position' && !POSITIONS.includes(v)) err('spelling.format', p, `position is one of ${POSITIONS.join(', ')}.`);
      }
    },
    /** @param {any} rules @param {string} path */
    rules(rules, path) {
      if (rules === undefined) return;
      if (!Array.isArray(rules)) { err('spelling.format', path, `${path} is a list of {when, form, value}.`); return; }
      rules.forEach((r, i) => {
        if (!isObj(r) || !isObj(r.when) || r.value === undefined) { err('spelling.format', `${path}/${i}`, 'A rule is {when, form, value}.'); return; }
        this.when(r.when, `${path}/${i}/when`);
        if (this.form(r.form, `${path}/${i}/form`)) this.value(r.form, r.value, `${path}/${i}/value`);
      });
    },
    /** @param {any} rules @param {string} path */
    layoutRules(rules, path) {
      if (rules === undefined) return;
      if (!v11) { later(path, 'Layout rules'); return; }
      if (!Array.isArray(rules)) { err('spelling.format', path, `${path} is a list of {when, kind, edge?, count}.`); return; }
      rules.forEach((r, i) => {
        if (!isObj(r) || r.kind !== 'blank' || !Number.isInteger(r.count) || r.count < 0 || (r.edge !== undefined && !['before', 'after'].includes(r.edge))) err('spelling.format', `${path}/${i}`, 'A layout rule is {when, kind: "blank", edge?: before|after, count}.');
        else this.when(r.when ?? {}, `${path}/${i}/when`);
      });
    },
    /** @param {any} b @param {string} path */
    bindings(b, path) {
      if (b === undefined) return;
      if (!v11) { later(path, 'Binding spelling tables'); return; }
      const bad = (/** @type {string} */ p, /** @type {string} */ m) => err('spelling.bindings', p, m);
      if (!isObj(b)) { bad(path, 'bindings is {ops?, entries?, types?}.'); return; }
      for (const k of Object.keys(b)) if (!['ops', 'entries', 'types'].includes(k)) bad(`${path}/${k}`, `Unknown bindings table ${k}.`);
      for (const [op, entry] of Object.entries(isObj(b.ops) ? b.ops : {})) {
        const p = `${path}/ops/${op}`;
        if (!OP_RE.test(op) || typeof entry !== 'string' || !OP_RE.test(entry)) { bad(p, 'ops maps a meant op to the binding entry that spells it by default.'); continue; }
        if (!registry) continue;
        const target = registry.get(dialectOf(op));
        if (!target?.ops?.has(opName(op)) || target.cls === 'binding') bad(p, `${op} is not a core, effect, capability or structure op.`);
        const reg = registry.get(dialectOf(entry));
        const means = reg?.ops?.get(opName(entry))?.means;
        if (reg?.cls !== 'binding' || !reg.ops?.has(opName(entry))) bad(p, `${entry} is not an entry of a registered binding pack.`);
        else if (!means || means.op !== op) bad(p, `${entry} does not mean ${op}.`);
      }
      for (const [entry, sp] of Object.entries(isObj(b.entries) ? b.entries : {})) {
        const p = `${path}/entries/${entry}`;
        if (!isObj(sp) || Object.keys(sp).some((k) => !ENTRY_KEYS.includes(k)) || (sp.shape !== undefined && !ENTRY_SHAPES.includes(sp.shape))) { bad(p, `An entry spelling is {${ENTRY_KEYS.join(', ')}}, shape one of ${ENTRY_SHAPES.join(', ')}.`); continue; }
        const reg = registry?.get(dialectOf(entry));
        if (registry && (reg?.cls !== 'binding' || !reg.ops?.has(opName(entry)))) bad(p, `${entry} is not an entry of a registered binding pack.`);
      }
      for (const [t, name] of Object.entries(isObj(b.types) ? b.types : {})) if (typeof name !== 'string') bad(`${path}/types/${t}`, 'types maps a type to the name the target spells it with.');
      if ((b.ops !== undefined && !isObj(b.ops)) || (b.entries !== undefined && !isObj(b.entries)) || (b.types !== undefined && !isObj(b.types))) bad(path, 'Each bindings table is an object.');
    },
  };
}

/**
 * Findings for a spelling profile: the formatter and its layout policy, the form catalogue and context features the
 * plugin declares, per-project defaults, local rules, layout rules and binding spelling tables.
 * @param {any} p @param {{registry?: Map<string, Dialect>}} [ctx] @returns {IrFinding[]}
 */
export function validateProfile(p, ctx = {}) {
  /** @type {IrFinding[]} */
  const findings = [];
  /** @param {string} code @param {string} path @param {string} message */
  const raw = (code, path, message) => findings.push({ code, severity: 'error', message, path });
  /** @param {string} path @param {string} message */
  const err = (path, message) => raw('spelling.profile', path, message);
  if (!isObj(p)) { err('', 'A profile is {profile, id, version, plugin, formatter, layout, defaults, rules}.'); return findings; }
  const v11 = schemaAtLeast(p, 'profile');
  for (const k of Object.keys(p).filter((key) => p[key] !== undefined)) {
    if (PROFILE_KEYS_11.includes(k)) { if (!v11) err(k, `${k} needs spelling schema 1.1.0.`); }
    else if (!PROFILE_KEYS.includes(k)) err(k, `Unknown profile key ${k}; extensions go under ext.`);
  }
  if (SEMVER_RE.exec(String(p.profile))?.[1] !== SEMVER_RE.exec(SPELLING_VERSION)?.[1] || compareSemver(String(p.profile), SPELLING_VERSION) > 0) err('profile', `profile is the schema version, ${SPELLING_VERSION} or an older minor.`);
  if (typeof p.id !== 'string' || !p.id) err('id', 'A profile has an id.');
  if (!SEMVER_RE.test(String(p.version))) err('version', 'A profile has a semver version.');
  if (typeof p.plugin !== 'string') err('plugin', 'A profile names the plugin that reads it.');
  if (!isObj(p.formatter) || typeof p.formatter.name !== 'string' || typeof p.formatter.version !== 'string') err('formatter', 'formatter is {name, version, config?}: the pinned formatter whose output implies layout.');
  if (p.layout !== undefined && !isObj(p.layout)) err('layout', 'layout maps a layout fact kind to its policy.');
  else for (const [k, v] of Object.entries(p.layout ?? {})) {
    if (LAYOUT_POLICIES[k] ? !LAYOUT_POLICIES[k].includes(/** @type {any} */ (v)) : !k.includes(':') || typeof v !== 'string') err(`layout/${k}`, LAYOUT_POLICIES[k] ? `The ${k} policy is one of ${LAYOUT_POLICIES[k].join(', ')}.` : `${k} is not a layout fact kind; a plugin's own kind is namespaced plugin:kind.`);
  }
  if (p.features !== undefined && (!isObj(p.features) || !Object.entries(p.features).every(([k, v]) => FORM_RE.test(k) && isObj(v) && (v.values === undefined || Array.isArray(v.values))))) err('features', 'features maps a context feature the plugin computes to {values?}.');
  if (p.forms !== undefined && (!isObj(p.forms) || !Object.entries(p.forms).every(([k, v]) => FORM_RE.test(k) && isObj(v) && ['on', 'values', 'symbols'].every((x) => v[x] === undefined || Array.isArray(v[x])) && Object.keys(v).every((x) => ['on', 'values', 'symbols'].includes(x))))) err('forms', 'forms maps each form the printer reads to {on?, values?, symbols?}.');
  const check = spellingChecks((code, path, message) => raw(code === 'spelling.format' ? 'spelling.profile' : code, path, message), p, v11, ctx.registry);
  if (p.defaults !== undefined && !isObj(p.defaults)) err('defaults', 'defaults maps a form to its project default.');
  else for (const [f, v] of Object.entries(p.defaults ?? {})) if (check.form(f, `defaults/${f}`)) check.value(f, v, `defaults/${f}`);
  check.rules(p.rules, 'rules');
  check.layoutRules(p.layoutRules, 'layoutRules');
  check.bindings(p.bindings, 'bindings');
  if (p.ext !== undefined && !isObj(p.ext)) err('ext', 'ext is an object of namespaced extensions.');
  return findings;
}

/** How specific a matching condition is, or -1 when it does not match. @param {any} when @param {SpellingSite} site */
function matchScore(when, site) {
  let score = 0;
  for (const [k, v] of Object.entries(when ?? {})) {
    if (k === 'in') { if (!(site.ancestors ?? []).includes(v)) return -1; score++; }
    else if (k === 'attrs' || k === 'f') {
      const have = (k === 'attrs' ? site.attrs : site.features) ?? {};
      for (const [ak, av] of Object.entries(v ?? {})) { if (!same(have[ak], av)) return -1; score++; }
    } else { if (/** @type {any} */ (site)[k] !== v) return -1; score++; }
  }
  return score;
}

/** The most specific matching rule's value, the later one on a tie. @param {any[]} rules @param {SpellingSite} site @param {(r: any) => boolean} pick */
function bestRule(rules, site, pick) {
  let best, score = -1;
  for (const r of rules ?? []) {
    if (!pick(r)) continue;
    const s = matchScore(r.when, site);
    if (s >= 0 && s >= score) { best = r; score = s; }
  }
  return best;
}

/**
 * The form a site gets: a matching module rule of the sidecar, else the most specific matching profile rule (the later
 * one on a tie), else the project default, else undefined (the formatter decides).
 * @param {any} profile @param {string} form @param {SpellingSite} site @param {any} [sidecar]
 */
export function resolveForm(profile, form, site, sidecar) {
  const pick = (/** @type {any} */ r) => r.form === form;
  const r = bestRule(sidecar?.rules, site, pick) ?? bestRule(profile?.rules, site, pick);
  return r ? r.value : profile?.defaults?.[form];
}

/**
 * The blank lines a site gets on an edge from the layout rules (the sidecar's, then the profile's), or undefined.
 * @param {any} profile @param {SpellingSite} site @param {'before'|'after'} [edge] @param {any} [sidecar]
 */
export function resolveLayout(profile, site, edge = 'before', sidecar) {
  const pick = (/** @type {any} */ r) => r.kind === 'blank' && (r.edge ?? 'before') === edge;
  return (bestRule(sidecar?.layoutRules, site, pick) ?? bestRule(profile?.layoutRules, site, pick))?.count;
}

/** @param {any[]} list @param {number} i @param {(x: any) => string|undefined} label */
const siblingContext = (list, i, label) => ({
  prev: i > 0 ? label(list[i - 1]) : undefined,
  position: list.length === 1 ? 'only' : i === 0 ? 'first' : i === list.length - 1 ? 'last' : 'middle',
});

/**
 * Locates a sidecar site in a module: a recorded uid, then a role path below it. A statement's context includes the
 * previous statement's op and its position in its body; a declaration's, the previous declaration's kind.
 * @param {any} module @param {string} at @param {string} [path]
 * @returns {SpellingSite & {ancestors: string[]}|null}
 */
export function locateSite(module, at, path) {
  /** @type {{node: any, kind: string, ancestors: string[], role?: string, ctx: {prev?: string, position?: string}}|undefined} */
  let start;
  const opLabel = (/** @type {any} */ x) => (isObj(x) && typeof x.op === 'string' ? x.op : undefined);
  /** @param {any} o @param {string} kind @param {string[]} anc @param {string} role @param {{prev?: string, position?: string}} ctx */
  const scan = (o, kind, anc, role, ctx) => {
    if (!isObj(o) || start) return;
    if (o.uid === at && typeof o.op === 'string') { start = { node: o, kind, ancestors: anc, role, ctx }; return; }
    const next = typeof o.op === 'string' ? [...anc, o.op] : anc;
    (Array.isArray(o.args) ? o.args : []).forEach((a) => scan(a, kind, next, 'args', {}));
    for (const r of Array.isArray(o.regions) ? o.regions : []) {
      const body = isObj(r) && Array.isArray(r.body) ? r.body : [];
      body.forEach((/** @type {any} */ b, /** @type {number} */ i) => scan(b, kind, next, 'body', siblingContext(body, i, opLabel)));
    }
  };
  const decls = Array.isArray(module?.decls) ? module.decls : [];
  for (const [di, d] of decls.entries()) {
    if (d?.uid === at) { start = { node: d, kind: d.kind, ancestors: [], ctx: siblingContext(decls, di, (x) => x?.kind) }; break; }
    const roots = declRoots(d);
    roots.forEach(([o, pos], i) => scan(o, d.kind, [], pos === 'statement' ? 'body' : 'value', pos === 'statement' ? siblingContext(roots.map((x) => x[0]), i, opLabel) : {}));
    for (const c of d?.kind === 'handler' && Array.isArray(d.clauses) ? d.clauses : []) if (c?.uid === at) start = { node: c, kind: d.kind, ancestors: [], ctx: {} };
    if (start) break;
  }
  if (!start) return null;
  let { node, ancestors, role, ctx } = start;
  const segs = path ? path.split('/') : [];
  for (let i = 0; i < segs.length; i += 2) {
    const key = segs[i], idx = Number(segs[i + 1]);
    const v = node?.[key];
    const list = Array.isArray(v) ? v : isObj(v) && Array.isArray(v.body) ? v.body : null;
    const next = list?.[idx];
    if (!isObj(next)) return null;
    if (typeof node.op === 'string') ancestors = [...ancestors, node.op];
    ctx = list && (key === 'body' || !Array.isArray(v)) ? siblingContext(list, idx, opLabel) : {};
    node = next; role = key;
  }
  const op = typeof node.op === 'string' ? node.op : undefined;
  return { op, dialect: op ? dialectOf(op) : undefined, kind: start.kind, parent: ancestors.at(-1), role, ancestors,
    ...(ctx.prev !== undefined ? { prev: ctx.prev } : {}), ...(ctx.position ? { position: ctx.position } : {}), ...(isObj(node.attrs) ? { attrs: node.attrs } : {}) };
}

/**
 * Every uid that names an element of a module: the recorded ones, and the derived uid of each op without one
 * (section 3.3). A spelling name may be keyed by either.
 * @param {any} module @returns {Set<string>}
 */
export function moduleUids(module) {
  const uids = new Set();
  /** @param {any} x */
  const recorded = (x) => {
    if (Array.isArray(x)) { x.forEach(recorded); return; }
    if (!isObj(x)) return;
    if (typeof x.uid === 'string') uids.add(x.uid);
    for (const v of Object.values(x)) if (typeof v === 'object') recorded(v);
  };
  recorded(module?.decls);
  recorded(module?.unrepresented);
  /** @param {any} o @param {string} anchor @param {string} path */
  const derived = (o, anchor, path) => {
    if (!isObj(o) || typeof o.op !== 'string') return;
    if (typeof o.uid === 'string') { anchor = o.uid; path = ''; } else uids.add(deriveOpUid(anchor, path));
    const at = (/** @type {string} */ p) => (path ? `${path}/${p}` : p);
    (Array.isArray(o.args) ? o.args : []).forEach((/** @type {any} */ a, /** @type {number} */ i) => derived(a, anchor, at(`args/${i}`)));
    (Array.isArray(o.regions) ? o.regions : []).forEach((/** @type {any} */ r, /** @type {number} */ i) => (isObj(r) && Array.isArray(r.body) ? r.body : []).forEach((/** @type {any} */ b, /** @type {number} */ j) => derived(b, anchor, at(`regions/${i}/body/${j}`))));
  };
  for (const d of Array.isArray(module?.decls) ? module.decls : []) for (const [o, , path] of declRoots(d)) derived(o, d.uid, path);
  return uids;
}

/** The node a name site key reaches: a recorded element, then a JSON path below it. @param {any} module @param {string} key */
function nameSiteNode(module, key) {
  const m = NAME_SITE_RE.exec(key);
  if (!m) return undefined;
  /** @type {any} */
  let found;
  /** @param {any} x */
  const find = (x) => {
    if (found || typeof x !== 'object' || x === null) return;
    if (!Array.isArray(x) && x.uid === m[1]) { found = x; return; }
    for (const v of Object.values(x)) find(v);
  };
  find(module?.decls);
  let node = found;
  for (const seg of key.slice(m[1].length + 1).split('/')) node = node === undefined || node === null ? undefined : node[seg];
  return node;
}

/**
 * Findings for a spelling sidecar. With the module, every site and name key must resolve; with the profile too, a
 * deviation that restates what the profile and the module rules already resolve is refused, so the sidecar holds
 * deviations only. ctx.features computes the plugin's context features at a site; ctx.regenerates tells whether
 * dropping a layout fact changes the formatted output.
 * @param {any} sc
 * @param {{module?: any, profile?: any, registry?: Map<string, Dialect>, features?: (site: SpellingSite) => Record<string, any>,
 *   regenerates?: (fact: any) => boolean}} [ctx]
 * @returns {IrFinding[]}
 */
export function validateSpelling(sc, ctx = {}) {
  /** @type {IrFinding[]} */
  const findings = [];
  /** @param {string} code @param {string} path @param {string} message */
  const err = (code, path, message) => findings.push({ code, severity: 'error', message, path });
  if (!isObj(sc)) { err('spelling.format', '', 'A sidecar is {spelling, module, profile, names?, deviations?, layout?, residue?, rules?, layoutRules?, bindings?, ext?}.'); return findings; }
  const v11 = schemaAtLeast(sc, 'spelling');
  for (const k of Object.keys(sc).filter((key) => sc[key] !== undefined)) {
    if (SIDECAR_KEYS_11.includes(k)) { if (!v11) err('spelling.format', k, `${k} needs spelling schema 1.1.0.`); }
    else if (!SIDECAR_KEYS.includes(k)) err('spelling.format', k, `Unknown sidecar key ${k}; extensions go under ext.`);
  }
  if (SEMVER_RE.exec(String(sc.spelling))?.[1] !== SEMVER_RE.exec(SPELLING_VERSION)?.[1] || compareSemver(String(sc.spelling), SPELLING_VERSION) > 0) err('spelling.format', 'spelling', `spelling is the schema version, ${SPELLING_VERSION} or an older minor.`);
  if (!UID_RE.test(String(sc.module))) err('spelling.format', 'module', 'module is the uid of the module it spells.');
  else if (ctx.module && ctx.module.uid !== sc.module) err('spelling.anchor', 'module', `The sidecar spells ${sc.module}, not ${ctx.module.uid}.`);
  if (typeof sc.profile !== 'string' || !/^[^@\s]+@\d+\.\d+\.\d+$/.test(sc.profile)) err('spelling.format', 'profile', 'profile names the repository profile as id@version.');
  else if (ctx.profile && sc.profile !== `${ctx.profile.id}@${ctx.profile.version}`) err('spelling.profile', 'profile', `The sidecar was written against ${sc.profile}, not ${ctx.profile.id}@${ctx.profile.version}.`);
  if (sc.ext !== undefined && !isObj(sc.ext)) err('spelling.format', 'ext', 'ext is an object of namespaced extensions.');

  if (sc.names !== undefined) {
    if (!isObj(sc.names)) err('spelling.format', 'names', 'names maps a uid, or a uid and a path below it, to the name its spelling rules cannot derive.');
    else {
      const known = ctx.module ? moduleUids(ctx.module) : null;
      for (const [k, v] of Object.entries(sc.names)) {
        const p = `names/${k}`;
        const site = NAME_SITE_RE.test(k);
        if (typeof v !== 'string' || (!UID_RE.test(k) && !site)) { err('spelling.format', p, 'A name key is a uid or uid:path; its value is a string.'); continue; }
        if (site && !v11) { err('spelling.format', p, 'A path name key needs spelling schema 1.1.0.'); continue; }
        if (known && (site ? nameSiteNode(ctx.module, k) === undefined : !known.has(k))) err('spelling.anchor', p, `${k} names no element of the module.`);
      }
    }
  }

  const check = spellingChecks(err, ctx.profile, v11, ctx.registry);
  check.rules(sc.rules, 'rules');
  check.layoutRules(sc.layoutRules, 'layoutRules');
  check.bindings(sc.bindings, 'bindings');

  /** @param {any} s @param {string} p @returns {SpellingSite|null} */
  const site = (s, p) => {
    if (!UID_RE.test(String(s.at))) { err('spelling.format', `${p}/at`, 'A site is anchored at a recorded uid.'); return null; }
    if (s.path !== undefined && (typeof s.path !== 'string' || !ROLE_PATH_RE.test(s.path))) { err('spelling.format', `${p}/path`, 'path is a role path such as body/0/args/1.'); return null; }
    if (!ctx.module) return null;
    const loc = locateSite(ctx.module, s.at, s.path);
    if (!loc) { err('spelling.anchor', p, `No op at ${s.at}${s.path ? `/${s.path}` : ''}.`); return null; }
    return ctx.features ? { ...loc, features: ctx.features(loc) } : loc;
  };
  /** @param {string} key @param {(x: any, p: string) => void} each */
  const list = (key, each) => {
    if (sc[key] === undefined) return;
    if (!Array.isArray(sc[key])) { err('spelling.format', key, `${key} is a list.`); return; }
    sc[key].forEach((/** @type {any} */ x, /** @type {number} */ i) => (isObj(x) ? each(x, `${key}/${i}`) : err('spelling.format', `${key}/${i}`, 'An entry is an object with a site.')));
  };
  list('deviations', (x, p) => {
    const absent = x.absent !== undefined;
    if (absent && !v11) err('spelling.format', `${p}/absent`, 'An absent deviation needs spelling schema 1.1.0.');
    if (absent ? x.absent !== true || x.value !== undefined : x.value === undefined) err('spelling.format', p, 'A deviation is {at, path?, form, value} or {at, path?, form, absent: true}.');
    const formOk = check.form(x.form, `${p}/form`);
    if (formOk && !absent && x.value !== undefined) check.value(x.form, x.value, `${p}/value`);
    const loc = site(x, p);
    if (!loc || !ctx.profile) return;
    const on = ctx.profile.forms?.[x.form]?.on;
    if (formOk && Array.isArray(on) && !on.some((/** @type {string} */ s) => s === loc.op || s === `decl:${loc.kind}` && !loc.op || (s.endsWith('.*') && loc.dialect?.startsWith(s.slice(0, -2))))) { err('spelling.unprinted', p, `The printer reads ${x.form} only on ${on.join(', ')}; this site is ${loc.op ?? `a ${loc.kind} declaration`}.`); return; }
    const resolved = resolveForm(ctx.profile, x.form, loc, sc);
    if (absent ? resolved === undefined : same(resolved, x.value)) err('spelling.redundant', p, absent ? `The profile gives ${x.form} no value here already.` : `The profile already gives ${x.form} = ${JSON.stringify(x.value)} here; a sidecar records deviations only.`);
  });
  list('layout', (x, p) => {
    if (!LAYOUT_KINDS.includes(x.kind)) err('spelling.format', `${p}/kind`, `A layout fact is one of ${LAYOUT_KINDS.join(', ')}.`);
    if (x.kind === 'comment' && typeof x.text !== 'string') err('spelling.format', `${p}/text`, 'A comment carries its text.');
    if (x.edge !== undefined && !['before', 'after', 'inside'].includes(x.edge)) err('spelling.format', `${p}/edge`, 'edge is before, after or inside.');
    if (x.count !== undefined && (!Number.isInteger(x.count) || x.count < 0)) err('spelling.format', `${p}/count`, 'count is a non-negative integer.');
    const loc = site(x, p);
    if (!ctx.profile) return;
    if (x.kind === 'blank' && loc && x.edge !== 'inside') {
      const want = resolveLayout(ctx.profile, loc, x.edge ?? 'before', sc);
      if (want !== undefined && want === (x.count ?? 1)) err('spelling.redundant', p, `The layout rules already give ${want} blank line(s) here.`);
    }
    const policy = ctx.profile.layout?.[x.kind];
    if ((x.kind === 'expanded' || x.kind === 'collapsed') && (policy === 'regenerate' || policy === 'formatter') && ctx.regenerates && !ctx.regenerates(x)) err('spelling.redundant', p, `Regenerating without this ${x.kind} fact gives the same formatted output; it is implied.`);
  });
  list('residue', (x, p) => {
    if (typeof x.text !== 'string' || typeof x.hash !== 'string') err('spelling.format', p, 'A residue hunk is {at, path?, text, hash}.');
    site(x, p);
  });
  return findings;
}

/**
 * Spelling facts by kind. `total` is the density numerator (facts per thousand lines): deviations, layout facts,
 * residue, module rules and module binding overrides, one each. Names are counted apart and never in `total`.
 * @param {any} sc
 */
export function spellingFacts(sc) {
  const count = (/** @type {any} */ x) => (Array.isArray(x) ? x.length : 0);
  const keys = (/** @type {any} */ x) => (isObj(x) ? Object.keys(x).length : 0);
  const names = keys(sc?.names), deviations = count(sc?.deviations), layout = count(sc?.layout), residue = count(sc?.residue);
  const rules = count(sc?.rules) + count(sc?.layoutRules);
  const bindings = keys(sc?.bindings?.ops) + keys(sc?.bindings?.entries) + keys(sc?.bindings?.types);
  return { names, deviations, layout, residue, rules, bindings, total: deviations + layout + residue + rules + bindings };
}
