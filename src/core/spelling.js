// Spelling rules: the forms every name is written in, derived from its words (docs/model-and-format.md,
// "Identity and spelling"). A name's words are split at - _ spaces and lower-to-upper changes; each form writes
// the same words, so two names with the same words have the same spelling in every form. camel and pascal keep a _
// between two words that meet as digits, so digit runs stay apart (sec1_1 is not sec11).
//
// Targets are named places a generator writes names (wire, table, column, code, and any the specification
// declares in system.generation.spelling.targets); each takes one form, and an element may override its spelling
// for a target in its identity record (src/core/identity.js). wireCase, binding.case, storageNaming, codeName,
// column.name and storage.table are read as the built-in targets' rules and overrides, so the targets agree with
// what the existing generators emit.

/** @typedef {import('./types.js').Model} Model */

export const FORMS = Object.freeze(['camel', 'pascal', 'snake', 'kebab', 'screaming']);
/** Forms a target may take: the five, and the name exactly as written. */
export const TARGET_FORMS = Object.freeze([...FORMS, 'as-written']);
export const BUILTIN_TARGETS = Object.freeze(['wire', 'table', 'column', 'code']);
const TARGET_RE = /^[a-z][a-z0-9-]*$/;

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);

/**
 * The words of a name, lower case.
 * @param {string} name @returns {string[]}
 */
export function wordsOf(name) {
  return String(name)
    .replace(/([a-z0-9])([A-Z])/g, '$1 $2')
    .replace(/([A-Z]+)([A-Z][a-z])/g, '$1 $2')
    .split(/[\s_-]+/)
    .filter(Boolean)
    .map((w) => w.toLowerCase());
}

/** @param {string} w */
const cap = (w) => w.charAt(0).toUpperCase() + w.slice(1);

/**
 * Joins cased words, keeping a _ between two digit runs so that sec-1-1 (sec1_1) and sec-11 (sec11) stay apart.
 * @param {string[]} w @returns {string}
 */
const joinCased = (w) => w.reduce((acc, x, i) => acc + (i && /[0-9]$/.test(w[i - 1]) && /^[0-9]/.test(x) ? '_' : '') + x, '');

/**
 * A name written in a form.
 * @param {string} name @param {string} form one of TARGET_FORMS
 * @returns {string}
 */
export function spell(name, form) {
  if (form === 'as-written') return String(name);
  const w = wordsOf(name);
  switch (form) {
    case 'camel': return joinCased(w.map((x, i) => (i ? cap(x) : x)));
    case 'pascal': return joinCased(w.map(cap));
    case 'snake': return w.join('_');
    case 'kebab': return w.join('-');
    case 'screaming': return w.join('_').toUpperCase();
    default: throw new Error(`Unknown spelling form "${form}".`);
  }
}

/** Every form of a name. @param {string} name @returns {Record<string, string>} */
export function formsOf(name) {
  /** @type {Record<string, string>} */
  const out = {};
  for (const f of FORMS) out[f] = spell(name, f);
  return out;
}

/** The form a wire case names (system.generation.wireCase, binding.case, type.wireCase). @param {any} wireCase */
export function wireForm(wireCase) {
  return wireCase === 'snake_case' ? 'snake' : wireCase === 'camelCase' ? 'camel' : 'as-written';
}

/** @param {Model} model */
const generationOf = (model) => {
  const g = model.system?.data?.generation;
  return isObj(g) ? g : {};
};

/**
 * The targets the specification declares beside the built-in ones: system.generation.spelling.targets,
 * {name: form}.
 * @param {Model} model @returns {Record<string, string>}
 */
export function declaredTargets(model) {
  const s = generationOf(model).spelling;
  const t = isObj(s) && isObj(s.targets) ? s.targets : {};
  /** @type {Record<string, string>} */
  const out = {};
  for (const [k, v] of Object.entries(t)) if (typeof v === 'string' && TARGET_FORMS.includes(v) && !BUILTIN_TARGETS.includes(k)) out[k] = v;
  return out;
}

/** Every target name an override may name. @param {Model} model */
export function targetNames(model) {
  return [...BUILTIN_TARGETS, ...Object.keys(declaredTargets(model)).filter((k) => !BUILTIN_TARGETS.includes(k))];
}

/**
 * Problems with system.generation.spelling: targets are {name: form}, a name is lower-case words, a form one of
 * TARGET_FORMS, and a built-in target is not redeclared.
 * @param {Model} model @returns {import('./types.js').Diagnostic[]}
 */
export function checkSpellingRules(model) {
  const s = generationOf(model).spelling;
  if (s === undefined) return [];
  /** @type {import('./types.js').Diagnostic[]} */
  const out = [];
  const sys = model.system;
  /** @param {string} message @param {(string|number)[]} at */
  const err = (message, at) => out.push({ code: 'generation.spelling', severity: 'error', message, entityId: sys.id, loc: sys.loc, path: [...sys.path, 'generation', 'spelling', ...at] });
  if (!isObj(s)) { err('system.generation.spelling is {targets: {<name>: <form>}}.', []); return out; }
  for (const k of Object.keys(s)) if (k !== 'targets') err(`system.generation.spelling has no member "${k}"; it is {targets}.`, [k]);
  if (s.targets === undefined) return out;
  if (!isObj(s.targets)) { err('spelling.targets is an object {<target>: <form>}.', ['targets']); return out; }
  for (const [k, v] of Object.entries(s.targets)) {
    if (!TARGET_RE.test(k)) err(`Spelling target "${k}" is lower-case words joined by hyphens.`, ['targets', k]);
    if (BUILTIN_TARGETS.includes(k)) err(`Spelling target "${k}" is built in; its rule comes from ${k === 'wire' ? 'wireCase' : k === 'code' ? 'codeName' : 'storageNaming'}.`, ['targets', k]);
    if (typeof v !== 'string' || !TARGET_FORMS.includes(v)) err(`Spelling target "${k}" takes one of ${TARGET_FORMS.join(', ')}, not ${JSON.stringify(v)}.`, ['targets', k]);
  }
  return out;
}
