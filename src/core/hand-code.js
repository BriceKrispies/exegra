// Generation-gap realisation: a hand-written file stays in the repository and a handFile entity refers to it by
// path, hash and the elements it implements and references by uid. An importer supplies those facts; Exegra checks them.

import { identityTable, resolveElement, spellingTable } from './identity.js';
import { componentOf, ancestorsOf, moduleDeclarations } from './query.js';
import { kindClass } from './interactions.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */
/** @typedef {import('./identity.js').Element} Element */

export const HAND_KIND = 'handFile';
const HASH_RE = /^sha256:[0-9a-f]{64}$/;

/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);

/** A path as a ledger and a hand file write it: forward slashes, no leading ./ . @param {string} p */
export const normalPath = (p) => String(p).replace(/\\/g, '/').replace(/^\.\//, '');

/** Whether a path is one a hand file or ledger may name: relative, no .. segment. @param {string} p */
export const relativePathProblem = (p) => {
  const n = normalPath(p);
  if (!n || n.startsWith('/') || /^[A-Za-z]:/.test(n)) return 'is not relative to the repository root';
  if (n.split('/').includes('..')) return 'leaves the repository root';
  if (n.endsWith('/')) return 'names a directory';
  return null;
};

/**
 * The component an element belongs to: a component itself, a port's owner, a contract's implementedBy, a record's
 * owner, a machine's subject (and its states' and transitions'), a module element's declaring component; a member
 * belongs to its entity's component. Undefined for shared elements.
 * @param {Model} model @param {string} entityId @returns {string|undefined}
 */
export function owningComponent(model, entityId) {
  const c = componentOf(model, entityId);
  if (c) return c.id;
  const e = model.entities.get(entityId);
  if (!e) return undefined;
  const via = e.kind === 'contract' ? e.data.implementedBy : e.kind === 'record' ? e.data.owner : e.kind === 'behavior' ? e.data.subject : undefined;
  if (typeof via === 'string') return componentOf(model, via)?.id;
  if ((e.kind === 'state' || e.kind === 'transition') && e.owner) return owningComponent(model, e.owner);
  return undefined;
}

/**
 * Whether code of component `from` may reach `to`: itself, its ancestors and descendants, and the target (or a
 * target ancestor) of a dependency relationship from it or an ancestor. Not transitive, as layering means.
 * @param {Model} model @param {string} from @param {string} to
 */
export function mayReach(model, from, to) {
  const up = [from, ...ancestorsOf(model, from)];
  const toUp = [to, ...ancestorsOf(model, to)];
  if (up.includes(to) || toUp.includes(from)) return true;
  const toSet = new Set(toUp);
  for (const r of model.byKind.relationship ?? []) {
    if (kindClass(model.meta, r.data.kind) === 'none') continue;
    const a = componentOf(model, r.data.from)?.id;
    const b = componentOf(model, r.data.to)?.id;
    if (a && b && up.includes(a) && toSet.has(b)) return true;
  }
  return false;
}

/**
 * What a hand file implements, resolved: elements by uid (or site), and module elements by module:<path>.
 * @param {Model} model @param {any} ref
 * @returns {{site: string, component: string|undefined}|undefined}
 */
function implemented(model, ref) {
  if (typeof ref !== 'string') return undefined;
  if (ref.startsWith('module:')) {
    const d = moduleDeclarations(model).find((m) => m.id === ref);
    return d ? { site: ref, component: d.component } : undefined;
  }
  const el = resolveElement(model, ref);
  return el ? { site: el.site, component: owningComponent(model, el.entity) } : undefined;
}

/**
 * The rules above.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkHandFiles(model) {
  const files = model.byKind[HAND_KIND] ?? [];
  if (!files.length) return [];
  /** @type {Diagnostic[]} */
  const out = [];
  /** @param {string} code @param {Entity} e @param {string} message @param {(string|number)[]} at @param {'error'|'warning'} [severity] */
  const report = (code, e, message, at, severity = 'error') => out.push({ code, severity, message, entityId: e.id, loc: e.loc, path: [...e.path, ...at] });
  const t = identityTable(model);
  const sp = spellingTable(model);
  /** @type {Map<string, string>} */
  const byPath = new Map();
  for (const h of files) {
    const p = typeof h.data.path === 'string' ? normalPath(h.data.path) : '';
    const bad = relativePathProblem(p);
    if (bad) report('hand.path', h, `Hand file "${h.id}": path "${h.data.path}" ${bad}.`, ['path']);
    else if (byPath.has(p)) report('hand.path', h, `Hand files "${byPath.get(p)}" and "${h.id}" both name ${p}; a file is realised once.`, ['path']);
    else byPath.set(p, h.id);
    if (!HASH_RE.test(String(h.data.hash))) report('hand.hash', h, `Hand file "${h.id}": hash ${JSON.stringify(h.data.hash)} is not "sha256:" and 64 lower-case hex digits.`, ['hash']);
    /** @type {Set<string>} */
    const owners = new Set();
    list(h.data.implements).forEach((ref, i) => {
      const r = implemented(model, ref);
      if (!r) report('hand.implements', h, `Hand file "${h.id}" implements ${JSON.stringify(ref)}, which is neither the uid of an element nor a declared module.`, ['implements', i]);
      else if (r.component) owners.add(r.component);
    });
    list(h.data.references).forEach((ref, i) => {
      const uid = ref && typeof ref === 'object' ? ref.element : ref;
      const els = typeof uid === 'string' ? t.byUid.get(uid) : undefined;
      if (!els || els.length !== 1) {
        report('hand.reference', h, `Hand file "${h.id}" references ${JSON.stringify(uid)}, which is not the uid of an element${typeof uid === 'string' && t.bySite.has(uid) ? ` (it is a site: refer to ${t.bySite.get(uid)?.uid})` : ''}.`, ['references', i]);
        return;
      }
      const el = els[0];
      const target = owningComponent(model, el.entity);
      if (target && owners.size && ![...owners].some((o) => mayReach(model, o, target))) {
        report('hand.reference-forbidden', h, `Hand file "${h.id}" (of ${[...owners].join(', ')}) references "${el.site}" of ${target}, which ${owners.size > 1 ? 'none of them' : 'it'} may reach: declare a relationship to ${target} or move the code.`, ['references', i]);
      }
      const as = ref && typeof ref === 'object' ? ref.as : undefined;
      if (typeof as === 'string') {
        const s = /** @type {any} */ (sp.get(el.site));
        const now = [...Object.values(s.forms), ...Object.values(s.targets), el.name];
        if (!now.includes(as)) report('hand.reference-stale', h, `Hand file "${h.id}" refers to "${el.site}" as ${as}, which is no longer one of its spellings (${[...new Set(now)].join(', ')}): update ${h.data.path}.`, ['references', i, 'as'], 'warning');
      }
    });
  }
  return out;
}

/**
 * The hand-file references a rename of an element leaves to update in code: each reference to its uid whose
 * spelling was one of the old spellings, with the spelling it has now in the same form or target.
 * @param {Model} model the model before the rename @param {string} uid
 * @param {Record<string, [string, string]>} spellings form or target -> [before, after]
 */
export function handReferencesToUpdate(model, uid, spellings) {
  /** @type {{handFile: string, path: string, as: string|null, now: string|null}[]} */
  const out = [];
  for (const h of model.byKind[HAND_KIND] ?? []) {
    for (const ref of list(h.data.references)) {
      const u = ref && typeof ref === 'object' ? ref.element : ref;
      if (u !== uid) continue;
      const as = ref && typeof ref === 'object' && typeof ref.as === 'string' ? ref.as : null;
      const hit = as === null ? undefined : Object.values(spellings).find(([b]) => b === as);
      out.push({ handFile: h.id, path: String(h.data.path), as, now: hit ? hit[1] : null });
    }
  }
  return out;
}
