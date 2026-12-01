// Lean theorem checks: which theorems the claims name, and the source stamp a recorded check is compared with.

import { methodEvaluation } from '../claim-methods.js';
import { theoremKey } from '../facts.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').Stamps} Stamps */

/**
 * The current source stamp a theorem check is compared with: the package's hash, or formal/'s.
 * @param {Stamps|null|undefined} stamps @param {any} ev
 */
export function leanStamp(stamps, ev) {
  if (typeof ev?.package === 'string' && ev.package) return stamps?.lean && Object.hasOwn(stamps.lean, ev.package) ? stamps.lean[ev.package] : null;
  return stamps?.formal;
}

/**
 * The theorems the lean-theorem claims of a model name, with the implementation constants each must
 * be about and the theorem that supersedes it (`supersedes`, when a claim names one): what
 * tools/lean-theorems.js is asked to check.
 * @param {Model} model
 * @returns {{theorem: string, about: string[], supersedes?: string, package?: string}[]}
 */
export function theoremRequests(model) {
  /** @type {Map<string, {theorem: string, package?: string, about: Set<string>, supersedes?: string}>} */
  const by = new Map();
  for (const c of model.byKind.claim ?? []) {
    const ev = c.data.evaluate;
    if (!ev || !methodEvaluation(ev.method)?.theorem || typeof ev.theorem !== 'string' || !ev.theorem) continue;
    const key = theoremKey(ev);
    /** @type {{theorem: string, package?: string, about: Set<string>, supersedes?: string}} */
    const entry = by.get(key) ?? { theorem: ev.theorem, ...(typeof ev.package === 'string' && ev.package ? { package: ev.package } : {}), about: new Set() };
    for (const a of Array.isArray(ev.about) ? ev.about : []) if (typeof a === 'string') entry.about.add(a);
    if (typeof ev.supersedes === 'string' && ev.supersedes && !entry.supersedes) entry.supersedes = ev.supersedes;
    by.set(key, entry);
  }
  return [...by.values()].map((e) => ({ theorem: e.theorem, about: [...e.about].sort(), ...(e.supersedes ? { supersedes: e.supersedes } : {}), ...(e.package ? { package: e.package } : {}) }));
}
