// The component graph helpers of the structural claims: selections, kind filters, paths and cycles.

import { DEPENDENCY_CLASSES } from '../interactions.js';
import { selectComponents } from '../query.js';
import { list } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').Outcome} Outcome */

/**
 * Select components and return their ids; also reports an empty selection.
 * @param {Model} model @param {any} selector
 */
export function select(model, selector) {
  return selectComponents(model, selector).map((c) => c.id);
}

/**
 * Validate the `kinds` and `where` parameters. Returns {kinds, where} or {error}.
 * @param {Model} model @param {any} ev
 * @returns {{kinds: string[]|null, classes: string[]|null, where: {property: string, values: string[]}|null} | {error: string}}
 */
export function checkKinds(model, ev) {
  const w = checkWhere(model, ev.where);
  if ('error' in w) return w;
  const cl = checkClasses(ev.classes);
  if ('error' in cl) return cl;
  const kinds = ev.kinds;
  if (kinds === undefined) return { kinds: null, classes: cl.classes, where: w.where };
  if (!Array.isArray(kinds) || !kinds.every((k) => typeof k === 'string')) return { error: 'The "kinds" parameter is not a list of relationship kind names.' };
  if (!kinds.length) return { error: 'The "kinds" parameter lists no relationship kind, so nothing can be followed.' };
  const unknown = kinds.filter((k) => !Object.hasOwn(model.meta.relationshipKinds, k));
  if (unknown.length) return { error: `Unknown relationship kind${unknown.length === 1 ? '' : 's'} ${list(unknown.map((k) => `"${k}"`))}; a misspelt kind would make the check pass vacuously.` };
  return { kinds, classes: cl.classes, where: w.where };
}

/**
 * Validate the `classes` parameter: dependency classes (static, runtime, none) the followed relationships' kinds
 * must have. An unknown class is an error: a misspelt class would empty the graph and pass vacuously.
 * @param {any} classes
 * @returns {{classes: string[]|null} | {error: string}}
 */
function checkClasses(classes) {
  if (classes === undefined) return { classes: null };
  if (!Array.isArray(classes) || !classes.length || !classes.every((c) => typeof c === 'string')) return { error: 'The "classes" parameter is not a list of one or more dependency classes (static, runtime, none).' };
  const unknown = classes.filter((c) => !DEPENDENCY_CLASSES.includes(/** @type {any} */ (c)));
  if (unknown.length) return { error: `Unknown dependency class${unknown.length === 1 ? '' : 'es'} ${list(unknown.map((c) => `"${c}"`))}; the classes are ${DEPENDENCY_CLASSES.join(', ')}.` };
  return { classes };
}

/**
 * Validate a `where` filter on relationship properties. A value no relationship
 * carries is an error: a misspelt value would empty the graph and pass vacuously.
 * @param {Model} model @param {any} where
 * @returns {{where: {property: string, values: string[]}|null} | {error: string}}
 */
function checkWhere(model, where) {
  if (where === undefined) return { where: null };
  if (!where || typeof where !== 'object' || typeof where.property !== 'string' || !Array.isArray(where.values) || !where.values.length || !where.values.every((/** @type {any} */ x) => typeof x === 'string')) return { error: 'The "where" parameter is not {"property": name, "values": [one or more strings]}.' };
  const carried = new Set((model.byKind.relationship ?? []).map((r) => r.data[where.property]));
  const unknown = where.values.filter((x) => !carried.has(x));
  if (unknown.length) return { error: `No relationship has ${where.property} ${list(unknown.map((x) => `"${x}"`))}; a misspelt value would make the check pass vacuously.` };
  return { where: { property: where.property, values: where.values } };
}

/** @param {string[]|null} kinds @param {{property: string, values: string[]}|null} [where] @param {string[]|null} [classes] */
export const kindsText = (kinds, where, classes) => (kinds ? `kinds ${kinds.join(', ')}` : 'all kinds') + (classes ? ` of class ${classes.join(' or ')}` : '') + (where ? ` with ${where.property} ${where.values.join(' or ')}` : '');

/** @param {Map<string, {to: string, rel: string}[]>} g */
export const edgeCount = (g) => [...g.values()].reduce((n, es) => n + es.length, 0);

/**
 * Shortest directed path (at least one relationship) from `source` to any node
 * accepted by `isTarget`, never entering a blocked node. The result alternates
 * component and relationship ids. The source itself is a valid end only when
 * it is reached again through at least one relationship.
 * @param {Map<string, {to: string, rel: string}[]>} g
 * @param {string} source @param {(id: string) => boolean} isTarget @param {(id: string) => boolean} [blocked]
 * @returns {string[]|null}
 */
export function findPath(g, source, isTarget, blocked) {
  const visited = new Set([source]);
  /** @type {Map<string, {from: string, rel: string}>} */
  const pred = new Map();
  const queue = [source];
  for (let qi = 0; qi < queue.length; qi++) {
    const u = queue[qi];
    for (const e of g.get(u) ?? []) {
      const v = e.to;
      if (blocked?.(v)) continue;
      if (isTarget(v)) {
        const path = [e.rel, v];
        let node = u;
        for (;;) {
          path.unshift(node);
          if (node === source) break;
          const p = /** @type {{from: string, rel: string}} */ (pred.get(node));
          path.unshift(p.rel);
          node = p.from;
        }
        return path;
      }
      if (visited.has(v)) continue;
      visited.add(v);
      pred.set(v, { from: u, rel: e.rel });
      queue.push(v);
    }
  }
  return null;
}

/** Component and relationship ids of a path, split. @param {string[]} path */
export const pathRels = (path) => path.filter((_, i) => i % 2 === 1);

/**
 * A result with the relationship query footprint it read.
 * @param {Outcome} r @param {import('../footprints.js').RelationshipQuery} query
 */
export function withQuery(r, query) {
  return /** @type {Outcome} */ ({ ...r, query });
}

/** @param {Map<string, {to: string, rel: string}[]>} g @returns {string[]|null} */
export function findCycle(g) {
  /** @type {Map<string, number>} */
  const state = new Map();
  /** @type {string[]} */
  const nodes = [];
  /** @type {string[]} */
  const rels = [];
  /** @type {string[]|null} */
  let found = null;
  /** @param {string} u */
  const visit = (u) => {
    state.set(u, 1);
    nodes.push(u);
    for (const e of g.get(u) ?? []) {
      if (found) return;
      const s = state.get(e.to);
      if (s === 1) {
        const i = nodes.indexOf(e.to);
        /** @type {string[]} */
        const path = [];
        for (let j = i; j < nodes.length - 1; j++) path.push(nodes[j], rels[j]);
        path.push(nodes[nodes.length - 1], e.rel, e.to);
        found = path;
        return;
      }
      if (s === undefined) {
        rels.push(e.rel);
        visit(e.to);
        rels.pop();
      }
    }
    nodes.pop();
    state.set(u, 2);
  };
  for (const id of g.keys()) {
    if (found) break;
    if (!state.has(id)) visit(id);
  }
  return found;
}
