// Structural claims: checks over the component graph and the declarations of the model.

import { componentGraph, selectComponents, hierarchyIds, hierarchyOf, cutMap, elementsOf } from '../query.js';
import { abstractionInvariants, ABSTRACTION_INVARIANTS } from '../abstraction.js';
import { extractionOf, reconcile, STATIC_ONLY } from '../extraction.js';
import { evaluateDataClaim } from '../data-model.js';
import { atLevel, levelNoRelationship, levelReachable, levelOnlyVia, levelAcyclic } from './at-cut.js';
import { select, checkKinds, kindsText, edgeCount, findPath, pathRels, withQuery, findCycle } from './graph.js';
import { inconclusive } from './outcome.js';
import { unique, list, plural } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').Outcome} Outcome */

/**
 * The evaluator of each method of the families structural and data-model (claim-methods.js).
 * @type {Record<string, (model: Model, ev: any) => Outcome>}
 */
export const STRUCTURAL_EVALUATORS = {
  'no-relationship': noRelationship,
  reachable,
  'only-via': onlyVia,
  'has-port': hasPort,
  'property-defined': propertyDefined,
  acyclic,
  'data-model': evaluateDataClaim,
  'implementation-language': implementationLanguage,
  'abstraction-well-formed': abstractionWellFormed,
  'abstraction-invariants': invariantsHold,
  'extraction-reconciled': extractionReconciled,
};

/** @param {Model} model @param {any} ev @returns {Outcome} */
export function evaluateStructural(model, ev) {
  if (Object.hasOwn(STRUCTURAL_EVALUATORS, ev.method)) return STRUCTURAL_EVALUATORS[ev.method](model, ev);
  throw new Error(`No structural evaluator for "${ev.method}".`);
}

/**
 * The declared relationships agree with the extracted facts attached to the model (src/core/extraction.js): no
 * declared static dependency inside the extraction surface that extraction also finds (redundant), misses
 * (unwitnessed), finds the other way (direction) or finds only dynamically (kind), and no file of the facts
 * belongs to no module element. An extracted dependency with no declared counterpart is not a discrepancy: it is the
 * dependency. Decided by the model and the facts; the facts' own freshness against the tree is the assumption
 * extracted-facts-current, recorded by verify.
 * @param {Model} model @returns {Outcome}
 */
function extractionReconciled(model) {
  const x = extractionOf(model);
  if (!x) return inconclusive('Nothing was checked: no extracted facts are attached to this model.', 'No fact file (specs/<project>/extracted/facts.json, written by tools/extract.js) is attached, so there is nothing to reconcile the declarations with. It is not reported as verified.');
  const rec = reconcile(model);
  const bad = rec.diagnostics.filter((d) => d.severity === 'warning' && d.code !== 'reconcile.observed-undeclared');
  const files = x.facts.files.length;
  const scope = `Reconciled ${plural(x.edges.length, 'extracted relationship', 'extracted relationships')} between module elements (${plural(files, 'file', 'files')} read by ${x.facts.extractor.id} ${x.facts.extractor.version}) with the ${plural(rec.summary.declaredRelationships, 'declared relationship', 'declared relationships')} at this model revision. ${STATIC_ONLY} Runtime wiring (invokes, notifies, composes, ...) is declared and is not compared with it.`;
  if (!bad.length) return { outcome: 'pass', scope, selected: [], explanation: `No declared static dependency inside the extraction surface is redundant, unwitnessed, reversed or of another kind than extraction finds, and every extracted file belongs to a module element (${rec.summary.declaredStaticInSurface} declared static dependencies inside the surface).` };
  return { outcome: 'fail', scope, selected: [], explanation: `${bad[0].message}${bad.length > 1 ? ` ${bad.length - 1} more discrepancies follow.` : ''}`, counterexample: { summary: bad.slice(0, 5).map((d) => d.message).join(' '), entities: bad.map((d) => d.relationship).filter((x) => typeof x === 'string') } };
}

/**
 * Every listed hierarchy is laminar and acyclic and every listed cut is an antichain covering every element,
 * with an abstraction map that sends each element at or below it to exactly one block (query.js).
 * @param {Model} model @param {any} ev @returns {Outcome}
 */
function abstractionWellFormed(model, ev) {
  const hierarchies = Array.isArray(ev.hierarchies) ? ev.hierarchies.filter((/** @type {any} */ h) => typeof h === 'string') : hierarchyIds(model);
  const cuts = Array.isArray(ev.cuts) ? ev.cuts.filter((/** @type {any} */ c) => typeof c === 'string') : (model.byKind.cut ?? []).map((c) => c.id);
  const elements = elementsOf(model);
  /** @type {string[]} */
  const faults = [];
  /** @type {Set<string>} */
  const offending = new Set();
  for (const hid of hierarchies) {
    const h = hierarchyOf(model, hid);
    if (!h) { faults.push(`"${hid}" is not a hierarchy`); continue; }
    for (const p of h.problems) { faults.push(p.message); offending.add(p.element); }
    // A parent relation that is a forest: every element at most one parent, every parent an element.
    for (const [e, p] of h.parent) if (!elements.has(p)) { faults.push(`"${e}" has parent "${p}", which is not an element`); offending.add(e); }
  }
  for (const cid of cuts) {
    const m = cutMap(model, cid);
    if (!m) { faults.push(`"${cid}" is not a cut of a known hierarchy`); continue; }
    for (const p of m.problems) { faults.push(`cut "${cid}": ${p.message}`); offending.add(p.element); }
    // alpha_C is total on every element at or below the cut, onto the blocks, and fixes each block.
    const blocks = new Set(m.blocks);
    const opened = new Set(m.expanded);
    for (const e of elements.keys()) {
      const b = m.map.get(e);
      if (opened.has(e)) { if (b !== undefined) { faults.push(`cut "${cid}" maps "${e}", which it opens`); offending.add(e); } continue; }
      if (b === undefined || !blocks.has(b)) { faults.push(`cut "${cid}" maps "${e}" to no block`); offending.add(e); }
    }
    for (const b of blocks) if (m.map.get(b) !== b) { faults.push(`cut "${cid}" does not fix its block "${b}"`); offending.add(b); }
  }
  const scope = `Checked ${plural(hierarchies.length, 'hierarchy', 'hierarchies')} (${hierarchies.join(', ')}) over ${plural(elements.size, 'element', 'elements')} and ${plural(cuts.length, 'cut', 'cuts')}${cuts.length ? ` (${cuts.join(', ')})` : ''} at this model revision, module elements derived from implementation.modules.`;
  const selected = [...hierarchies.filter((h) => model.entities.has(h)), ...cuts];
  if (!faults.length) return { outcome: 'pass', scope, selected, explanation: `Every hierarchy is laminar and acyclic, every module element has exactly one owner, and each cut is an antichain covering every element whose abstraction map sends each element at or below it to exactly one block.` };
  const entities = [...offending].filter((e) => model.entities.has(e));
  return { outcome: 'fail', scope, selected, explanation: `${faults.length} ${faults.length === 1 ? 'fault' : 'faults'}: ${faults.slice(0, 5).join('; ')}${faults.length > 5 ? '; ...' : ''}.`, counterexample: { summary: faults.slice(0, 3).join('; '), entities } };
}

/**
 * The invariants of an abstraction hold on the derived models of the listed cuts (abstraction.js).
 * @param {Model} model @param {any} ev @returns {Outcome}
 */
function invariantsHold(model, ev) {
  const cuts = Array.isArray(ev.cuts) ? ev.cuts.filter((/** @type {any} */ c) => typeof c === 'string') : typeof ev.cuts === 'string' ? [ev.cuts] : (model.byKind.cut ?? []).map((c) => c.id);
  const names = Array.isArray(ev.invariants) ? ev.invariants : Object.keys(ABSTRACTION_INVARIANTS);
  const unknown = names.filter((/** @type {any} */ n) => !Object.hasOwn(ABSTRACTION_INVARIANTS, n));
  if (unknown.length) return inconclusive('Nothing was checked.', `Unknown invariant${unknown.length === 1 ? '' : 's'} ${list(unknown.map((/** @type {string} */ n) => `"${n}"`))}; the invariants are ${Object.keys(ABSTRACTION_INVARIANTS).join(', ')}.`, cuts);
  if (!cuts.length) return inconclusive('Nothing was checked: no cut is listed or declared.', 'Without a cut there is no derived model to check, so the invariants would hold vacuously. It is not reported as verified.', [], true);
  const r = abstractionInvariants(model, cuts, names);
  const selected = cuts.filter((c) => model.entities.has(c));
  const pairs = names.includes('functoriality') ? `, over ${plural(r.pairs.length, 'comparable pair', 'comparable pairs')} of cuts` : '';
  const scope = `Checked ${list(names.map((/** @type {string} */ n) => `"${n}"`))} on the derived models of ${plural(cuts.length, 'cut', 'cuts')} (${cuts.join(', ')}), with kinds as declared and coarsened to the top kinds (${r.interactions} derived interactions in all)${pairs}, recomputed from the relationships at this model revision.`;
  if (names.includes('functoriality') && !r.pairs.length) return inconclusive(scope, 'No two of the listed cuts are comparable (one refining the other), so functoriality had nothing to compare. It is not reported as verified.', selected);
  const bad = Object.entries(r.faults).filter(([, f]) => f.length);
  if (!bad.length) return { outcome: 'pass', scope, selected, explanation: names.map((/** @type {string} */ n) => /** @type {any} */ (ABSTRACTION_INVARIANTS)[n]).join(' ') };
  const all = bad.flatMap(([n, f]) => f.map((x) => `${n}: ${x}`));
  return { outcome: 'fail', scope, selected, explanation: `${plural(all.length, 'fault', 'faults')}: ${all.slice(0, 5).join('; ')}${all.length > 5 ? '; ...' : ''}.`, counterexample: { summary: all.slice(0, 3).join('; '), entities: selected } };
}

/** @param {Model} model @param {any} ev @returns {Outcome} */
function noRelationship(model, ev) {
  const k = checkKinds(model, ev);
  if (ev.cut !== undefined && !('error' in k)) return atLevel(model, ev, k, levelNoRelationship);
  const from = select(model, ev.from);
  const to = select(model, ev.to);
  if ('error' in k) return inconclusive('Nothing was checked.', k.error, [...from, ...to]);
  if (!from.length || !to.length) return inconclusive('Nothing was checked: a selector selected no component.', `The "${from.length ? 'to' : 'from'}" selector selects no component, so "no relationship" would hold vacuously. It is not reported as verified.`, [...from, ...to], true);
  // The scope counts every relationship of the filtered kinds, so the result reads all of them, not only those
  // between the selections.
  return withQuery(noRelationshipLeaf(model, ev, k, from, to), { kinds: k.kinds, classes: k.classes, where: k.where, from: null, to: null });
}

/** @param {Model} model @param {any} ev @param {any} k @param {string[]} from @param {string[]} to @returns {Outcome} */
function noRelationshipLeaf(model, ev, k, from, to) {
  const g = componentGraph(model, { kinds: k.kinds, classes: k.classes, where: k.where });
  const toSet = new Set(to);
  const transitive = ev.transitive === true;
  const scope = `Checked the ${plural(edgeCount(g), 'relationship', 'relationships')} of ${kindsText(k.kinds, k.where, k.classes)} between ${plural(from.length, 'source component', 'source components')} and ${plural(to.length, 'target component', 'target components')}${transitive ? ', following multi-hop paths too,' : ' (direct relationships only)'} at this model revision.`;
  const selected = [...from, ...to];

  /** @type {{rel: string, from: string, to: string}[]} */
  const direct = [];
  for (const f of from) for (const e of g.get(f) ?? []) if (toSet.has(e.to)) direct.push({ rel: e.rel, from: f, to: e.to });
  if (direct.length) {
    const first = direct[0];
    return {
      outcome: 'fail', scope, selected,
      explanation: `Relationship "${first.rel}" leads from "${first.from}" to "${first.to}"${direct.length > 1 ? `, and ${direct.length - 1} more do` : ''}, although no relationship was to exist.`,
      counterexample: { summary: `${plural(direct.length, 'relationship', 'relationships')} from the source to the target set: ${direct.map((d) => d.rel).join(', ')}.`, entities: direct.map((d) => d.rel), path: [first.from, first.rel, first.to] },
    };
  }
  if (transitive) {
    for (const f of from) {
      const path = findPath(g, f, (id) => toSet.has(id));
      if (path) {
        return {
          outcome: 'fail', scope, selected,
          explanation: `A path of ${plural(pathRels(path).length, 'relationship', 'relationships')} leads from "${path[0]}" to "${path[path.length - 1]}": ${path.join(' -> ')}.`,
          counterexample: { summary: `Path ${path.join(' -> ')}.`, entities: pathRels(path), path },
        };
      }
    }
  }
  return { outcome: 'pass', scope, selected, explanation: `No ${transitive ? 'directed path' : 'relationship'} of ${kindsText(k.kinds, k.where, k.classes)} leads from any of the ${from.length} source components to any of the ${to.length} target components.` };
}

/** @param {Model} model @param {any} ev @returns {Outcome} */
function reachable(model, ev) {
  const k = checkKinds(model, ev);
  if (ev.cut !== undefined && !('error' in k)) return atLevel(model, ev, k, levelReachable);
  return withQuery(reachableLeaf(model, ev, k), { kinds: 'error' in k ? null : k.kinds, classes: 'error' in k ? null : k.classes, where: 'error' in k ? null : k.where, from: null, to: null });
}

/** @param {Model} model @param {any} ev @param {any} k @returns {Outcome} */
function reachableLeaf(model, ev, k) {
  const from = select(model, ev.from);
  const to = select(model, ev.to);
  if ('error' in k) return inconclusive('Nothing was checked.', k.error, [...from, ...to]);
  if (!from.length || !to.length) return inconclusive('Nothing was checked: a selector selected no component.', `The "${from.length ? 'to' : 'from'}" selector selects no component, so reachability cannot be decided. It is not reported as verified.`, [...from, ...to]);
  const g = componentGraph(model, { kinds: k.kinds, classes: k.classes, where: k.where });
  const toSet = new Set(to);
  const scope = `Checked directed reachability over the ${plural(edgeCount(g), 'relationship', 'relationships')} of ${kindsText(k.kinds, k.where, k.classes)} from ${plural(from.length, 'source component', 'source components')} to ${plural(to.length, 'target component', 'target components')} at this model revision.`;
  const selected = [...from, ...to];
  const unreachable = from.filter((f) => !findPath(g, f, (id) => toSet.has(id)));
  if (!unreachable.length) return { outcome: 'pass', scope, selected, explanation: `Each of the ${from.length} source components reaches a target component along at least one directed relationship (being a target itself does not count).` };
  return {
    outcome: 'fail', scope, selected,
    explanation: `${list(unreachable.map((c) => `"${c}"`))} ${unreachable.length === 1 ? 'does' : 'do'} not reach any target component along directed relationships of ${kindsText(k.kinds, k.where, k.classes)}.`,
    counterexample: { summary: `Unreachable source ${unreachable.length === 1 ? 'component' : 'components'}: ${unreachable.join(', ')}.`, entities: unreachable },
  };
}

/** @param {Model} model @param {any} ev @returns {Outcome} */
function onlyVia(model, ev) {
  const k = checkKinds(model, ev);
  if (ev.cut !== undefined && !('error' in k)) return atLevel(model, ev, k, levelOnlyVia);
  return withQuery(onlyViaLeaf(model, ev, k), { kinds: 'error' in k ? null : k.kinds, classes: 'error' in k ? null : k.classes, where: 'error' in k ? null : k.where, from: null, to: null });
}

/** @param {Model} model @param {any} ev @param {any} k @returns {Outcome} */
function onlyViaLeaf(model, ev, k) {
  const from = select(model, ev.from);
  const to = select(model, ev.to);
  const via = select(model, ev.via);
  if ('error' in k) return inconclusive('Nothing was checked.', k.error, [...from, ...to, ...via]);
  const empty = !from.length ? 'from' : !to.length ? 'to' : !via.length ? 'via' : null;
  if (empty) return inconclusive('Nothing was checked: a selector selected no component.', `The "${empty}" selector selects no component, so the check would be vacuous. It is not reported as verified.`, [...from, ...to, ...via], true);
  const g = componentGraph(model, { kinds: k.kinds, classes: k.classes, where: k.where });
  const viaSet = new Set(via);
  const toSet = new Set(to);
  const scope = `Checked the ${plural(edgeCount(g), 'relationship', 'relationships')} of ${kindsText(k.kinds, k.where, k.classes)} for directed paths from ${plural(from.length, 'source component', 'source components')} to ${plural(to.length, 'target component', 'target components')} that avoid ${plural(via.length, 'via component', 'via components')} at this model revision.`;
  const selected = [...from, ...to, ...via];
  // A source that is itself a via component starts its paths on the via component: that passes by
  // construction. Only the other sources can show anything, and only if a path exists at all.
  const open = from.filter((f) => !viaSet.has(f));
  if (!open.length) {
    return inconclusive(scope, 'Every source component is also a via component, so every path from them passes through a via component by construction. That shows nothing about the model, and the claim is not reported as verified.', selected, true);
  }
  if (!open.some((f) => findPath(g, f, (id) => toSet.has(id)))) {
    return inconclusive(scope, `No directed path of ${kindsText(k.kinds, null, k.classes)} leads from the source components to any target component, so "every path passes through a via component" holds vacuously. The claim is not reported as verified.`, selected, true);
  }
  for (const f of from) {
    if (viaSet.has(f)) continue;
    const path = findPath(g, f, (id) => toSet.has(id), (id) => viaSet.has(id));
    if (path) {
      return {
        outcome: 'fail', scope, selected,
        explanation: `A path reaches "${path[path.length - 1]}" from "${path[0]}" without passing through any via component: ${path.join(' -> ')}.`,
        counterexample: { summary: `Bypassing path ${path.join(' -> ')}.`, entities: pathRels(path), path },
      };
    }
  }
  return { outcome: 'pass', scope, selected, explanation: `With the ${via.length} via components removed, no source component reaches a target component, so every path from source to target passes through a via component.` };
}

/** @param {Model} model @param {any} ev @returns {Outcome} */
function hasPort(model, ev) {
  const sel = select(model, ev.select);
  if (!sel.length) return inconclusive('Nothing was checked: the selector selected no component.', 'The "select" selector selects no component, so "has port" would hold vacuously. It is not reported as verified.', [], true);
  const wanted = [];
  if (ev.direction !== undefined) wanted.push(`direction ${ev.direction}`);
  if (ev.contract !== undefined) wanted.push(`contract ${ev.contract}`);
  if (ev.name !== undefined) wanted.push(`name ${ev.name}`);
  const what = wanted.length ? `a port with ${wanted.join(', ')}` : 'any port';
  const scope = `Checked the declared ports of ${plural(sel.length, 'component', 'components')} for ${what} at this model revision.`;
  const ports = model.byKind.port ?? [];
  const lacking = sel.filter((id) => !ports.some((p) => p.owner === id
    && (ev.direction === undefined || p.data.direction === ev.direction)
    && (ev.contract === undefined || p.data.contract === ev.contract)
    && (ev.name === undefined || p.data.name === ev.name)));
  if (!lacking.length) return { outcome: 'pass', scope, selected: sel, explanation: `Each of the ${sel.length} selected components declares ${what}.` };
  return {
    outcome: 'fail', scope, selected: sel,
    explanation: `${list(lacking.map((c) => `"${c}"`))} ${lacking.length === 1 ? 'declares' : 'declare'} no matching port (${what}).`,
    counterexample: { summary: `Components without ${what}: ${lacking.join(', ')}.`, entities: lacking },
  };
}

/** @param {Model} model @param {any} ev @returns {Outcome} */
function propertyDefined(model, ev) {
  const comps = selectComponents(model, ev.select);
  if (!comps.length) return inconclusive('Nothing was checked: the selector selected no component.', 'The "select" selector selects no component, so "property defined" would hold vacuously. It is not reported as verified.', [], true);
  const prop = String(ev.property);
  const scope = `Checked the declared property "${prop}" of ${plural(comps.length, 'component', 'components')} at this model revision; only whether a non-empty value is present, not whether it is correct.`;
  const selected = comps.map((c) => c.id);
  const missing = comps.filter((c) => isMissing(lookup(c.data, prop))).map((c) => c.id);
  if (!missing.length) return { outcome: 'pass', scope, selected, explanation: `Each of the ${comps.length} selected components has a non-empty "${prop}".` };
  return {
    outcome: 'fail', scope, selected,
    explanation: `${list(missing.map((c) => `"${c}"`))} ${missing.length === 1 ? 'has' : 'have'} no non-empty "${prop}".`,
    counterexample: { summary: `Components missing "${prop}": ${missing.join(', ')}.`, entities: missing },
  };
}

/**
 * Every selected, implemented component records implementation.language = ev.language.
 * @param {Model} model @param {any} ev @returns {Outcome}
 */
function implementationLanguage(model, ev) {
  const excluded = new Set(ev.exclude === undefined ? [] : selectComponents(model, ev.exclude, { exact: true }).map((c) => c.id));
  const comps = selectComponents(model, ev.select).filter((c) => !excluded.has(c.id) && c.data.implementation && c.data.implementation.status !== 'not-implemented');
  const lang = String(ev.language);
  if (!comps.length) return inconclusive('Nothing was checked: the selector selected no implemented component.', `No implemented component is selected, so "implemented in ${lang}" would hold vacuously.`, [], true);
  const selected = comps.map((c) => c.id);
  const scope = `Checked the declared implementation.language of ${plural(comps.length, 'implemented component', 'implemented components')} at this model revision${excluded.size ? `, leaving out ${plural(excluded.size, 'component', 'components')}` : ''}. The declaration is not compared with the files (the assumption that declarations match the code).`;
  const unknown = comps.filter((c) => typeof c.data.implementation.language !== 'string' || !c.data.implementation.language).map((c) => c.id);
  const other = comps.filter((c) => !unknown.includes(c.id) && c.data.implementation.language !== lang);
  const done = comps.length - unknown.length - other.length;
  const plan = typeof ev.plannedBy === 'string' && ev.plannedBy ? ` Porting the rest is planned (${ev.plannedBy}).` : '';
  if (other.length) {
    /** @type {Record<string, string[]>} */
    const by = {};
    for (const c of other) (by[c.data.implementation.language] ??= []).push(c.id);
    const parts = Object.keys(by).sort().map((l) => `${l}: ${by[l].join(', ')}`);
    return {
      outcome: 'fail', scope, selected,
      explanation: `${done} of ${comps.length} implemented components are ${lang}; ${other.length} are not yet (${parts.join('; ')})${unknown.length ? `, and ${unknown.length} record no language (${unknown.join(', ')})` : ''}.${plan}`,
      counterexample: { summary: `Not yet ${lang}: ${other.map((c) => c.id).join(', ')}.`, entities: other.map((c) => c.id) },
    };
  }
  if (unknown.length) return inconclusive(scope, `${unknown.length} selected components record no implementation.language: ${unknown.join(', ')}.`, selected);
  return { outcome: 'pass', scope, selected, explanation: `All ${comps.length} selected implemented components are ${lang}.` };
}

/** @param {any} data @param {string} dotPath */
function lookup(data, dotPath) {
  let cur = data;
  for (const part of dotPath.split('.')) {
    if (cur === null || typeof cur !== 'object' || !Object.hasOwn(cur, part)) return undefined;
    cur = cur[part];
  }
  return cur;
}

/** @param {any} v */
const isMissing = (v) => v === undefined || v === null || v === '' || (Array.isArray(v) && v.length === 0);

/** @param {Model} model @param {any} ev @returns {Outcome} */
function acyclic(model, ev) {
  const k = checkKinds(model, ev);
  if ('error' in k) return inconclusive('Nothing was checked.', k.error);
  const query = { kinds: k.kinds, classes: k.classes, dependencyOnly: !(k.kinds || k.classes), where: k.where, from: null, to: null };
  if (ev.cut !== undefined) return withQuery(atLevel(model, ev, k, levelAcyclic), query);
  return withQuery(acyclicLeaf(model, ev, k), query);
}

/** @param {Model} model @param {any} ev @param {any} k @returns {Outcome} */
function acyclicLeaf(model, ev, k) {
  const full = componentGraph(model, k.kinds || k.classes ? { kinds: k.kinds, classes: k.classes, where: k.where } : { dependencyOnly: true, where: k.where });
  const depKinds = Object.entries(model.meta.relationshipKinds).filter(([, v]) => /** @type {any} */ (v).dependency).map(([id]) => id);
  const kindsDesc = k.kinds || k.classes ? kindsText(k.kinds, k.where, k.classes) : `dependency kinds (${depKinds.join(', ')})`;
  /** @type {string[]} */
  let selected = [];
  let g = full;
  let within = '';
  if (ev.within !== undefined) {
    selected = select(model, ev.within);
    if (!selected.length) return inconclusive('Nothing was checked: the "within" selector selected no component.', 'The "within" selector selects no component, so there is no graph to check. It is not reported as verified.');
    const set = new Set(selected);
    g = new Map([...full].filter(([id]) => set.has(id)).map(([id, es]) => [id, es.filter((e) => set.has(e.to))]));
    within = ` restricted to ${plural(selected.length, 'component', 'components')}`;
  }
  const n = edgeCount(g);
  const scope = `Checked the ${plural(n, 'relationship', 'relationships')} of ${kindsDesc}${within} for directed cycles at this model revision.`;
  if (n === 0) return inconclusive(scope, `No relationship of ${kindsDesc} exists${within ? ' within the selected components' : ''}, so there was nothing to check. It is not reported as verified.`, selected);
  const cycle = findCycle(g);
  if (!cycle) return { outcome: 'pass', scope, selected, explanation: `The directed graph of ${kindsDesc} has no cycle.` };
  return {
    outcome: 'fail', scope, selected,
    explanation: `The relationships ${list(pathRels(cycle).map((r) => `"${r}"`))} form a directed cycle: ${cycle.join(' -> ')}.`,
    counterexample: { summary: `Cycle ${cycle.join(' -> ')}.`, entities: unique(cycle), path: cycle },
  };
}
