// Claims stated at a cut (WG-5694; docs/assessment/2026-11-27/multiscale.md, section 3.3)
//
// A graph claim with `cut` is evaluated on the derived model of that cut (src/core/abstraction.js): its selectors
// pick blocks, its graph is the lifted interactions, and its verdict reaches the base only through the transfer
// rules. Absence transfers exactly (no derived interaction, no path: none between any members either). Presence
// transfers upward (a derived interaction is witnessed by relationships between members). A coarse path is a
// may-path: it is reported as a base fact only when a chain of relationships between members witnesses it, and
// otherwise the claim is inconclusive. Acyclicity is a statement about blocks: a cycle of blocks is a violation at
// that level even when no base cycle exists. A claim that names an element hidden inside a block of its cut, or
// selects only part of a block, is not expressible at that level.

import { own } from '../own.js';
import { kindInfo } from '../interactions.js';
import { componentGraph, selectorNames } from '../query.js';
import { deriveModel, blockAt, restrictInteraction } from '../abstraction.js';
import { select, kindsText, edgeCount, findPath, pathRels, findCycle } from './graph.js';
import { inconclusive } from './outcome.js';
import { unique, list, plural } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').Outcome} Outcome */

/** @typedef {NonNullable<ReturnType<typeof deriveModel>>} DerivedModel */

/**
 * Evaluate a graph claim at the cut it states.
 * @param {Model} model @param {any} ev @param {any} k
 * @param {(model: Model, ev: any, k: any, d: DerivedModel) => any} fn
 * @returns {Outcome}
 */
export function atLevel(model, ev, k, fn) {
  // A declared cut by id, or (EvalOptions.atCut) the blocks of an interactive cut of a hierarchy.
  const adHoc = ev.cut && typeof ev.cut === 'object' && typeof ev.cut.hierarchy === 'string' && Array.isArray(ev.cut.blocks) ? ev.cut : null;
  if (typeof ev.cut !== 'string' && !adHoc) return inconclusive('Nothing was checked.', 'The "cut" parameter must name one declared cut.');
  const d = deriveModel(model, adHoc ? { hierarchy: adHoc.hierarchy, blocks: adHoc.blocks } : ev.cut);
  if (!d) return inconclusive('Nothing was checked.', adHoc ? `"${adHoc.hierarchy}" is not a known hierarchy.` : `"${ev.cut}" is not a declared cut of a known hierarchy.`);
  const name = adHoc ? `the cut of ${adHoc.hierarchy} with ${adHoc.blocks.length} blocks` : `cut "${ev.cut}"`;
  const level = adHoc ? { hierarchy: d.hierarchy, cut: null, blocks: [...d.level.blocks] } : { hierarchy: d.hierarchy, cut: ev.cut };
  const invalid = d.diagnostics.filter((x) => x.condition === 'V1' && x.severity === 'error');
  if (invalid.length) {
    return /** @type {Outcome} */ ({ ...inconclusive(`Nothing was checked at ${name}.`, `The cut is not a valid abstraction (V1): ${invalid.slice(0, 3).map((x) => x.message).join(' ')}`), level });
  }
  return { ...fn(model, ev, k, d), level };
}

/** @type {WeakMap<object, Map<string, string[]>>} */
const blockMembers = new WeakMap();
/** The components each block of a derived model holds. @param {Model} model @param {DerivedModel} d */
function membersOfBlocks(model, d) {
  let m = blockMembers.get(d);
  if (!m) {
    m = new Map();
    for (const c of model.byKind.component ?? []) {
      const b = blockAt(d.level, c.id);
      if (b === null) continue;
      if (!m.has(b)) m.set(b, []);
      /** @type {string[]} */ (m.get(b)).push(c.id);
    }
    blockMembers.set(d, m);
  }
  return m;
}

/**
 * What a selector picks at a cut: blocks, and the components they hold. A problem when the selector names an
 * element strictly inside a block, or picks some but not all of the components a block holds.
 * @param {Model} model @param {DerivedModel} d @param {any} selector @param {string} name
 * @returns {{blocks: string[], members: string[]} | {problem: string}}
 */
function selectAt(model, d, selector, name) {
  for (const n of selectorNames(selector)) {
    if (!d.level.h.depth.has(n)) continue;
    const b = blockAt(d.level, n);
    if (b !== null && b !== n) return { problem: `the "${name}" selector names "${n}", which is hidden inside block "${b}" at ${cutName(d)}` };
  }
  const held = membersOfBlocks(model, d);
  const members = [...select(model, selector)];
  // A block named by id stands for everything it holds at this cut. In the logical hierarchy that is what the selector
  // picks anyway; in another hierarchy (an accepted decomposition's blocks, a placement) the block holds components the
  // logical hierarchy does not nest in it.
  const plain = typeof selector === 'string' ? [selector] : Array.isArray(selector) ? selector : [];
  const asBlock = new Set(d.level.blocks);
  for (const n of plain) if (typeof n === 'string' && asBlock.has(n)) members.push(...(held.get(n) ?? []));
  const set = new Set(members);
  /** @type {Set<string>} */
  const blocks = new Set();
  for (const c of members) { const b = blockAt(d.level, c); if (b !== null) blocks.add(b); }
  for (const b of blocks) {
    const missing = (held.get(b) ?? []).filter((c) => !set.has(c));
    if (missing.length) return { problem: `the "${name}" selector picks only part of block "${b}" at ${cutName(d)} (${missing.slice(0, 3).map((c) => `"${c}"`).join(', ')}${missing.length > 3 ? ', ...' : ''} ${missing.length === 1 ? 'lies' : 'lie'} in it unselected)` };
  }
  return { blocks: [...blocks].sort(), members };
}

/** How a derived model's cut is named in a result: its id, or the size of an interactive cut. @param {DerivedModel} d */
function cutName(d) {
  return d.cut ? `cut "${d.cut}"` : `the current cut (${d.level.blocks.length} blocks of hierarchy ${d.hierarchy})`;
}

/**
 * The outcome of a claim that cannot be stated at its cut.
 * @param {DerivedModel} d @param {string} problem @param {string[]} selected @returns {Outcome}
 */
function notExpressible(d, problem, selected) {
  const message = `Not expressible at this level: ${problem}.`;
  return /** @type {Outcome} */ ({
    outcome: 'undecided', scope: `Nothing was checked at ${cutName(d)}.`, selected,
    explanation: `${message} A claim stated at a cut speaks of that cut's blocks; it is not quietly re-scoped to the elements inside them.`,
    diagnostics: [{ code: 'claim.not-expressible', severity: 'warning', message }],
  });
}

/**
 * The block graph of a derived model for a claim's kind filter: one edge per derived interaction that keeps at
 * least one witness, named by its first witness and carrying all of them.
 * @param {Model} model @param {DerivedModel} d @param {any} k @param {boolean} dependencyOnly
 * @returns {Map<string, {to: string, rel: string, witnesses: string[]}[]>}
 */
function blockGraph(model, d, k, dependencyOnly) {
  const keep = (/** @type {import('../abstraction.js').BaseFact} */ f) =>
    (!k.kinds || k.kinds.includes(f.kind)) &&
    (!k.classes || k.classes.includes(kindInfo(model.meta, f.kind).class)) &&
    (!dependencyOnly || !!(/** @type {any} */ (own(model.meta.relationshipKinds, f.kind)))?.dependency) &&
    (!k.where || k.where.values.includes(model.entities.get(f.id)?.data[k.where.property]));
  /** @type {Map<string, {to: string, rel: string, witnesses: string[]}[]>} */
  const g = new Map(d.blocks.map((b) => [b.id, []]));
  for (const i of d.interactions) {
    const r = restrictInteraction(model, i, keep);
    if (r) /** @type {any[]} */ (g.get(i.from)).push({ to: i.to, rel: r.witnesses[0], witnesses: r.witnesses });
  }
  return g;
}

/** The witnesses of the hops of a block path. @param {Map<string, {to: string, rel: string, witnesses: string[]}[]>} g @param {string[]} path */
function pathWitnesses(g, path) {
  /** @type {string[]} */
  const out = [];
  for (let i = 0; i + 2 < path.length; i += 2) {
    const e = (g.get(path[i]) ?? []).find((x) => x.to === path[i + 2] && x.rel === path[i + 1]);
    if (e) out.push(...e.witnesses);
  }
  return unique(out);
}

/**
 * A chain of relationships between members that witnesses a coarse path: from any of `from` to any of `to`,
 * avoiding `blocked` components. Null when there is none.
 * @param {Model} model @param {any} k @param {boolean} dependencyOnly @param {string[]} from @param {string[]} to @param {Set<string>} [blocked]
 */
function memberPath(model, k, dependencyOnly, from, to, blocked) {
  const g = componentGraph(model, dependencyOnly ? { dependencyOnly: true, where: k.where } : { kinds: k.kinds, classes: k.classes, where: k.where });
  const targets = new Set(to);
  for (const f of from) {
    if (blocked?.has(f)) continue;
    const p = findPath(g, f, (id) => targets.has(id), blocked ? (id) => blocked.has(id) : undefined);
    if (p) return p;
  }
  return null;
}

/** @param {any} d @param {any} k @param {Map<string, any[]>} g the block graph after the kind filter */
const levelText = (d, k, g) => `the ${plural(edgeCount(g), 'derived interaction', 'derived interactions')} of ${cutName(d)} (${plural(d.blocks.length, 'block', 'blocks')}, hierarchy ${d.hierarchy}) of ${kindsText(k.kinds, k.where, k.classes)}`;

/** @param {Model} model @param {any} ev @param {any} k @param {DerivedModel} d */
export function levelNoRelationship(model, ev, k, d) {
  const F = selectAt(model, d, ev.from, 'from');
  const T = selectAt(model, d, ev.to, 'to');
  const named = [...selectorNames(ev.from), ...selectorNames(ev.to)].filter((x) => model.entities.has(x));
  if ('problem' in F) return notExpressible(d, F.problem, named);
  if ('problem' in T) return notExpressible(d, T.problem, named);
  const selected = unique([...F.members, ...T.members]);
  const query = { kinds: k.kinds, classes: k.classes, where: k.where, from: null, to: null };
  if (!F.blocks.length || !T.blocks.length) return { ...inconclusive('Nothing was checked: a selector selected no block.', `The "${F.blocks.length ? 'to' : 'from'}" selector selects nothing at ${cutName(d)}, so "no relationship" would hold vacuously. It is not reported as verified.`, selected, true), query };
  const shared = F.blocks.filter((b) => T.blocks.includes(b));
  if (shared.length) return { ...inconclusive(`Nothing was checked at ${cutName(d)}.`, `The source and target selections share ${list(shared.map((b) => `"${b}"`))}; relationships inside a block are internal at this level, so the claim cannot be decided there.`, selected), query };
  const g = blockGraph(model, d, k, false);
  const toSet = new Set(T.blocks);
  const transitive = ev.transitive === true;
  const scope = `Checked ${levelText(d, k, g)}, from ${plural(F.blocks.length, 'source block', 'source blocks')} (${F.members.length} components) to ${plural(T.blocks.length, 'target block', 'target blocks')} (${T.members.length} components)${transitive ? ', following multi-hop paths too' : ' (direct interactions only)'}, at this model revision.`;
  /** @type {{from: string, to: string, rel: string, witnesses: string[]}[]} */
  const direct = [];
  for (const f of F.blocks) for (const e of g.get(f) ?? []) if (toSet.has(e.to)) direct.push({ from: f, ...e });
  if (direct.length) {
    const first = direct[0];
    const ws = unique(direct.flatMap((x) => x.witnesses));
    return {
      outcome: 'fail', scope, selected, query,
      explanation: `The derived interaction "${first.from}" -> "${first.to}" exists at ${cutName(d)}${direct.length > 1 ? `, and ${direct.length - 1} more do` : ''}; presence transfers to the base: ${plural(ws.length, 'relationship', 'relationships')} between their members witness ${direct.length > 1 ? 'them' : 'it'} (${ws.slice(0, 5).join(', ')}${ws.length > 5 ? ', ...' : ''}).`,
      counterexample: { summary: `Derived interactions from the source to the target blocks, witnessed by ${ws.join(', ')}.`, entities: ws, path: [first.from, first.rel, first.to] },
    };
  }
  if (transitive) {
    for (const f of F.blocks) {
      const path = findPath(g, f, (id) => toSet.has(id));
      if (!path) continue;
      const base = memberPath(model, k, false, F.members, T.members);
      if (base) {
        return {
          outcome: 'fail', scope, selected, query,
          explanation: `A path of derived interactions leads from "${path[0]}" to "${path[path.length - 1]}" at ${cutName(d)} (${path.join(' -> ')}), and a chain of relationships between members witnesses it: ${base.join(' -> ')}.`,
          counterexample: { summary: `Path ${base.join(' -> ')}.`, entities: pathRels(base), path: base },
        };
      }
      return {
        outcome: 'undecided', scope, selected, query,
        explanation: `A path of derived interactions leads from "${path[0]}" to "${path[path.length - 1]}" at ${cutName(d)} (${path.join(' -> ')}), but no chain of relationships between members witnesses it: a coarse path is a may-path (it can join a relationship into a block with another out of it that no path inside the block connects), so neither absence nor presence of a path is established.`,
        counterexample: { summary: `May-path ${path.join(' -> ')}.`, entities: pathWitnesses(g, path), path },
      };
    }
  }
  return {
    outcome: 'pass', scope, selected, query,
    explanation: `No ${transitive ? 'path of derived interactions' : 'derived interaction'} of ${kindsText(k.kinds, k.where, k.classes)} leads from the ${plural(F.blocks.length, 'source block', 'source blocks')} to the ${plural(T.blocks.length, 'target block', 'target blocks')} at ${cutName(d)}. Absence transfers exactly: no ${transitive ? 'chain of relationships' : 'relationship'} leads from any of the ${F.members.length} source components to any of the ${T.members.length} target components.`,
  };
}

/** @param {Model} model @param {any} ev @param {any} k @param {DerivedModel} d */
export function levelReachable(model, ev, k, d) {
  const F = selectAt(model, d, ev.from, 'from');
  const T = selectAt(model, d, ev.to, 'to');
  const named = [...selectorNames(ev.from), ...selectorNames(ev.to)].filter((x) => model.entities.has(x));
  if ('problem' in F) return notExpressible(d, F.problem, named);
  if ('problem' in T) return notExpressible(d, T.problem, named);
  const selected = unique([...F.members, ...T.members]);
  const query = { kinds: k.kinds, classes: k.classes, where: k.where, from: null, to: null };
  if (!F.blocks.length || !T.blocks.length) return { ...inconclusive('Nothing was checked: a selector selected no block.', `The "${F.blocks.length ? 'to' : 'from'}" selector selects nothing at ${cutName(d)}, so reachability cannot be decided. It is not reported as verified.`, selected), query };
  const g = blockGraph(model, d, k, false);
  const toSet = new Set(T.blocks);
  const held = membersOfBlocks(model, d);
  const scope = `Checked directed reachability over ${levelText(d, k, g)}, from ${plural(F.blocks.length, 'source block', 'source blocks')} to ${plural(T.blocks.length, 'target block', 'target blocks')}, with each coarse path checked for a witnessing chain of relationships between members, at this model revision.`;
  /** @type {string[]} */
  const unreachable = [];
  /** @type {{block: string, path: string[]}[]} */
  const may = [];
  for (const f of F.blocks) {
    const path = findPath(g, f, (id) => toSet.has(id));
    if (!path) { unreachable.push(f); continue; }
    if (!memberPath(model, k, false, held.get(f) ?? [f], T.members)) may.push({ block: f, path });
  }
  if (unreachable.length) {
    return {
      outcome: 'fail', scope, selected, query,
      explanation: `${list(unreachable.map((b) => `"${b}"`))} ${unreachable.length === 1 ? 'reaches' : 'reach'} no target block along derived interactions at ${cutName(d)}; absence transfers exactly, so none of ${unreachable.length === 1 ? 'its' : 'their'} members reaches a target component either.`,
      counterexample: { summary: `Unreachable source ${unreachable.length === 1 ? 'block' : 'blocks'}: ${unreachable.join(', ')}.`, entities: unreachable },
    };
  }
  if (may.length) {
    const m = may[0];
    return {
      outcome: 'undecided', scope, selected, query,
      explanation: `May-reachable only: "${m.block}" reaches a target block along derived interactions at ${cutName(d)} (${m.path.join(' -> ')}), but no chain of relationships from its members to a target component witnesses that path. A coarse path can be spurious (a relationship into a block and another out of it that nothing inside the block connects), so reachability is not established.`,
      counterexample: { summary: `Spurious or unwitnessed coarse path ${m.path.join(' -> ')}.`, entities: pathWitnesses(g, m.path), path: m.path },
    };
  }
  return { outcome: 'pass', scope, selected, query, explanation: `Each of the ${plural(F.blocks.length, 'source block', 'source blocks')} reaches a target block along derived interactions at ${cutName(d)}, and each such path is witnessed by a chain of relationships from one of its members to a target component (path-witnessed, so it is a must-path).` };
}

/** @param {Model} model @param {any} ev @param {any} k @param {DerivedModel} d */
export function levelOnlyVia(model, ev, k, d) {
  const F = selectAt(model, d, ev.from, 'from');
  const T = selectAt(model, d, ev.to, 'to');
  const V = selectAt(model, d, ev.via, 'via');
  const named = [...selectorNames(ev.from), ...selectorNames(ev.to), ...selectorNames(ev.via)].filter((x) => model.entities.has(x));
  for (const x of [F, T, V]) if ('problem' in x) return notExpressible(d, x.problem, named);
  const f = /** @type {{blocks: string[], members: string[]}} */ (F), t = /** @type {{blocks: string[], members: string[]}} */ (T), v = /** @type {{blocks: string[], members: string[]}} */ (V);
  const selected = unique([...f.members, ...t.members, ...v.members]);
  const query = { kinds: k.kinds, classes: k.classes, where: k.where, from: null, to: null };
  const empty = !f.blocks.length ? 'from' : !t.blocks.length ? 'to' : !v.blocks.length ? 'via' : null;
  if (empty) return { ...inconclusive('Nothing was checked: a selector selected no block.', `The "${empty}" selector selects nothing at ${cutName(d)}, so the check would be vacuous. It is not reported as verified.`, selected, true), query };
  const g = blockGraph(model, d, k, false);
  const viaSet = new Set(v.blocks), toSet = new Set(t.blocks);
  const scope = `Checked ${levelText(d, k, g)} for paths from ${plural(f.blocks.length, 'source block', 'source blocks')} to ${plural(t.blocks.length, 'target block', 'target blocks')} that avoid ${plural(v.blocks.length, 'via block', 'via blocks')}, at this model revision.`;
  const open = f.blocks.filter((b) => !viaSet.has(b));
  if (!open.length) return { ...inconclusive(scope, 'Every source block is also a via block, so every path from them passes through a via block by construction. That shows nothing, and the claim is not reported as verified.', selected, true), query };
  if (!open.some((b) => findPath(g, b, (id) => toSet.has(id)))) return { ...inconclusive(scope, `No path of derived interactions leads from the source blocks to a target block at ${cutName(d)}, so "every path passes through a via block" holds vacuously. The claim is not reported as verified.`, selected, true), query };
  for (const b of open) {
    const path = findPath(g, b, (id) => toSet.has(id), (id) => viaSet.has(id));
    if (!path) continue;
    const base = memberPath(model, k, false, f.members, t.members, new Set(v.members));
    if (base) {
      return {
        outcome: 'fail', scope, selected, query,
        explanation: `A path of derived interactions bypasses every via block at ${cutName(d)} (${path.join(' -> ')}), and a chain of relationships between members witnesses the bypass: ${base.join(' -> ')}.`,
        counterexample: { summary: `Bypassing path ${base.join(' -> ')}.`, entities: pathRels(base), path: base },
      };
    }
    return {
      outcome: 'undecided', scope, selected, query,
      explanation: `A path of derived interactions bypasses every via block at ${cutName(d)} (${path.join(' -> ')}), but no chain of relationships between members witnesses it; the coarse bypass may be spurious, so the claim is neither established nor refuted at this level.`,
      counterexample: { summary: `May-bypass ${path.join(' -> ')}.`, entities: pathWitnesses(g, path), path },
    };
  }
  return { outcome: 'pass', scope, selected, query, explanation: `With the ${plural(v.blocks.length, 'via block', 'via blocks')} removed, no source block reaches a target block at ${cutName(d)}; absence transfers, so every chain of relationships from a source component to a target component passes through a component of a via block.` };
}

/** @param {Model} model @param {any} ev @param {any} k @param {DerivedModel} d */
export function levelAcyclic(model, ev, k, d) {
  const dependencyOnly = !(k.kinds || k.classes);
  const full = blockGraph(model, d, k, dependencyOnly);
  const depKinds = Object.entries(model.meta.relationshipKinds).filter(([, x]) => /** @type {any} */ (x).dependency).map(([id]) => id);
  const kindsDesc = dependencyOnly ? `dependency kinds (${depKinds.join(', ')})` : kindsText(k.kinds, k.where, k.classes);
  /** @type {string[]} */
  let selected = [];
  let g = full;
  let within = '';
  if (ev.within !== undefined) {
    const W = selectAt(model, d, ev.within, 'within');
    if ('problem' in W) return notExpressible(d, W.problem, selectorNames(ev.within).filter((x) => model.entities.has(x)));
    selected = W.members;
    if (!W.blocks.length) return inconclusive('Nothing was checked: the "within" selector selected no block.', `The "within" selector selects nothing at ${cutName(d)}, so there is no graph to check. It is not reported as verified.`);
    const set = new Set(W.blocks);
    g = new Map([...full].filter(([id]) => set.has(id)).map(([id, es]) => [id, es.filter((e) => set.has(e.to))]));
    within = ` restricted to ${plural(W.blocks.length, 'block', 'blocks')}`;
  }
  const n = edgeCount(g);
  const scope = `Checked the ${plural(n, 'derived interaction', 'derived interactions')} of ${kindsDesc} at ${cutName(d)} (${plural(d.blocks.length, 'block', 'blocks')}, hierarchy ${d.hierarchy})${within} for directed cycles of blocks, at this model revision.`;
  if (n === 0) return inconclusive(scope, `No derived interaction of ${kindsDesc} exists at ${cutName(d)}${within ? ' within the selected blocks' : ''}, so there was nothing to check. It is not reported as verified.`, selected);
  const cycle = findCycle(g);
  if (!cycle) return { outcome: 'pass', scope, selected, explanation: `The blocks of ${cutName(d)} form no directed cycle under ${kindsDesc}: a layering statement about blocks, so every cycle among the base relationships lies inside a single block.` };
  const ws = pathWitnesses(g, cycle);
  const blocks = unique(cycle.filter((_, i) => i % 2 === 0));
  return {
    outcome: 'fail', scope, selected,
    explanation: `The blocks ${list(blocks.map((b) => `"${b}"`))} form a directed cycle at ${cutName(d)}: ${cycle.join(' -> ')}. Acyclicity at a level is a statement about blocks, so this is a violation at this level whether or not any single chain of relationships between members closes a cycle; the cycle is witnessed by ${ws.join(', ')}.`,
    counterexample: { summary: `Cycle of blocks ${cycle.join(' -> ')}, witnessed by ${ws.join(', ')}.`, entities: unique([...blocks.filter((b) => model.entities.has(b)), ...ws]), path: cycle },
  };
}
