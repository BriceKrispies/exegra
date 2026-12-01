// Admission of a product file into a layered specification, and of its removal. Split from cli/admit.js, which
// re-exports it.

import { analyzeLayers, readProductHeader, versionInRange, rangeText } from '../src/core/layers.js';
import { NAMESPACE_SEPARATOR } from '../src/core/layer-values.js';
import { exploreExecutions } from '../src/core/refinement-explore.js';
import { parseExpr, exprRefs, evalExpr } from '../src/core/expr.js';
import { byText } from './verify-baseline.js';

/** @typedef {import('../src/core/types.js').Model} Model */

/**
 * Admission of a product file into a layered specification (WG-5685, criterion 7; composition F6). Each product's
 * state-invariant claims are checked over every execution of the scenario they list (its own scenario), and then
 * over the composed scenario of the installation: the behaviors of every installed product's scenarios and of the
 * candidate's, with all their steps, explored in every delivery order (src/core/refinement-explore.js). A claim
 * that holds alone but fails composed refuses the installation, naming the composed scenario's behaviors and the
 * values of the claim's references at the failing configuration. An exploration that is incomplete refuses it too:
 * the composition is not shown to keep the claim.
 * @param {string} baseText the platform specification
 * @param {{file: string, text: string, platform: any}[]} installed the product layers already installed
 * @param {{file: string, text: string, platform: any}} candidate the product layer to install
 * @returns {{verdict: 'admitted'|'rejected', reasons: any[], own: any[], composed: {behaviors: string[], steps: number}|null}}
 */
export function admitProduct(baseText, installed, candidate) {
  // Dependencies first: what the candidate depends on must be installed at a version in range, and an upgrade must
  // stay in its dependants' ranges and keep what they refer to.
  const dependency = dependencyReasons(baseText, installed, candidate);
  if (dependency.length) return { verdict: 'rejected', reasons: dependency, own: [], composed: null };
  const header = readProductHeader(candidate.text);
  const kept = header ? installed.filter((l) => readProductHeader(l.text)?.id !== header.id) : installed;
  const after = analyzeLayers(baseText, [...kept, candidate]);
  /** @type {any[]} */
  const reasons = [];
  const errors = after.diagnostics.filter((d) => d.severity === 'error');
  if (!after.model || errors.length) {
    reasons.push({ code: 'admit.product-invalid', message: `The specification with ${candidate.file} installed has ${errors.length} error(s): ${errors.slice(0, 3).map((d) => d.code).join(', ')}.` });
    return { verdict: 'rejected', reasons, own: [], composed: null };
  }
  const model = after.model;
  const products = after.layers.map((l) => l.product).filter((p) => typeof p === 'string');
  const productOf = (/** @type {string} */ id) => products.find((p) => id.startsWith(`${p}${NAMESPACE_SEPARATOR}`)) ?? null;
  const claims = (model.byKind.claim ?? []).filter((c) => productOf(c.id) && c.data.evaluate?.method === 'state-invariant' && typeof c.data.evaluate.expr === 'string');
  const scenarioIds = [...new Set(claims.flatMap((c) => (Array.isArray(c.data.evaluate.scenarios) ? c.data.evaluate.scenarios : [])))].filter((id) => model.entities.get(id)?.kind === 'scenario');

  /** @type {any[]} */
  const own = [];
  for (const c of claims) {
    for (const sid of c.data.evaluate.scenarios ?? []) {
      if (!scenarioIds.includes(sid)) continue;
      const x = exploreInvariant(model, sid, c.data.evaluate.expr);
      own.push({ claim: c.id, product: productOf(c.id), scenario: sid, status: x.status, ...(x.status === 'failure' ? { values: x.failure.values } : {}), ...(x.status === 'incomplete' ? { reason: x.reason } : {}) });
    }
  }

  // The composed scenario: every behavior and every step of the products' scenarios, in time order.
  const scenarios = scenarioIds.map((id) => /** @type {any} */ (model.entities.get(id)));
  const behaviors = [...new Set(scenarios.flatMap((s) => (Array.isArray(s.data.behaviors) ? s.data.behaviors : [])))];
  const steps = scenarios.flatMap((s) => (Array.isArray(s.data.steps) ? s.data.steps : [])).map((st, i) => ({ st, i })).sort((a, b) => (a.st.at - b.st.at) || (a.i - b.i)).map((x) => x.st);
  const id = 'installation__composed';
  const sc = { kind: 'scenario', id, data: { id, name: 'Composed installation', behaviors, steps }, owner: null, path: [], loc: { line: 1, column: 1, offset: 0, length: 0 } };
  const composed = /** @type {any} */ ({ ...model, entities: new Map([...model.entities, [id, sc]]), byKind: { ...model.byKind, scenario: [...(model.byKind.scenario ?? []), sc] } });
  for (const c of claims) {
    const refs = exprBehaviors(c.data.evaluate.expr);
    if (!refs.every((b) => behaviors.includes(b))) continue;
    const x = exploreInvariant(composed, id, c.data.evaluate.expr);
    if (x.status === 'failure') {
      const values = Object.entries(x.failure.values).map(([k, v]) => `${k} = ${JSON.stringify(v)}`).join(', ');
      reasons.push({
        code: 'admit.product-composition-violated', id: c.id, product: productOf(c.id),
        scenario: { id, behaviors }, counterexample: { values: x.failure.values, order: x.order, stepIndex: x.failure.stepIndex },
        message: `Installing ${candidate.file} breaks claim "${c.id}" of product ${productOf(c.id)}: it holds on its own scenario, but in the composed scenario {${behaviors.join(', ')}} the execution delivering ${x.order.join(', ')} reaches ${values}, where \`${c.data.evaluate.expr}\` is false.`,
      });
    } else if (x.status === 'incomplete') {
      reasons.push({ code: 'admit.product-composition-unexplored', id: c.id, product: productOf(c.id), scenario: { id, behaviors }, message: `Claim "${c.id}" was not shown to hold in the composed scenario {${behaviors.join(', ')}}: ${x.reason}` });
    }
  }
  return { verdict: reasons.length ? 'rejected' : 'admitted', reasons, own, composed: { behaviors, steps: steps.length } };
}

/**
 * Why a product cannot be installed (or upgraded, when an installed layer has its product id) for its dependencies:
 * admit.dependency-absent, a product it declares in product.dependsOn is not installed; admit.dependency-incompatible,
 * the installed version is outside the declared range, or an upgrade leaves the range a dependant declares on it;
 * admit.breaking-reference, an upgrade removes, re-kinds or changes a member of an entity a dependant refers to.
 * @param {string} baseText @param {{file: string, text: string, platform?: any}[]} installed @param {{file: string, text: string, platform?: any}} candidate
 * @returns {any[]}
 */
export function dependencyReasons(baseText, installed, candidate) {
  const header = readProductHeader(candidate.text);
  if (!header) return [];
  const headers = installed.map((l) => ({ layer: l, h: readProductHeader(l.text) }));
  const previous = headers.find((x) => x.h?.id === header.id);
  const others = headers.filter((x) => x !== previous && x.h);
  /** @type {any[]} */
  const reasons = [];
  for (const d of header.dependsOn) {
    const target = others.find((x) => x.h?.id === d.product);
    if (!target) {
      reasons.push({ code: 'admit.dependency-absent', id: header.id, dependency: d.product, message: `${candidate.file} depends on product "${d.product}", which is not installed. Install "${d.product}" first.` });
    } else if (d.versions && (target.h?.version == null || !versionInRange(target.h.version, d.versions))) {
      reasons.push({ code: 'admit.dependency-incompatible', id: header.id, dependency: d.product, versions: d.versions, installed: target.h?.version ?? null,
        message: `${candidate.file} depends on product "${d.product}" at ${rangeText(d.versions)}, but the installed one ${target.h?.version ? `is version ${target.h.version}` : 'states no version'}.` });
    }
  }
  if (!previous) return reasons;
  // An upgrade: every dependant keeps its range and what it refers to.
  for (const x of others) {
    const d = x.h?.dependsOn.find((y) => y.product === header.id);
    if (d?.versions && (header.version === null || !versionInRange(header.version, d.versions))) {
      reasons.push({ code: 'admit.dependency-incompatible', id: x.h?.id, dependency: header.id, versions: d.versions, installed: header.version,
        message: `Product "${x.h?.id}" depends on "${header.id}" at ${rangeText(d.versions)}, which version ${header.version ?? '(none)'} of ${candidate.file} leaves.` });
    }
  }
  const before = analyzeLayers(baseText, installed).model;
  const after = analyzeLayers(baseText, [...installed.filter((l) => l !== previous.layer), candidate]).model;
  if (!before || !after) return reasons;
  for (const x of others) {
    /** @type {Set<string>} */
    const targets = new Set();
    for (const r of before.refs) {
      if (r.loc.file === x.layer.file && before.entities.get(r.target)?.loc.file === previous.layer.file) targets.add(r.target);
    }
    for (const id of [...targets].sort(byText)) {
      const old = /** @type {any} */ (before.entities.get(id));
      const now = after.entities.get(id);
      const change = !now || now.loc.file !== candidate.file ? 'removed' : now.kind !== old.kind ? `now a ${now.kind}, was a ${old.kind}` : memberChange(old, now);
      if (change) reasons.push({ code: 'admit.breaking-reference', id: x.h?.id, dependency: header.id, entity: id, change,
        message: `Product "${x.h?.id}" refers to ${old.kind} "${id}" of "${header.id}", which version ${header.version ?? '(none)'} breaks: ${change}.` });
    }
  }
  return reasons;
}

/**
 * Removal of an installed product: refused (admit.product-referenced) while another installed product declares a
 * dependency on it or refers into it, naming each dependant.
 * @param {string} baseText @param {{file: string, text: string, platform?: any}[]} installed @param {string} productId
 * @returns {{verdict: 'admitted'|'rejected', reasons: any[], dependants: string[]}}
 */
export function admitProductRemoval(baseText, installed, productId) {
  const model = analyzeLayers(baseText, installed).model;
  const dependants = (model?.byKind.product ?? [])
    .filter((p) => p.id !== productId && (p.data.dependsOn.includes(productId) || p.data.references.includes(productId)))
    .map((p) => p.id).sort(byText);
  if (!dependants.length) return { verdict: 'admitted', reasons: [], dependants };
  return { verdict: 'rejected', dependants, reasons: [{ code: 'admit.product-referenced', id: productId, dependants,
    message: `Product "${productId}" cannot be removed: ${dependants.map((d) => `"${d}"`).join(', ')} depend${dependants.length === 1 ? 's' : ''} on it. Remove ${dependants.length === 1 ? 'it' : 'them'} first.` }] };
}

/**
 * What an upgrade changed in the members of an entity a dependant refers to, or null: a field of a record or struct
 * removed or retyped, an enum value or union variant removed.
 * @param {any} old @param {any} now @returns {string|null}
 */
function memberChange(old, now) {
  /** @param {any} e @returns {Map<string, string>} */
  const members = (e) => {
    const d = e.data;
    const list = (/** @type {any} */ v) => (Array.isArray(v) ? v : []);
    if (e.kind === 'record' || d.kind === 'struct') return new Map(list(d.fields).filter((f) => f && typeof f.name === 'string').map((f) => [f.name, JSON.stringify(f.type ?? null)]));
    if (d.kind === 'enum') return new Map(list(d.values).filter((v) => typeof v === 'string').map((v) => [v, '']));
    if (d.kind === 'union') return new Map(list(d.variants).filter((v) => v && typeof v.name === 'string').map((v) => [v.name, JSON.stringify(v.fields ?? null)]));
    return new Map();
  };
  const a = members(old);
  const b = members(now);
  for (const [name, t] of a) {
    if (!b.has(name)) return `"${name}" is removed`;
    if (b.get(name) !== t) return `"${name}" changed from ${t || 'its value'} to ${b.get(name)}`;
  }
  return null;
}

/** The behaviors a claim expression reads (`<behavior>.<name>`). @param {string} src */
function exprBehaviors(src) {
  const p = parseExpr(src);
  return p.ok ? [...new Set(exprRefs(p.ast).filter((r) => r.length === 2).map((r) => r[0]))] : [];
}

/**
 * A state invariant over every configuration of every execution of a scenario.
 * @param {Model} model @param {string} scenarioId @param {string} src
 */
function exploreInvariant(model, scenarioId, src) {
  const p = parseExpr(src);
  if (!p.ok) return /** @type {const} */ ({ status: 'incomplete', reason: `The expression does not parse: ${p.error.message}.`, states: 0, steps: 0 });
  const refs = exprRefs(p.ast).filter((r) => r.length === 2);
  /** @param {any} config @param {number} stepIndex */
  const at = (config, stepIndex) => {
    const resolve = (/** @type {string[]} */ r) => {
      const m = config?.machines?.[r[0]];
      if (r.length !== 2 || !m) return undefined;
      return r[1] === 'state' ? m.state : m.vars?.[r[1]];
    };
    let v;
    try { v = evalExpr(p.ast, resolve); } catch (e) { return { unsupported: `the expression cannot be evaluated: ${/** @type {Error} */ (e).message}` }; }
    if (v === true) return null;
    return { failure: { stepIndex, values: Object.fromEntries(refs.map((r) => [r.join('.'), resolve(r)])) } };
  };
  return exploreExecutions(model, scenarioId, (trace) => {
    if (trace.steps.length === 1) { const r0 = at(trace.initial, -1); if (r0) return r0; }
    const last = trace.steps[trace.steps.length - 1];
    return at(last.config, last.index);
  });
}
