// Vacuity of a trace claim on one trace (EX-22): whether the claim's trigger was reached, why not, and the probes
// that would show it reached in another run of the scenario. A claim that holds only because nothing it is about
// happened is vacuous, not verified.

import { parseExpr, exprRefs } from '../expr.js';
import { effectsOf, effectEmits, enabledTransitions, scenarioSupplies, matcherText } from '../trace-facts.js';
import { occurrences } from './trace-monitors.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {{kind: 'invariant', expr: string} | {kind: 'temporal', evaluate: any}} Probe
 *   an invariant whose violation, or a `never` whose occurrence, in some explored run shows the trigger reached */
/** @typedef {{reached: boolean|null, why?: string, probes?: Probe[]}} Trigger
 *   reached: null when this rule does not apply (an implication, an occurrence, a reference it cannot resolve) */

/** The value of a two-part reference in a trace configuration, as claim expressions resolve it. @param {any} config @param {string[]} path */
function valueAt(config, path) {
  const m = config?.machines?.[path[0]];
  if (!m) return undefined;
  return path[1] === 'state' ? m.state : m.vars?.[path[1]];
}

/** An expression literal for a value, or null. @param {any} v */
function literal(v) {
  if (typeof v === 'number' && Number.isFinite(v)) return String(v);
  if (typeof v === 'boolean') return String(v);
  if (typeof v === 'string') return !v.includes('"') ? `"${v}"` : !v.includes("'") ? `'${v}'` : null;
  return null;
}

/** The distinct behavior references of an expression, time excluded. @param {string} src @returns {string[][]|null} */
function refsOf(src) {
  const p = parseExpr(src);
  if (!p.ok) return null;
  const seen = new Set();
  return exprRefs(p.ast).filter((r) => r.length === 2 && r[0] !== 'time').filter((r) => { const k = r.join('.'); if (seen.has(k)) return false; seen.add(k); return true; });
}

/**
 * Whether no reference leaves its initial value in a trace, with the invariant probe "every reference keeps it".
 * @param {string[][]} refs @param {any} trace @param {any[]} configs
 * @returns {Trigger}
 */
function unchanged(refs, trace, configs) {
  if (!refs.length) return { reached: null };
  const init = refs.map((r) => valueAt(trace.initial, r));
  if (init.some((v) => v === undefined)) return { reached: null };
  const key = JSON.stringify(init);
  if (configs.some((c) => JSON.stringify(refs.map((r) => valueAt(c, r))) !== key)) return { reached: true };
  const lits = init.map(literal);
  const names = refs.map((r) => r.join('.'));
  const why = `no variable it reads (${names.join(', ')}) ever leaves its initial value`;
  return lits.every((l) => l !== null) ? { reached: false, why, probes: [{ kind: 'invariant', expr: names.map((n, i) => `${n} == ${lits[i]}`).join(' && ') }] } : { reached: false, why };
}

/**
 * The trigger of a trace claim on one trace: for a state invariant that is not an implication, a variable it reads
 * leaving its initial value; for an `eventually` over an expression alone, the expression false initially or a
 * variable it reads moved by the end; for a `never`, a transition that can produce the occurrence in a run without
 * a defect offered its event in its source state. Implications and `precedes` have their own vacuity rule
 * (trace.js); an `eventually` with an occurrence is witnessed by the occurrence.
 * @param {Model} model @param {any} ev @param {any} trace
 * @returns {Trigger}
 */
export function triggerOn(model, ev, trace) {
  const configs = trace.steps.filter((/** @type {any} */ s) => !s.error).map((/** @type {any} */ s) => s.config);
  if (ev.method === 'state-invariant') {
    const p = parseExpr(ev.expr);
    if (!p.ok || (p.ast.t === 'bin' && p.ast.op === '=>')) return { reached: null };
    const refs = refsOf(ev.expr);
    return refs ? unchanged(refs, trace, configs) : { reached: null };
  }
  if (ev.method === 'eventually' && ev.occurs === undefined && typeof ev.expr === 'string') {
    const refs = refsOf(ev.expr);
    if (!refs) return { reached: null };
    const r = unchanged(refs, trace, configs);
    return r.reached === false ? { ...r, why: `the expression already held initially and ${r.why}` } : r;
  }
  if (ev.method === 'never' && ev.trigger && typeof ev.trigger === 'object') return namedTrigger(ev.trigger, trace);
  if (ev.method === 'never' && ev.occurs && typeof ev.occurs === 'object') return neverTrigger(model, ev.occurs, trace);
  return { reached: null };
}

/**
 * A `never` that names its trigger (the attempt the claim is about) is judged on that occurrence, so a forbidden
 * producer gated upstream does not make it vacuous while the attempt is made.
 * @param {any} matcher @param {any} trace @returns {Trigger}
 */
function namedTrigger(matcher, trace) {
  if (occurrences(trace, matcher).length) return { reached: true };
  return {
    reached: false,
    why: `the trigger it names, the ${matcherText(matcher)}, never occurs`,
    probes: [{ kind: 'temporal', evaluate: { method: 'never', occurs: matcher } }],
  };
}

/** @param {Model} model @param {any} matcher @param {any} trace @returns {Trigger} */
function neverTrigger(model, matcher, trace) {
  const sc = model.entities.get(trace.scenarioId);
  if (matcher.event !== undefined && scenarioSupplies(model, sc, matcher.event)) return { reached: null };
  const behaviors = new Set(Array.isArray(sc?.data.behaviors) ? sc.data.behaviors : []);
  const enabled = enabledTransitions(model, Array.isArray(trace.faults) ? trace.faults : []);
  const nominal = (/** @type {any} */ t) => t.data.faultOnly !== true || enabled.has(t.id);
  const producers = matcher.transition !== undefined
    ? [model.entities.get(matcher.transition)].filter((t) => t && t.kind === 'transition' && nominal(t))
    : (model.byKind.transition ?? []).filter((t) => behaviors.has(/** @type {string} */ (t.owner)) && nominal(t) && effectsOf(t).some((fx) => effectEmits(fx, matcher.event)));
  if (!producers.length) return { reached: false, why: `no transition of the scenario's behaviors that runs without a defect can produce the ${matcherText(matcher)}` };
  let prev = trace.initial;
  for (const step of trace.steps) {
    for (const t of /** @type {any[]} */ (producers)) {
      const m = prev?.machines?.[t.owner];
      // An instance this rule cannot see counts as offered: vacuity is never claimed on a guess.
      if (!m) return { reached: null };
      if (step.event?.id === t.data.on && (t.data.from === undefined || t.data.from === '*' || t.data.from === m.state)) return { reached: true };
    }
    if (!step.error) prev = step.config;
  }
  const triggers = [...new Set(producers.map((/** @type {any} */ t) => t.data.on).filter((e) => typeof e === 'string'))];
  return {
    reached: false,
    why: `no transition that can produce the ${matcherText(matcher)} (${producers.map((t) => `"${/** @type {any} */ (t).id}"`).join(', ')}) was ever offered its event in its source state`,
    probes: triggers.map((e) => ({ kind: 'temporal', evaluate: { method: 'never', occurs: { event: e } } })),
  };
}
