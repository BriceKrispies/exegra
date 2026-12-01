// Trace monitors: the property of a trace method decided on one trace. Expressions and matchers are evaluated by
// the Lean functions exegra prove uses (formal/Exegra/ProveB.lean); the aggregation and the wording are here.

import { parseExpr, exprRefs } from '../expr.js';
import { call as leanCall } from '../lean.js';
import { matcherText } from '../trace-facts.js';
import { unique, plural } from './text.js';

/** @typedef {import('../types.js').Model} Model */

/**
 * Evaluate the property of a trace method on one trace.
 * verdict: holds | violated | inconclusive. `absence` marks a violation that is
 * only the absence of a required occurrence (not final while the run is unfinished).
 * @param {Model} model @param {any} ev @param {any} trace
 * @returns {{verdict: 'holds'|'violated'|'inconclusive', explanation: string, stepIndex?: number, entities?: string[], absence?: boolean, exercised?: boolean, vacuous?: string}}
 */
export function evalTraceProperty(model, ev, trace) {
  switch (ev.method) {
    case 'state-invariant': return traceInvariant(ev, trace);
    case 'precedes': return tracePrecedes(ev, trace);
    case 'within': return traceWithin(ev, trace);
    case 'quiet-after': return traceQuietAfter(ev, trace);
    case 'never': return traceNever(model, ev, trace);
    case 'eventually': return traceEventually(ev, trace);
  }
  return { verdict: 'inconclusive', explanation: `Method "${ev.method}" is not a trace method.` };
}

/**
 * A Lean function of the claim checks (formal/Exegra/ProveB.lean), called through the Lean core.
 * @param {string} fn @param {any} args
 */
function leanClaims(fn, args) {
  const r = leanCall(fn, args);
  if (!r.ok) throw new Error(`The Lean claim check ${fn} failed: ${r.error}`);
  return r.value;
}

/**
 * Evaluate a claim expression on configurations with the evaluator `exegra prove` uses
 * (claimTruth, through claims.exprOnConfigs): true or false, or why it is neither (a parse failure, an
 * evaluation error such as a division by zero, a value that is not a Boolean). A claim counts each of
 * these as a violation, as prove does.
 * @param {string} src @param {any[]} configs
 * @returns {({ok: true, value: boolean} | {ok: false, message: string})[]}
 */
export function evalBools(src, configs) {
  return leanClaims('claims.exprOnConfigs', { expr: src, configs }).map((/** @type {any} */ r) => (Object.hasOwn(r, 'value') ? { ok: true, value: r.value === true } : { ok: false, message: String(r.error) }));
}

/** The part of the steps of a trace an occurrence depends on: kind, event and fired transitions. @param {any} trace */
function occSteps(trace) {
  return trace.steps.map((/** @type {any} */ s) => ({ kind: s.kind, time: s.time, event: { id: s.event?.id }, fired: (Array.isArray(s.fired) ? s.fired : []).map((/** @type {any} */ f) => ({ transition: f.transition })) }));
}

/** @param {any} step */
const stepText = (step) => `step ${step.index} (${step.kind === 'deliver' ? 'delivery of' : step.kind === 'drop' ? 'dropped' : 'delayed'} event "${step.event.id}" at time ${step.time})`;

/**
 * The values the expression's references had in a configuration, e.g. "worker.acked = true, db.durable = false".
 * @param {any} ast @param {any} config
 */
function valuesText(ast, config) {
  const seen = new Set();
  const parts = [];
  for (const path of exprRefs(ast)) {
    const key = path.join('.');
    if (seen.has(key)) continue;
    seen.add(key);
    let value;
    if (path.length === 1 && path[0] === 'time') value = config.time;
    else if (path.length === 2) {
      const m = config.machines?.[path[0]];
      value = m ? (path[1] === 'state' ? m.state : m.vars?.[path[1]]) : undefined;
    }
    parts.push(`${key} = ${value === undefined ? 'unknown' : JSON.stringify(value)}`);
  }
  return parts.join(', ');
}

/** @param {any} ev @param {any} trace @returns {ReturnType<typeof evalTraceProperty>} */
function traceInvariant(ev, trace) {
  const parsed = parseExpr(ev.expr);
  if (!parsed.ok) return { verdict: 'inconclusive', explanation: `The expression does not parse: ${parsed.error.message}` };
  const behaviors = exprRefs(parsed.ast).map((p) => p[0]).filter((n) => n !== 'time');
  const configs = [{ index: -1, config: trace.initial, text: 'the initial configuration', entities: unique(behaviors) }];
  trace.steps.forEach((/** @type {any} */ s, /** @type {number} */ i) => {
    if (!s.error) configs.push({ index: s.index ?? i, config: s.config, text: stepText(s), entities: s.responsible ?? [] });
  });
  const implication = parsed.ast.t === 'bin' && parsed.ast.op === '=>';
  let antecedentTrue = false;
  // A consequent that names no state or variable is a constant: the implication cannot fail through it.
  const constantConsequent = implication && exprRefs(/** @type {any} */ (parsed.ast).b).length === 0;
  const truths = evalBools(ev.expr, configs.map((c) => c.config));
  const antSrc = implication ? antecedentText(ev.expr) : null;
  const antecedents = antSrc ? evalBools(antSrc, configs.map((c) => c.config)) : [];
  for (const [i, c] of configs.entries()) {
    const r = truths[i];
    // An expression that cannot be evaluated is a violation, as in exegra prove (the same Lean evaluator).
    if (!r.ok) return { verdict: 'violated', stepIndex: c.index, entities: c.entities, explanation: `Invariant \`${ev.expr}\` cannot be evaluated in ${c.text}: ${r.message} An expression that cannot be evaluated violates the invariant, as in exegra prove.` };
    if (!r.value) return { verdict: 'violated', stepIndex: c.index, entities: c.entities, explanation: `Invariant \`${ev.expr}\` is false in ${c.text}: ${valuesText(parsed.ast, c.config)}.` };
    // The initial configuration does not count: an antecedent true only before any step exercised nothing.
    if (implication && c.index >= 0) {
      const a = antecedents[i];
      if (a && a.ok && a.value) antecedentTrue = true;
    }
  }
  // A trace without steps contributes nothing; an implication counts as exercised only once its antecedent was true
  // after some step and its consequent mentions something that can change.
  const exercised = trace.steps.length > 0 && (!implication || (antecedentTrue && !constantConsequent));
  const vacuous = implication && antecedentTrue && constantConsequent ? 'its consequent names no state or variable, so it is decided whatever happens' : undefined;
  return { verdict: 'holds', exercised, ...(vacuous ? { vacuous } : {}), explanation: `Invariant \`${ev.expr}\` held in the initial configuration and after each of ${plural(configs.length - 1, 'step', 'steps')}.` };
}

/**
 * Indices of the steps in which a matcher occurs.
 * @param {any} trace @param {any} matcher
 */
export function occurrences(trace, matcher) {
  // Matcher.hit of formal/Exegra/ProveB.lean, the matcher exegra prove uses.
  const m = matcher.event !== undefined ? { event: matcher.event } : { transition: matcher.transition };
  /** @type {boolean[]} */
  const hits = leanClaims('claims.matcherHits', { matcher: m, steps: occSteps(trace) });
  /** @type {number[]} */
  const out = [];
  hits.forEach((hit, i) => { if (hit) out.push(i); });
  return out;
}

/**
 * Source text of the antecedent when the expression's top-level operator is "=>", else null.
 * The first "=>" outside parentheses and string literals is the top-level one (lowest precedence, right associative).
 * @param {any} src @returns {string|null}
 */
export function antecedentText(src) {
  if (typeof src !== 'string') return null;
  const parsed = parseExpr(src);
  if (!parsed.ok || parsed.ast.t !== 'bin' || parsed.ast.op !== '=>') return null;
  let depth = 0;
  for (let i = 0; i < src.length; i++) {
    const c = src[i];
    if (c === '"' || c === "'") { const end = src.indexOf(c, i + 1); if (end < 0) break; i = end; continue; }
    if (c === '(') depth++;
    else if (c === ')') depth--;
    else if (depth === 0 && c === '=' && src[i + 1] === '>') return src.slice(0, i).trim();
  }
  return null;
}

/**
 * The unguarded transitions that fired although another enabled, unguarded transition of the same behavior on the same
 * event and state was declared after them: the engine takes the first in declaration order, so the order
 * decided. A later transition with a guard is not reported: whether its guard held is not examined here.
 * @param {Model} model @param {any} trace @returns {string[]}
 */
export function orderDecisions(model, trace) {
  /** @type {Set<string>} */
  const out = new Set();
  const faults = (Array.isArray(trace.faults) ? trace.faults : []).map((/** @type {string} */ id) => model.entities.get(id)?.data).filter(Boolean);
  const targeted = (/** @type {string} */ kind, /** @type {string} */ tid) => faults.some((/** @type {any} */ f) => f.kind === kind && f.transition === tid);
  for (const step of trace.steps) {
    for (const f of Array.isArray(step.fired) ? step.fired : []) {
      const siblings = (model.byKind.transition ?? []).filter((t) => t.owner === f.behavior);
      const at = siblings.findIndex((t) => t.id === f.transition);
      // A fired transition with a guard is a priority rule (its guard decided); only an unguarded winner leaves the order alone deciding.
      if (f.guard !== null && f.guard !== undefined && String(f.guard).trim() !== '') continue;
      for (const s of at < 0 ? [] : siblings.slice(at + 1)) {
        if (s.data.from !== f.from || s.data.on !== step.event?.id) continue;
        if (typeof s.data.guard === 'string' && s.data.guard.trim() !== '') continue;
        if (s.data.faultOnly === true && !targeted('enable-transition', s.id)) continue;
        if (targeted('disable-transition', s.id)) continue;
        out.add(`"${f.transition}" fired where "${s.id}" (unguarded, also enabled) is declared after it on event "${step.event.id}" in behavior "${f.behavior}"`);
      }
    }
  }
  return [...out];
}

/** @param {any} m */
const matcherId = (m) => m.event ?? m.transition;

/** @param {any} ev @param {any} trace @returns {ReturnType<typeof evalTraceProperty>} */
function tracePrecedes(ev, trace) {
  const firsts = occurrences(trace, ev.first);
  const thens = occurrences(trace, ev.then);
  // An event is delivered before the transitions it triggers fire, so a
  // delivery of the "first" event in the same step counts as earlier.
  const sameStepOk = ev.first.event !== undefined && ev.then.transition !== undefined;
  // An occurrence is the system's when a transition fired it or emitted its event; a scripted delivery is the
  // scenario's own input, so an order the script itself dictates shows nothing about the system.
  /** @param {any} m @param {number} i */
  const bySystem = (m, i) => m.event === undefined || trace.steps[i].event?.source?.kind !== 'scenario';
  // The monitor of the form (Form.step of formal/Exegra/ProveB.lean), as exegra prove runs it.
  const mon = leanClaims('claims.formViolation', { form: { method: 'precedes', first: ev.first, then: ev.then }, steps: occSteps(trace) });
  if (typeof mon.violatedAt === 'number') {
    const t = mon.violatedAt;
    const step = trace.steps[t];
    return { verdict: 'violated', stepIndex: step.index ?? t, entities: unique([...(step.responsible ?? []), matcherId(ev.first)]), exercised: true, explanation: `The ${matcherText(ev.then)} occurs in ${stepText(step)} with no earlier occurrence of the ${matcherText(ev.first)}.` };
  }
  const witnessed = thens.some((t) => bySystem(ev.then, t) || firsts.some((f) => (f < t || (sameStepOk && f === t)) && bySystem(ev.first, f)));
  const vacuous = thens.length && !witnessed ? `every occurrence of the ${matcherText(ev.then)} and of the ${matcherText(ev.first)} is a delivery from the scenario script, so the order is the script's, not the system's` : undefined;
  return { verdict: 'holds', exercised: witnessed, ...(vacuous ? { vacuous } : {}), explanation: thens.length ? `Each of the ${plural(thens.length, 'occurrence', 'occurrences')} of the ${matcherText(ev.then)} had an earlier occurrence of the ${matcherText(ev.first)}.` : `The ${matcherText(ev.then)} did not occur, so the ordering was not exercised.` };
}

/**
 * Within: the monitor of the form (Form.step, formal/Exegra/ProveB/Core.lean) over the steps. A trace that
 * ended with a trigger unanswered is a violation only once it is finished (absence).
 * @param {any} ev @param {any} trace @returns {ReturnType<typeof evalTraceProperty>}
 */
function traceWithin(ev, trace) {
  const mon = leanClaims('claims.formViolation', { form: { method: 'within', trigger: ev.trigger, response: ev.response, bound: ev.bound }, steps: occSteps(trace) });
  const triggers = occurrences(trace, ev.trigger);
  const entities = [matcherId(ev.trigger), matcherId(ev.response)];
  if (typeof mon.violatedAt === 'number') {
    const step = trace.steps[mon.violatedAt];
    return { verdict: 'violated', stepIndex: step.index ?? mon.violatedAt, entities: unique([...(step.responsible ?? []), ...entities]), exercised: true, explanation: `The ${matcherText(ev.response)} did not follow an occurrence of the ${matcherText(ev.trigger)} within ${ev.bound} time units: ${stepText(step)} is past that bound.` };
  }
  if (mon.pending) {
    return { verdict: 'violated', absence: true, entities, exercised: true, explanation: `The ${matcherText(ev.trigger)} occurred, and no ${matcherText(ev.response)} followed it within ${ev.bound} time units before the trace ended.` };
  }
  return { verdict: 'holds', exercised: triggers.length > 0, explanation: triggers.length ? `Each occurrence of the ${matcherText(ev.trigger)} was followed by the ${matcherText(ev.response)} within ${ev.bound} time units.` : `The ${matcherText(ev.trigger)} did not occur, so the bound was not exercised.` };
}

/**
 * Quiet after: the monitor of the form over the steps. No forbidden occurrence is later than the first
 * trigger's time plus the bound.
 * @param {any} ev @param {any} trace @returns {ReturnType<typeof evalTraceProperty>}
 */
function traceQuietAfter(ev, trace) {
  const mon = leanClaims('claims.formViolation', { form: { method: 'quiet-after', trigger: ev.trigger, forbidden: ev.forbidden, bound: ev.bound }, steps: occSteps(trace) });
  const triggers = occurrences(trace, ev.trigger);
  if (typeof mon.violatedAt === 'number') {
    const step = trace.steps[mon.violatedAt];
    return { verdict: 'violated', stepIndex: step.index ?? mon.violatedAt, entities: unique([...(step.responsible ?? []), matcherId(ev.trigger), matcherId(ev.forbidden)]), exercised: true, explanation: `The ${matcherText(ev.forbidden)} occurs in ${stepText(step)}, more than ${ev.bound} time units after the ${matcherText(ev.trigger)}.` };
  }
  return { verdict: 'holds', exercised: triggers.length > 0, explanation: triggers.length ? `No ${matcherText(ev.forbidden)} occurred more than ${ev.bound} time units after the ${matcherText(ev.trigger)}.` : `The ${matcherText(ev.trigger)} did not occur, so the bound was not exercised.` };
}

/**
 * Why a matcher cannot occur in the scenario of a trace, or null when it can.
 * @param {Model} model @param {any} matcher @param {any} trace
 * @returns {string|null}
 */
function cannotOccur(model, matcher, trace) {
  const sc = model.entities.get(trace.scenarioId);
  /** @type {string[]} */
  const behaviorIds = Array.isArray(sc?.data.behaviors) ? sc.data.behaviors : [];
  const behaviors = new Set(behaviorIds);
  if (matcher.transition !== undefined) {
    const t = model.entities.get(matcher.transition);
    if (t && t.kind === 'transition' && !behaviors.has(/** @type {string} */ (t.owner))) {
      return `belongs to behavior "${t.owner}", which is not part of scenario "${trace.scenarioId}"; it cannot occur in this scenario`;
    }
    return null;
  }
  if (matcher.event === undefined) return null;
  const transitions = (model.byKind.transition ?? []).filter((t) => behaviors.has(/** @type {string} */ (t.owner)));
  if (transitions.some((t) => t.data.on === matcher.event)) return null;
  if (transitions.some((t) => (Array.isArray(t.data.effects) ? t.data.effects : []).some((/** @type {any} */ fx) => fx && typeof fx === 'object' && fx.emit === matcher.event))) return null;
  if ((Array.isArray(sc?.data.steps) ? sc.data.steps : []).some((/** @type {any} */ st) => st?.event === matcher.event)) return null;
  const faultIds = Array.isArray(trace.faults) ? trace.faults : [];
  if (faultIds.some((/** @type {string} */ id) => { const fl = model.entities.get(id); return fl?.data.kind === 'inject-event' && fl.data.event === matcher.event; })) return null;
  return "is triggered by no transition of this scenario's behaviors and is neither a step event, emitted by those behaviors, nor injected by a declared fault; it cannot occur in this scenario";
}

/** @param {Model} model @param {any} ev @param {any} trace @returns {ReturnType<typeof evalTraceProperty>} */
function traceNever(model, ev, trace) {
  const hits = occurrences(trace, ev.occurs);
  if (hits.length) {
    const step = trace.steps[hits[0]];
    return { verdict: 'violated', stepIndex: step.index ?? hits[0], entities: unique([...(step.responsible ?? []), matcherId(ev.occurs)]), explanation: `The ${matcherText(ev.occurs)} occurs in ${stepText(step)}, but it was never to occur.` };
  }
  const cannot = cannotOccur(model, ev.occurs, trace);
  if (cannot) return { verdict: 'inconclusive', explanation: `The ${matcherText(ev.occurs)} ${cannot}, so its absence shows nothing.` };
  return { verdict: 'holds', explanation: `The ${matcherText(ev.occurs)} did not occur in the ${plural(trace.steps.length, 'step', 'steps')} of the trace.` };
}

/** @param {any} ev @param {any} trace @returns {ReturnType<typeof evalTraceProperty>} */
function traceEventually(ev, trace) {
  /** @type {string[]} */
  const held = [];
  if (ev.occurs !== undefined) {
    const hits = occurrences(trace, ev.occurs);
    if (!hits.length) return { verdict: 'violated', absence: true, entities: [matcherId(ev.occurs)], explanation: `The ${matcherText(ev.occurs)} never occurs in the ${plural(trace.steps.length, 'step', 'steps')} of the trace.` };
    // A delivery of an event the scenario script itself delivers is the environment's input, not a
    // reaction of the system: it cannot witness "eventually". Only deliveries that a transition emitted
    // (or that the system produced in some other way than the script) count.
    const reactions = ev.occurs.event === undefined ? hits : hits.filter((i) => trace.steps[i].event?.source?.kind !== 'scenario');
    if (!reactions.length) {
      return { verdict: 'inconclusive', explanation: `The ${matcherText(ev.occurs)} occurs only as the scenario's own scripted input (step ${trace.steps[hits[0]].index ?? hits[0]}), which shows nothing about the system's reaction, so the claim is not reported as verified. Wait for a reaction of the system to that input, or state the claim with a transition as the occurrence.` };
    }
    held.push(`The ${matcherText(ev.occurs)} occurs first in step ${trace.steps[reactions[0]].index ?? reactions[0]}.`);
  }
  if (ev.expr !== undefined) {
    const parsed = parseExpr(ev.expr);
    if (!parsed.ok) return { verdict: 'inconclusive', explanation: `The expression does not parse: ${parsed.error.message}` };
    const [r] = evalBools(ev.expr, [trace.final]);
    if (!r.ok) return { verdict: 'violated', absence: true, entities: unique(exprRefs(parsed.ast).map((p) => p[0]).filter((n) => n !== 'time')), explanation: `\`${ev.expr}\` cannot be evaluated in the final configuration of the trace: ${r.message} An expression that cannot be evaluated is a violation, as in exegra prove.` };
    if (!r.value) return { verdict: 'violated', absence: true, entities: unique(exprRefs(parsed.ast).map((p) => p[0]).filter((n) => n !== 'time')), explanation: `\`${ev.expr}\` is false in the final configuration of the trace: ${valuesText(parsed.ast, trace.final)}.` };
    held.push(`\`${ev.expr}\` holds in the final configuration.`);
  }
  return { verdict: 'holds', explanation: held.join(' ') || 'Nothing was required.' };
}

/**
 * Whether a trace-method claim only refers to behaviors of the given scenario.
 * @param {Model} model @param {any} ev @param {Set<string>} behaviors
 */
export function applicable(model, ev, behaviors) {
  /** @param {any} m */
  const matcherOk = (m) => {
    if (!m || typeof m !== 'object') return false;
    if (typeof m.event === 'string') return true;
    const t = typeof m.transition === 'string' ? model.entities.get(m.transition) : undefined;
    return !!t && t.kind === 'transition' && behaviors.has(/** @type {string} */ (t.owner));
  };
  /** @param {any} src */
  const exprOk = (src) => {
    if (typeof src !== 'string') return false;
    const p = parseExpr(src);
    if (!p.ok) return false;
    return exprRefs(p.ast).every((path) => (path.length === 1 ? path[0] === 'time' : behaviors.has(path[0])));
  };
  switch (ev.method) {
    case 'state-invariant': return exprOk(ev.expr);
    case 'precedes': return matcherOk(ev.first) && matcherOk(ev.then);
    case 'within': return matcherOk(ev.trigger) && matcherOk(ev.response);
    case 'quiet-after': return matcherOk(ev.trigger) && matcherOk(ev.forbidden);
    case 'never': return matcherOk(ev.occurs);
    case 'eventually': return (ev.occurs !== undefined || ev.expr !== undefined) && (ev.occurs === undefined || matcherOk(ev.occurs)) && (ev.expr === undefined || exprOk(ev.expr));
  }
  return false;
}

/** @param {any} trace */
export const describeOutcome = (trace) => (trace.outcome === 'running' ? 'not finished' : trace.outcome === 'step-limit' ? 'cut off at its step limit' : trace.outcome === 'error' ? 'ended by an error' : trace.outcome);
