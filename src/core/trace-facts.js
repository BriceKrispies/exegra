// Facts about what can produce a trace occurrence, read from the declarations: the events a transition's effects
// emit, the transitions faults enable, the occurrences a scenario script or a fault supplies. Shared by the trace
// claims (src/core/claims/) and the claim strength analysis (src/core/claim-strength.js).

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */

/** The effects of a transition that are objects. @param {Entity} t @returns {any[]} */
export function effectsOf(t) {
  const fx = t.data.effects;
  return (Array.isArray(fx) ? fx : fx === undefined || fx === null ? [] : [fx]).filter((x) => x && typeof x === 'object');
}

/** The event an effect emits (an emit, a timer, or a resource outcome), or undefined. @param {any} fx */
export function emittedEvent(fx) {
  return typeof fx.emit === 'string' ? fx.emit : typeof fx.then === 'string' ? fx.then : typeof fx.refused === 'string' ? fx.refused : undefined;
}

/**
 * Whether an effect can emit the event: as its emit, or as either outcome of a resource (then or refused).
 * Unlike emittedEvent, a resource effect counts for both its outcomes.
 * @param {any} fx @param {string} event
 */
export function effectEmits(fx, event) {
  return !!fx && typeof fx === 'object' && (fx.emit === event || fx.then === event || fx.refused === event);
}

/** @param {any} m */
export const matcherText = (m) => (m && m.event !== undefined ? `event "${m.event}"` : `transition "${m?.transition}"`);

/** The transitions the enable-transition faults among faultIds enable. @param {Model} model @param {string[]} faultIds */
export function enabledTransitions(model, faultIds) {
  /** @type {Set<string>} */
  const out = new Set();
  for (const id of faultIds) {
    const f = model.entities.get(id);
    if (f?.kind === 'fault' && f.data.kind === 'enable-transition' && typeof f.data.transition === 'string') out.add(f.data.transition);
  }
  return out;
}

/** Whether any of the faults enables one of the transitions. @param {Model} model @param {string[]} faultIds @param {string[]} transitionIds */
export function enablesAny(model, faultIds, transitionIds) {
  const enabled = enabledTransitions(model, faultIds);
  return transitionIds.some((t) => enabled.has(t));
}

/**
 * Whether a scenario supplies the event itself: a step of its script delivers it, or one of its faults injects it.
 * @param {Model} model @param {Entity|undefined} scenario @param {string} event
 */
export function scenarioSupplies(model, scenario, event) {
  const d = scenario?.data;
  return (Array.isArray(d?.steps) ? d.steps : []).some((/** @type {any} */ st) => st?.event === event)
    || (Array.isArray(d?.faults) ? d.faults : []).some((/** @type {string} */ id) => { const f = model.entities.get(id); return f?.kind === 'fault' && f.data.kind === 'inject-event' && f.data.event === event; });
}

/**
 * The faultOnly transitions that are the only way a matcher's occurrence can be produced, or [] when anything
 * else (a non-faultOnly transition, a scripted step, an injected event) can also produce it.
 * @param {Model} model @param {any} matcher @param {Entity[]} scenarios @returns {string[]}
 */
export function faultOnlyProducers(model, matcher, scenarios) {
  if (matcher.transition !== undefined) {
    const t = model.entities.get(matcher.transition);
    return t && t.kind === 'transition' && t.data.faultOnly === true ? [t.id] : [];
  }
  if (matcher.event === undefined) return [];
  const behaviors = new Set(scenarios.flatMap((s) => (Array.isArray(s.data.behaviors) ? s.data.behaviors : [])));
  if (scenarios.some((s) => scenarioSupplies(model, s, matcher.event))) return [];
  const emitters = (model.byKind.transition ?? []).filter((t) => behaviors.has(/** @type {string} */ (t.owner))
    && effectsOf(t).some((fx) => effectEmits(fx, matcher.event)));
  return emitters.length && emitters.every((t) => t.data.faultOnly === true) ? emitters.map((t) => t.id) : [];
}
