// Reality parameters and their sources: the numbers of a specification that stand for the world (a capacity, an
// arrival rate, a service demand, a link's latency, a delay or timer, a contract timeout, a failure rate), each with
// where it comes from (docs/simulation.md, "Parameter sources"). Read by the validator (gap.parameter-unsourced,
// gap.parameter-uncalibrated), the parameters command and the scope of a metric-bound result. Pure.

import { scenarioMachineIds } from './pool-rules.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/**
 * @typedef {'requirement'|'measurement'|'assumed'|'to-be-measured'|'citation'} SourceKind
 * @typedef {{entity: string, entityKind: string, kind: 'resource'|'workload'|'link'|'demand'|'delay'|'timer'|'contract-timeout'|'failure-rate', field: string, value: any, source: {kind: SourceKind, ref?: string}|null}} Parameter
 */

const SOURCE_KINDS = ['requirement', 'measurement', 'assumed', 'to-be-measured'];
const isObj = (/** @type {unknown} */ v) => !!v && typeof v === 'object' && !Array.isArray(v);

/**
 * Where a parameter comes from: a `{kind, ref?, date?}` map, or the id of an entity (an assumption is assumed, an
 * evidence entity a measurement, a claim a requirement, anything else a citation); null when there is neither.
 * @param {Model} model @param {any} src @returns {{kind: SourceKind, ref?: string}|null}
 */
export function sourceOf(model, src) {
  if (isObj(src) && SOURCE_KINDS.includes(src.kind)) return { kind: src.kind, ...(typeof src.ref === 'string' ? { ref: src.ref } : {}) };
  if (typeof src === 'string' && src) {
    const e = model.entities.get(src);
    if (!e) return null;
    const kind = e.kind === 'assumption' ? 'assumed' : e.kind === 'evidence' ? 'measurement' : e.kind === 'claim' ? 'requirement' : 'citation';
    return { kind, ref: src };
  }
  return null;
}

/** A delay that is a parameter: present and not zero. @param {any} after */
const isDelay = (after) => after !== undefined && after !== null && after !== 0 && after !== '0';

/**
 * Every reality parameter of the specification, in a stable order (by kind of entity, then declaration).
 * @param {Model} model @returns {Parameter[]}
 */
export function realityParameters(model) {
  /** @type {Parameter[]} */
  const out = [];
  const add = (/** @type {Entity} */ e, /** @type {Parameter['kind']} */ kind, /** @type {string} */ field, /** @type {any} */ value, /** @type {any} */ src) => {
    out.push({ entity: e.id, entityKind: e.kind, kind, field, value, source: sourceOf(model, src) });
  };
  const d = (/** @type {Entity} */ e) => /** @type {any} */ (e.data);
  for (const r of model.byKind.resource ?? []) add(r, 'resource', 'capacity', d(r).capacity, d(r).source);
  for (const w of model.byKind.workload ?? []) if (d(w).kind !== 'trace') add(w, 'workload', 'kind', d(w).kind, d(w).source);
  for (const l of model.byKind.link ?? []) if (d(l).latency !== undefined || d(l).bandwidth !== undefined) add(l, 'link', d(l).latency !== undefined ? 'latency' : 'bandwidth', d(l).latency ?? d(l).bandwidth, d(l).source);
  for (const t of model.byKind.transition ?? []) {
    const effects = Array.isArray(d(t).effects) ? d(t).effects : [];
    effects.forEach((/** @type {any} */ fx, /** @type {number} */ i) => {
      if (!isObj(fx)) return;
      if (isDelay(fx.after)) add(t, fx.timer !== undefined ? 'timer' : 'delay', `effects[${i}].after`, fx.after, (isObj(fx.after) ? fx.after.source : undefined) ?? fx.source);
      if (fx.demand !== undefined) add(t, 'demand', `effects[${i}].demand`, fx.demand, (isObj(fx.demand) ? fx.demand.source : undefined) ?? fx.source);
    });
  }
  for (const c of model.byKind.contract ?? []) if (d(c).timeoutMs !== undefined) add(c, 'contract-timeout', 'timeoutMs', d(c).timeoutMs, d(c).timeoutSource);
  for (const f of model.byKind.failureMode ?? []) if (isObj(d(f).rate)) add(f, 'failure-rate', 'rate', d(f).rate.value, d(f).rate.source);
  return out;
}

/**
 * The entities a scenario's runs read parameters from: the transitions of its behaviours, the resources their effects
 * use or acquire, the workloads it names and the links between the subjects of its behaviours.
 * @param {Model} model @param {string} scenarioId @returns {Set<string>}
 */
export function scenarioParameterEntities(model, scenarioId) {
  const sc = model.entities.get(scenarioId);
  /** @type {Set<string>} */
  const out = new Set();
  if (!sc) return out;
  const subjects = new Set();
  for (const bid of scenarioMachineIds(model, sc)) {
    const b = model.entities.get(bid);
    if (!b) continue;
    if (typeof (/** @type {any} */ (b.data).subject) === 'string') subjects.add(/** @type {any} */ (b.data).subject);
    for (const t of model.byKind.transition ?? []) {
      if (t.owner !== bid) continue;
      out.add(t.id);
      for (const fx of Array.isArray(/** @type {any} */ (t.data).effects) ? /** @type {any} */ (t.data).effects : []) {
        if (isObj(fx) && typeof fx.use === 'string') out.add(fx.use);
        if (isObj(fx) && typeof fx.acquire === 'string') out.add(fx.acquire);
      }
    }
  }
  for (const w of Array.isArray(/** @type {any} */ (sc.data).workloads) ? /** @type {any} */ (sc.data).workloads : []) if (typeof w === 'string') out.add(w);
  for (const l of model.byKind.link ?? []) {
    const ld = /** @type {any} */ (l.data);
    if (subjects.has(ld.from) || subjects.has(ld.to)) out.add(l.id);
  }
  return out;
}

/** Whether a parameter rests on a number nobody measured yet. @param {Parameter} p */
export const isAssumed = (p) => p.source?.kind === 'assumed' || p.source?.kind === 'to-be-measured';

/**
 * The assumed or to-be-measured parameters the scenarios of a metric-bound claim read, when the claim has no
 * calibratedBy; empty when it has one.
 * @param {Model} model @param {any} ev the claim's evaluate @param {Parameter[]} [params]
 * @returns {Parameter[]}
 */
export function uncalibratedFor(model, ev, params = realityParameters(model)) {
  if (Array.isArray(ev?.calibratedBy) && ev.calibratedBy.length) return [];
  const sids = (Array.isArray(ev?.scenarios) ? ev.scenarios : [ev?.scenarios]).filter((/** @type {any} */ s) => typeof s === 'string');
  const read = new Set(sids.flatMap((/** @type {string} */ s) => [...scenarioParameterEntities(model, s)]));
  return params.filter((p) => isAssumed(p) && read.has(p.entity));
}

/**
 * Every assumed or to-be-measured parameter that a metric-bound claim without calibratedBy reads, with the claims.
 * @param {Model} model @param {Parameter[]} [params]
 * @returns {{parameter: Parameter, claims: string[]}[]}
 */
export function uncalibratedParameters(model, params = realityParameters(model)) {
  /** @type {Map<Parameter, string[]>} */
  const by = new Map();
  for (const c of model.byKind.claim ?? []) {
    const ev = /** @type {any} */ (c.data).evaluate;
    if (!isObj(ev) || ev.method !== 'metric-bound') continue;
    for (const p of uncalibratedFor(model, ev, params)) {
      if (!by.has(p)) by.set(p, []);
      /** @type {string[]} */ (by.get(p)).push(c.id);
    }
  }
  return [...by].map(([parameter, claims]) => ({ parameter, claims }));
}

/** A parameter as text: "effects[0].after of transition t". @param {Parameter} p */
export const parameterText = (p) => `${p.kind} ${p.field}`;
