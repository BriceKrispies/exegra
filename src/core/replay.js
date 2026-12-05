// Replay of a recorded stream of real events through the behaviors of a scenario.
//
// A running Exegra records the events it really produces (src/app/traffic-recorder.js). This module
// checks such a stream against the self-model: the behaviors that the scenario names (in Exegra's own
// specification, `live-session`) are executed with the step semantics of the engine
// (docs/simulation.md, "Handling the head", phase 1 choice and phase 2 effects, expressions of
// src/core/expr.js), but the events delivered are the recorded ones, one at a time, in recorded order.
// The events the model emits are not queued for delivery: they become predictions, which a later
// recorded event must match.
//
// Why not the engine itself: the engine runs a whole scenario to quiescence from its input and
// delivers events with equal time in the order they were queued. A real run interleaves independent
// chains (a network answer, a file-watch notice, a claim evaluation) in whatever order they happen, so
// replaying it needs (1) one delivery at a time, driven from outside, and (2) any interleaving of the
// predicted events that respects causality (an event can only be matched after the delivery that
// predicted it), which is the same relaxation `exegra prove` explores for simultaneous events. The
// checker is therefore a pure incremental reimplementation of one engine step, without faults.
//
// Divergences (each reported under the claim real-runs-replay-through-self-model):
//   unknown-event   the recorded event is not an event of the model;
//   unpredicted     the event is one the model emits, but no pending prediction matches it;
//   not-allowed     an event some behavior consumes arrived (predicted, or from outside) and no behavior
//                   accepted it in its current state;
//   payload         a recorded payload value differs from the predicted one, or a predicted scalar field is
//                   absent from the recording;
//   missing         a prediction was not matched within `bound` recorded events (or by the end of a
//                   closed stream);
//   error           an expression of the model failed on the recorded payload;
//   state           the recording states the state a behavior is in after the event (an outside trace's `states`),
//                   and the model is in another;
//   time            with timing on (a recorded trace, src/core/recorded-trace.js), a matched output was recorded
//                   earlier or later than the delay of the effect that emitted it allows, beyond the tolerance;
//   measure         a row carries a probe reading (`measures`, docs/fidelity.md) and the model's reading of the resource
//                   the probe models (units held after the row, or the most held so far) is outside the probe's
//                   comparison; or the row names a probe the specification does not declare.
// Resources: the replay keeps the units each behavior holds per resource. `acquire` adds the effect's units (a literal,
// or a computed {expr} evaluated on the recorded event), `release` removes them, and `use` counts towards the most held
// at that moment but is not held across rows (its service time is not replayed). Every request is assumed granted at
// once: a replay drives no contention, and it does not predict the `then` or `refused` events of resource effects.
// Calibration: a variable declared `environment: true`, whose initial value stands for the environment at
// the start of the stream (a hash of a file on disk, a stored preference), and that no transition has
// written yet takes the recorded value the first time a prediction that reads it is compared. That is
// reported on the step, not as a divergence. Any other variable is never calibrated (WG-5685).
//
// Pure and deterministic: no clock (time is the recorded time, or sequence number, divided by the time scale), no I/O.
// Timing is checked here, not in Lean: the Lean replay (formal/Exegra/ProveB.lean) replays search paths, not
// recorded streams (EX-26).

import { engineInput } from './engine.js';
import { evaluate, parseExpr } from './expr.js';
import { probeComparison, agrees, relativeError, PROBE_READINGS } from './probes.js';
import { splitRuns } from './recorded-trace.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./engine.js').InputBehavior} InputBehavior */

export const REPLAY_CLAIM = 'real-runs-replay-through-self-model';
export const REPLAY_SCENARIO = 'live-session';
/** A prediction not matched within this many later recorded events is missing. */
export const DEFAULT_BOUND = 200;

/**
 * @typedef {{seq:number, id:string, payload?:Record<string, any>, inferred?:boolean, states?:Record<string, string>, untimed?:boolean, measures?:Record<string, number>}} RecordedEvent
 * @typedef {{kind:'unknown-event'|'unpredicted'|'not-allowed'|'payload'|'missing'|'error'|'state'|'time'|'measure', stepIndex:number, seq:number, event:string, explanation:string, behavior?:string, transition?:string, field?:string, direction?:'early'|'late', reason?:string, probe?:string, predicted?:number, measured?:number, tolerance?:string, expected?:{earliest:number, latest:number}, recorded?:number}} Divergence
 * @typedef {{seq:number, time:number, earliest:number, latest:number, event:string, payload:Record<string, any>, source:{kind:'transition', transition:string, behavior:string}, stepIndex:number, bindings:Record<string, string[]>, literals:string[], timer?:string}} Prediction
 * @typedef {{tolerance:number, scale:number}} Timing
 */

/** @template T @param {T} v @returns {T} */
const copy = (v) => (v === undefined ? v : JSON.parse(JSON.stringify(v)));
/** The declared types a behavior's expressions are evaluated with (its `types` in the engine input). @param {any} b */
const typesOf = (b) => (/** @type {string[]} */ path) => (b.types && Object.hasOwn(b.types, path.join('.')) ? b.types[path.join('.')] : undefined);
/** A delay of the engine input: a number, or a fixed distribution ({kind: 'fixed', value}); 0 when absent. @param {any} after */
export const delayOf = (after) => (typeof after === 'number' ? after : after && typeof after === 'object' && after.kind === 'fixed' && typeof after.value === 'number' ? after.value : 0);
/**
 * The delays a lowered delay allows, in model ticks: a number or fixed value exactly, a uniform its bounds, a table its
 * least and greatest value; [0, Infinity] for anything else. @param {any} after @returns {[number, number]}
 */
export function delayWindow(after) {
  if (after === undefined || after === null) return [0, 0];
  if (typeof after === 'number') return [after, after];
  if (after && typeof after === 'object') {
    if (after.kind === 'fixed' && typeof after.value === 'number') return [after.value, after.value];
    if (after.kind === 'uniform' && typeof after.lo === 'number' && typeof after.hi === 'number') return [after.lo, after.hi];
    if (after.kind === 'table' && Array.isArray(after.points) && after.points.length) {
      const xs = after.points.map((/** @type {any} */ p) => (Array.isArray(p) ? p[1] : NaN)).filter((/** @type {any} */ x) => typeof x === 'number' && Number.isFinite(x));
      if (xs.length) return [Math.min(...xs), Math.max(...xs)];
    }
  }
  return [0, Infinity];
}
/** @param {unknown} v */
const scalar = (v) => v === null || typeof v === 'string' || typeof v === 'number' || typeof v === 'boolean';

/**
 * Start a replay of the behaviors of `scenarioId` (default live-session).
 * @param {Model} model
 * `timing` checks the recorded time of each matched output against the delay of the effect that emitted it
 * (recorded time units: `scale` per model tick; `tolerance` in recorded units either side); without it time is
 * not checked, as for a stream numbered by sequence.
 * @param {{scenarioId?: string, bound?: number, timing?: Timing|null}} [opts]
 */
export function createReplay(model, opts = {}) {
  const scenarioId = opts.scenarioId ?? REPLAY_SCENARIO;
  const bound = opts.bound ?? DEFAULT_BOUND;
  const timing = opts.timing ?? null;
  const scale = timing ? timing.scale : 1;
  const input = engineInput(model, scenarioId, []);
  /** @type {InputBehavior[]} */
  const behaviors = input.behaviors;
  const eventIds = new Set(input.events.map((e) => e.id));
  /** Events some transition of the run emits (internal), and events some transition consumes. */
  const emitters = new Map();
  const consumers = new Map();
  for (const b of behaviors) for (const t of b.transitions) {
    if (t.faultOnly) continue;
    if (!consumers.has(t.on)) consumers.set(t.on, new Set());
    consumers.get(t.on).add(b.id);
    for (const fx of t.effects) if (fx && typeof fx.emit === 'string') {
      if (!emitters.has(fx.emit)) emitters.set(fx.emit, new Set());
      emitters.get(fx.emit).add(b.id);
    }
  }
  /** Correlation fields: the event's declared correlation, and requestId. Never compared, only matched. */
  const correlationOf = (/** @type {string} */ id) => {
    const e = model.entities.get(id);
    const c = typeof e?.data?.correlation === 'string' ? e.data.correlation : null;
    return c ? [c, 'requestId'] : ['requestId'];
  };

  /** The transition `tid` of behaviour `bid` as the specification declares it, when it lists effects. */
  const specTransition = (/** @type {string} */ bid, /** @type {string} */ tid) => {
    const ts = model.entities.get(bid)?.data?.transitions;
    const spec = Array.isArray(ts) ? ts.find((/** @type {any} */ x) => x && x.id === tid) : null;
    return spec && Array.isArray(spec.effects) ? spec : null;
  };
  /**
   * The delay of a timer an implementation-level machine computes at run time ({expr, simulate}): the engine input
   * carries only the simulated stand-in, but a replay has the recorded event the transition fires on, so it evaluates
   * the expression on it, as the implementation does. Null when the effect is not such a timer or the expression
   * does not give a non-negative number.
   * @param {string} bid @param {string} tid @param {any} fx @param {(e: string) => any} val
   * @returns {[number, number] | null}
   */
  const runtimeDelay = (bid, tid, fx, val) => {
    const spec = specTransition(bid, tid);
    if (!spec) return null;
    const timers = spec.effects.filter((/** @type {any} */ e) => e && e.emit === fx.emit && e.after && typeof e.after === 'object' && typeof e.after.expr === 'string' && 'simulate' in e.after);
    if (timers.length !== 1) return null;
    let v;
    try { v = val(timers[0].after.expr); } catch { return null; }
    return typeof v === 'number' && Number.isFinite(v) && v >= 0 ? [v, v] : null;
  };

  /** @type {Record<string, {state:string, vars:Record<string, any>}>} */
  let machines = {};
  for (const b of behaviors) {
    machines[b.id] = { state: b.initial, vars: Object.fromEntries(b.variables.map((v) => [v.name, copy(v.initial)])) };
  }
  const initialMachines = copy(machines);
  /**
   * Variables that stand for the environment at the start of the stream and are still at their declared initial
   * value: "<behavior>\u0000<name>". Only a variable declared `environment: true` is calibrated (WG-5685); any other
   * value that differs from the prediction is a divergence.
   */
  const environment = (/** @type {string} */ bid, /** @type {string} */ name) => {
    const vars = model.entities.get(bid)?.data?.variables;
    return Array.isArray(vars) && vars.some((/** @type {any} */ v) => v && v.name === name && v.environment === true);
  };
  const uncalibrated = new Set(behaviors.flatMap((b) => b.variables.filter((v) => environment(b.id, v.name)).map((v) => `${b.id}\u0000${v.name}`)));

  /** @type {Prediction[]} */
  let pending = [];
  /** Units held per resource, per behavior and in total, and the most held in total so far. */
  /** @type {Record<string, Record<string, number>>} */
  let holds = {};
  /** @type {Record<string, number>} */
  const maxHeld = {};
  /** Every comparison of a recorded probe reading with the model's. @type {any[]} */
  const measures = [];
  /** @type {any[]} */
  const steps = [];
  /** @type {Divergence[]} */
  const divergences = [];
  let predictionSeq = 0;
  let time = 0;
  let finished = false;

  const configOf = () => ({
    time,
    machines: copy(machines),
    pending: pending.map((p) => ({ seq: p.seq, time: p.time, event: p.event, payload: copy(p.payload), source: { ...p.source } })),
  });
  const initial = { time: 0, machines: initialMachines, pending: [] };

  /**
   * The value of a reference path for a behavior, reading `cfg`.
   * @param {Record<string, {state:string, vars:Record<string, any>}>} cfg @param {string} bid @param {Record<string, any>} payload
   */
  const resolver = (cfg, bid, payload) => (/** @type {string[]} */ path) => {
    if (path.length === 1 && path[0] === 'time') return time;
    if (path[0] === 'event') return path.length === 2 ? payload[path[1]] : undefined;
    if (path.length === 1) return cfg[bid]?.vars[path[0]];
    if (path.length === 2 && cfg[path[0]]) return path[1] === 'state' ? cfg[path[0]].state : cfg[path[0]].vars[path[1]];
    return undefined;
  };

  /** The variable an expression is exactly a reference to, as [behavior, name], or null. @param {string} src @param {string} bid */
  const varRef = (src, bid) => {
    const r = parseExpr(src);
    if (!r.ok || r.ast.t !== 'ref') return null;
    const p = r.ast.path;
    if (p.length === 1 && p[0] !== 'time' && p[0] in (machines[bid]?.vars ?? {})) return [bid, p[0]];
    if (p.length === 2 && machines[p[0]] && p[1] !== 'state' && p[1] in machines[p[0]].vars) return [p[0], p[1]];
    return null;
  };

  /** @param {Divergence} d */
  const diverge = (d) => { divergences.push(d); return d; };

  /**
   * The units of a resource effect: 1 when absent, a literal integer, or a computed {expr} evaluated on the recorded
   * event; anything but a whole number in [1, 2^32) fails the step, with the engine's message.
   * @param {any} fx @param {string} r @param {(v: any) => any} val
   */
  function unitsOf(fx, r, val) {
    const spec = fx.units;
    const v = spec === undefined ? 1 : spec && typeof spec === 'object' && typeof spec.expr === 'string' ? val(spec.expr) : spec;
    if (!(typeof v === 'number' && Number.isInteger(v) && v >= 1 && v < 2 ** 32)) throw new Error(`Effect units of "${r}" evaluated to ${JSON.stringify(v)}, not a whole number in [1, 2^32).`);
    return v;
  }

  /**
   * Compare the probe readings a row carries with the model's reading of the resource each probe models, after the
   * row's effects: `held` (units held now, by every behavior) or `max-held` (the most held at any point so far).
   * @param {number} index @param {RecordedEvent} ev @param {Divergence[]} here
   */
  const probes = model.byKind.probe ?? [];
  function compareMeasures(index, ev, here) {
    // A recording keys readings by the registry's reading id (src/core/probes.js); a probe binds a reading to the
    // model through `reads`. A reading the registry does not know is a divergence; a known reading no probe reads is
    // an observation the specification makes no prediction about, and is not compared.
    const got = ev.measures ?? {};
    for (const readingId of Object.keys(got)) {
      if (!Object.hasOwn(PROBE_READINGS, readingId))
        here.push(diverge({ kind: 'measure', reason: 'unknown-reading', probe: readingId, stepIndex: index, seq: ev.seq, event: ev.id, explanation: `The recording carries the reading "${readingId}", which is not in the probe registry.` }));
    }
    for (const probe of probes) {
      const d = /** @type {any} */ (probe.data);
      if (typeof d.reads !== 'string' || !Object.hasOwn(got, d.reads)) continue;
      const measured = /** @type {number} */ (got[d.reads]);
      const probeId = probe.id;
      const r = d.models?.resource;
      const reading = d.models?.reading;
      const cmp = probeComparison(d.comparison ?? 'exact');
      if (!cmp || typeof r !== 'string') continue; // a malformed probe is a validation error, not a divergence
      const predicted = reading === 'max-held' ? maxHeld[r] ?? 0 : Object.values(holds[r] ?? {}).reduce((a, n) => a + n, 0);
      const ok = agrees(cmp, measured, predicted);
      const tol = cmp.exact ? 'exact' : cmp.text;
      measures.push({ stepIndex: index, seq: ev.seq, event: ev.id, probe: probeId, resource: r, reading, predicted, measured, relativeError: relativeError(measured, predicted), comparison: tol, agrees: ok });
      if (!ok) here.push(diverge({ kind: 'measure', probe: probeId, predicted, measured, tolerance: tol, stepIndex: index, seq: ev.seq, event: ev.id, explanation: `Probe ${probeId} read ${measured} after ${ev.id}, but the model's ${reading} of ${r} is ${predicted}${cmp.exact ? '' : `, outside the tolerance ${tol}`} (relative error ${relativeError(measured, predicted) ?? 'undefined'}).` }));
    }
  }

  /**
   * The best pending prediction for a recorded event: same event, matching correlation when both carry it, oldest first.
   * @param {RecordedEvent} ev
   */
  function findPrediction(ev) {
    const keys = correlationOf(ev.id);
    const payload = ev.payload ?? {};
    const same = pending.filter((p) => p.event === ev.id);
    if (!same.length) return null;
    const exact = same.find((p) => keys.some((k) => k in payload && k in p.payload && p.payload[k] === payload[k]));
    if (exact) return exact;
    // Otherwise the prediction whose payload agrees with the recorded one on the most scalar fields, then (with timing)
    // one whose window holds the recorded time; the oldest on a tie.
    let best = same[0];
    let bestScore = -1;
    for (const p of same) {
      let score = 0;
      for (const [k, v] of Object.entries(p.payload)) if (scalar(v) && k in payload && payload[k] === v) score++;
      if (timing && !ev.untimed && !timeOff(p, ev.seq)) score += 0.5;
      if (score > bestScore) { best = p; bestScore = score; }
    }
    return best;
  }

  /**
   * Whether a recorded time is outside a prediction's window by more than the tolerance: 'early', 'late' or null.
   * @param {Prediction} p @param {number} recorded
   */
  function timeOff(p, recorded) {
    if (!timing) return null;
    if (recorded < p.earliest * scale - timing.tolerance) return 'early';
    if (recorded > p.latest * scale + timing.tolerance) return 'late';
    return null;
  }

  /**
   * Deliver one recorded event.
   * @param {RecordedEvent} ev
   */
  function consume(ev) {
    const index = steps.length;
    time = ev.seq / scale;
    const payload = copy(ev.payload ?? {});
    /** @type {Divergence[]} */
    const here = [];
    /** @type {{behavior:string, variable:string, value:any}[]} */
    const calibrated = [];
    /** @type {any} */
    let source = { kind: 'recorded', ...(ev.inferred ? { inferred: true } : {}) };

    if (!eventIds.has(ev.id)) {
      here.push(diverge({ kind: 'unknown-event', stepIndex: index, seq: ev.seq, event: ev.id, explanation: `"${ev.id}" is not an event of the specification: the self-model has no name for something the running application did.` }));
      return record(index, ev, payload, source, [], [], [], here, calibrated);
    }

    const internal = emitters.has(ev.id);
    if (internal) {
      const p = findPrediction(ev);
      if (!p) {
        const by = [...emitters.get(ev.id)].join(', ');
        here.push(diverge({ kind: 'unpredicted', stepIndex: index, seq: ev.seq, event: ev.id, explanation: `${ev.id} happened, but the self-model does not predict it here: no transition of ${by} emitted it since it was last matched.` }));
      } else {
        pending = pending.filter((x) => x !== p);
        source = { ...p.source };
        const off = ev.untimed ? null : timeOff(p, ev.seq);
        if (off) {
          const at = (/** @type {number} */ t) => (t === Infinity ? 'unbounded' : String(t * scale));
          const window = p.earliest === p.latest ? `at ${at(p.earliest)}` : `between ${at(p.earliest)} and ${at(p.latest)}`;
          const tol = timing?.tolerance ? ` (tolerance ${timing.tolerance})` : '';
          here.push(diverge({ kind: 'time', direction: off, expected: { earliest: p.earliest * scale, latest: p.latest * scale }, recorded: ev.seq, stepIndex: index, seq: ev.seq, event: ev.id, behavior: p.source.behavior, transition: p.source.transition, explanation: `${ev.id} was recorded at ${ev.seq}, ${off}: transition ${p.source.transition} predicted it ${window}${tol}.` }));
        }
        const skip = correlationOf(ev.id);
        for (const [k, want] of Object.entries(p.payload)) {
          if (skip.includes(k) || p.literals.includes(k) || !scalar(want)) continue;
          if (!(k in payload)) {
            here.push(diverge({ kind: 'payload', stepIndex: index, seq: ev.seq, event: ev.id, field: k, behavior: p.source.behavior, transition: p.source.transition, explanation: `${ev.id} has no field ${k}, but transition ${p.source.transition} predicted ${k} = ${JSON.stringify(want)}.` }));
            continue;
          }
          if (!scalar(payload[k]) || want === payload[k]) continue;
          const bind = p.bindings[k];
          const key = bind ? `${bind[0]}\u0000${bind[1]}` : null;
          if (key && uncalibrated.has(key)) {
            uncalibrated.delete(key);
            machines[bind[0]].vars[bind[1]] = copy(payload[k]);
            calibrated.push({ behavior: bind[0], variable: bind[1], value: copy(payload[k]) });
            continue;
          }
          here.push(diverge({ kind: 'payload', stepIndex: index, seq: ev.seq, event: ev.id, field: k, behavior: p.source.behavior, transition: p.source.transition, explanation: `${ev.id}.${k} is ${JSON.stringify(payload[k])}, but transition ${p.source.transition} predicted ${JSON.stringify(want)}.` }));
        }
      }
    }

    // Phase 1: choice, reading the configuration from before the step.
    const before = machines;
    /** @type {{b: InputBehavior, t: any}[]} */
    const winners = [];
    /** @type {any[]} */
    const ignored = [];
    try {
      for (const b of behaviors) {
        const m = before[b.id];
        /** @type {string[]} */
        const considered = [];
        /** @type {any} */
        let won = null;
        let guardFalse = false;
        for (const t of b.transitions) {
          if (t.from !== m.state || t.on !== ev.id || t.faultOnly) continue;
          considered.push(t.id);
          if (t.guard !== null) {
            const g = evaluate(t.guard, resolver(before, b.id, payload), typesOf(b));
            if (typeof g !== 'boolean') throw new Error(`Guard "${t.guard}" of transition "${t.id}" did not evaluate to a boolean.`);
            if (!g) { guardFalse = true; continue; }
          }
          won = t;
          break;
        }
        if (won) winners.push({ b, t: won });
        else ignored.push({ behavior: b.id, reason: guardFalse ? 'guard-false' : 'no-transition', considered });
      }

      // Phase 2: effects on the next configuration, behaviors in scenario order.
      const next = copy(before);
      const nextHolds = copy(holds);
      const total = (/** @type {string} */ r) => Object.values(nextHolds[r] ?? {}).reduce((a, n) => a + n, 0);
      const bump = (/** @type {string} */ r, /** @type {number} */ extra) => { maxHeld[r] = Math.max(maxHeld[r] ?? 0, total(r) + extra); };
      /** @type {any[]} */
      const fired = [];
      /** @type {Prediction[]} */
      const born = [];
      for (const { b, t } of winners) {
        const sets = [];
        const emitted = [];
        for (const fx of t.effects) {
          const val = (/** @type {any} */ v) => (typeof v === 'string' ? evaluate(v, resolver(next, b.id, payload), typesOf(b)) : copy(v));
          if (typeof fx.acquire === 'string' || typeof fx.use === 'string' || typeof fx.release === 'string') {
            const r = fx.acquire ?? fx.use ?? fx.release;
            const u = unitsOf(fx, r, val);
            nextHolds[r] ??= {};
            const mine = nextHolds[r][b.id] ?? 0;
            if (typeof fx.acquire === 'string') { nextHolds[r][b.id] = mine + u; bump(r, 0); }
            else if (typeof fx.use === 'string') bump(r, u);
            else {
              if (u > mine) throw new Error(`Transition "${t.id}" releases ${u} units of "${r}", but ${b.id} holds ${mine}.`);
              nextHolds[r][b.id] = mine - u;
            }
          } else if (typeof fx.set === 'string') {
            const beforeVal = next[b.id].vars[fx.set];
            const after = val(fx.to);
            next[b.id].vars[fx.set] = after;
            uncalibrated.delete(`${b.id}\u0000${fx.set}`);
            sets.push({ variable: fx.set, before: beforeVal, after: copy(after) });
          } else if (typeof fx.emit === 'string') {
            /** @type {Record<string, any>} */
            const out = {};
            /** @type {Record<string, string[]>} */
            const bindings = {};
            /** Fields the transition gives as a number literal: stand-ins for counts the model does not track. @type {string[]} */
            const literals = [];
            for (const [k, v] of Object.entries(fx.payload ?? {})) {
              if (typeof v === 'number') literals.push(k);
              out[k] = val(v);
              const ref = typeof v === 'string' ? varRef(v, b.id) : null;
              if (ref) bindings[k] = ref;
            }
            const computed = runtimeDelay(b.id, t.id, fx, (/** @type {string} */ e) => val(e));
            const [lo, hi] = computed ?? delayWindow(fx.after);
            const pr = { seq: predictionSeq++, time: time + (computed ? computed[0] : delayOf(fx.after)), earliest: time + lo, latest: time + hi, event: fx.emit, payload: out, source: { kind: /** @type {'transition'} */ ('transition'), transition: t.id, behavior: b.id }, stepIndex: index, bindings, literals };
            born.push(pr);
            emitted.push({ event: fx.emit, time: pr.time, seq: pr.seq, payload: copy(out) });
          }
        }
        next[b.id].state = t.to;
        fired.push({ behavior: b.id, transition: t.id, from: t.from, to: t.to, guard: t.guard, sets, emitted });
      }
      // Named timers: a timer set again replaces the one of that name its machine had pending, and a cancel drops
      // it, as in the engine and the generated machines; the engine input does not name timers, so they are read off
      // the transitions' declared effects.
      for (const { b, t } of winners) {
        const spec = specTransition(b.id, t.id);
        if (!spec) continue;
        const named = spec.effects.filter((/** @type {any} */ e) => e && typeof e.emit === 'string');
        const mine = born.filter((p) => p.source.transition === t.id && p.source.behavior === b.id);
        const stopped = new Set(spec.effects.filter((/** @type {any} */ e) => e && (typeof e.cancel === 'string' || (typeof e.timer === 'string' && typeof e.emit === 'string'))).map((/** @type {any} */ e) => e.cancel ?? e.timer));
        if (stopped.size) pending = pending.filter((p) => !(p.source.behavior === b.id && p.timer !== undefined && stopped.has(p.timer)));
        if (named.length === mine.length) mine.forEach((p, i) => { if (typeof named[i].timer === 'string') p.timer = named[i].timer; });
      }
      machines = next;
      holds = nextHolds;
      pending.push(...born);
      compareMeasures(index, ev, here);

      // An event some behavior consumes, recorded where no behavior accepts it, is refused by the model, whether a
      // behavior emitted it or it came from outside (WG-5685).
      if (!fired.length && consumers.has(ev.id)) {
        const states = [...consumers.get(ev.id)].map((bid) => `${bid} in ${machines[bid].state}`).join(', ');
        here.push(diverge({ kind: 'not-allowed', stepIndex: index, seq: ev.seq, event: ev.id, explanation: `${ev.id} happened, but the self-model does not allow it at this point: ${states} accepts it in no transition.` }));
      }
      for (const [bid, want] of Object.entries(ev.states ?? {})) {
        const got = machines[bid]?.state;
        if (got === want) continue;
        here.push(diverge({ kind: 'state', stepIndex: index, seq: ev.seq, event: ev.id, behavior: bid, explanation: got === undefined ? `The recording puts ${bid} in ${want} after ${ev.id}, but ${bid} is not a behavior of the replay.` : `After ${ev.id} the recording puts ${bid} in ${want}, but the model is in ${got}.` }));
      }
      expire(index);
      return record(index, ev, payload, source, fired, ignored, winners, here, calibrated);
    } catch (e) {
      here.push(diverge({ kind: 'error', stepIndex: index, seq: ev.seq, event: ev.id, explanation: `The self-model could not process ${ev.id}: ${/** @type {Error} */ (e).message}` }));
      expire(index);
      return record(index, ev, payload, source, [], [], [], here, calibrated);
    }
  }

  /** Predictions older than the bound are missing. @param {number} index */
  function expire(index) {
    const late = pending.filter((p) => index - p.stepIndex > bound);
    if (!late.length) return;
    pending = pending.filter((p) => index - p.stepIndex <= bound);
    for (const p of late) missing(p, index, `within ${bound} recorded events`);
  }

  /** @param {Prediction} p @param {number} index @param {string} when */
  function missing(p, index, when) {
    const d = diverge({ kind: 'missing', stepIndex: p.stepIndex, seq: p.time, event: p.event, behavior: p.source.behavior, transition: p.source.transition, explanation: `Transition ${p.source.transition} predicted ${p.event} at step #${p.stepIndex}, but it did not happen ${when}.` });
    const at = steps[p.stepIndex];
    if (at) at.divergences.push(d);
    void index;
  }

  /**
   * @param {number} index @param {RecordedEvent} ev @param {Record<string, any>} payload @param {any} source
   * @param {any[]} fired @param {any[]} ignored @param {any[]} winners @param {Divergence[]} here @param {any[]} calibrated
   */
  function record(index, ev, payload, source, fired, ignored, winners, here, calibrated) {
    /** @type {string[]} */
    const responsible = [];
    const add = (/** @type {string} */ id) => { if (id && !responsible.includes(id)) responsible.push(id); };
    if (eventIds.has(ev.id)) add(ev.id);
    for (const f of fired) {
      add(f.transition); add(f.behavior);
      const b = behaviors.find((x) => x.id === f.behavior);
      if (b?.subject) add(b.subject);
    }
    void winners;
    const step = { index, time, kind: 'deliver', event: { id: ev.id, payload, seq: ev.seq, source }, fired, ignored, faults: [], responsible, config: configOf(), divergences: here, calibrated };
    steps.push(step);
    return step;
  }

  return {
    scenarioId,
    bound,
    initial,
    steps,
    divergences,
    measures,
    consume,
    /** The predictions still waiting for their event. */
    get pending() { return pending.map((p) => ({ event: p.event, payload: copy(p.payload), source: { ...p.source }, stepIndex: p.stepIndex })); },
    /** Close the stream: every outstanding prediction is missing. */
    finish() {
      if (finished) return;
      finished = true;
      const left = pending;
      pending = [];
      for (const p of left) missing(p, steps.length, 'before the recorded stream ended');
    },
    /** The replay as a trace (src/core/engine.js Trace shape); outcome running while the stream is open. */
    trace() {
      return { scenarioId, faults: [], initial, steps: steps.slice(), outcome: finished ? 'quiescent' : 'running', final: steps.length ? steps[steps.length - 1].config : initial };
    },
  };
}

/**
 * Replay a whole recorded stream. `closed` marks the stream as ended, so outstanding predictions are missing.
 * @param {Model} model @param {RecordedEvent[]} events
 * @param {{scenarioId?: string, bound?: number, closed?: boolean, timing?: Timing|null}} [opts]
 */
export function replayStream(model, events, opts = {}) {
  const r = createReplay(model, opts);
  for (const ev of events) r.consume(ev);
  if (opts.closed) r.finish();
  return { trace: r.trace(), divergences: r.divergences.slice(), pending: r.pending, measures: r.measures.slice() };
}

/**
 * The divergences of a replay as failed checks of the claim real-runs-replay-through-self-model (or one
 * passing check when there are none), in the shape checkTrace returns.
 * @param {Model} model @param {Divergence[]} divergences @param {number} stepCount
 */
export function replayChecks(model, divergences, stepCount) {
  const claimId = model.entities.get(REPLAY_CLAIM)?.kind === 'claim' ? REPLAY_CLAIM : 'replay';
  if (!divergences.length) {
    return [{ claimId, holds: true, automatic: true, check: 'replay', explanation: `${stepCount} recorded event${stepCount === 1 ? '' : 's'} replayed through the self-model without a divergence.` }];
  }
  return divergences.map((d) => ({ claimId, holds: false, automatic: true, check: 'replay', divergence: d.kind, stepIndex: d.stepIndex, explanation: `${d.kind}: ${d.explanation}` }));
}

/**
 * Replay a trace recorded outside Exegra (src/core/recorded-trace.js rows) through the behaviors of a scenario, or
 * of a list of behaviors: each row is delivered at its recorded time, and the stream is closed at the end unless
 * `open`. The first divergence is the one at the earliest recorded event (detection order on a tie); for a missing
 * output that is the event whose transition predicted it. Recorded times are checked against the model's delays
 * (`tolerance` recorded units either side, default 0; `timeScale` recorded units per model tick, default 1) unless
 * `untimed`, or some row carries no time of its own (`timing.checked` false, with the reason).
 * @param {Model} model @param {{scenario?: string, behaviors?: string[]}} target
 * @param {{index: number, time: number, event: string, payload: Record<string, any>, states?: Record<string, string>, untimed?: boolean, measures?: Record<string, number>}[]} rows
 * @param {{bound?: number, open?: boolean, tolerance?: number, timeScale?: number, untimed?: boolean}} [opts]
 */
export function replayRecordedTrace(model, target, rows, opts = {}) {
  let m = model;
  let scenarioId = target.scenario;
  if (!scenarioId) {
    scenarioId = 'replay:recorded';
    const entities = new Map(model.entities);
    entities.set(scenarioId, /** @type {any} */ ({ id: scenarioId, kind: 'scenario', owner: null, data: { name: scenarioId, behaviors: target.behaviors ?? [] } }));
    m = { ...model, entities };
  }
  const events = rows.map((r) => ({ seq: r.time, id: r.event, payload: r.payload, ...(r.states ? { states: r.states } : {}), ...(r.measures ? { measures: r.measures } : {}) }));
  const tolerance = opts.tolerance ?? 0;
  const scale = opts.timeScale ?? 1;
  const untimedRow = rows.find((r) => r.untimed);
  const reason = opts.untimed ? 'the replay was asked not to check time' : untimedRow ? `row ${untimedRow.index} carries no time of its own (time or t)` : null;
  const timing = reason ? null : { tolerance, scale };
  const out = replayStream(m, events, { scenarioId, bound: opts.bound, closed: !opts.open, timing });
  /** @type {Divergence|null} */
  let first = null;
  for (const d of out.divergences) if (!first || d.stepIndex < first.stepIndex) first = d;
  return { ...out, first, events: events.length, timing: timing ? { checked: true, tolerance, timeScale: scale } : { checked: false, reason } };
}

/**
 * Replay a recording of several runs (rows naming a `run`, as exegra measure writes them): each run is replayed on its
 * own from the initial configuration, in the order the runs first appear. The divergences and measure comparisons of
 * all runs are returned with the run they belong to; `first` is the first divergence of the first run that has one.
 * @param {Model} model @param {{scenario?: string, behaviors?: string[]}} target @param {import('./recorded-trace.js').TraceRow[]} rows
 * @param {{bound?: number, open?: boolean, tolerance?: number, timeScale?: number, untimed?: boolean}} [opts]
 */
export function replayRuns(model, target, rows, opts = {}) {
  const runs = splitRuns(rows).map(({ run, rows: rs }) => ({ run, ...replayRecordedTrace(model, target, rs, opts) }));
  const first = runs.find((r) => r.first);
  return {
    runs: runs.map((r) => ({ run: r.run, events: r.events, divergences: r.divergences.length, measures: r.measures.length })),
    divergences: runs.flatMap((r) => r.divergences.map((d) => ({ run: r.run, ...d }))),
    measures: runs.flatMap((r) => r.measures.map((m) => ({ run: r.run, ...m }))),
    first: first ? { run: first.run, ...first.first } : null,
    trace: runs.length === 1 ? runs[0].trace : null,
    timing: runs[0]?.timing ?? null,
    events: rows.length,
  };
}
