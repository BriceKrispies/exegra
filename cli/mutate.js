// The mutants behind `exegra mutate`: generic breakages of a specification, each a list of operations for
// Project.apply, and a seeded sample of them. Pure functions of a model; cli/change-commands.js applies each
// mutant to the loaded project and records what refused or killed it.

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/**
 * @typedef {{id: string, operator: string, target: string, description: string, ops: any[], behavior?: string}} Mutant
 *   id: stable within one model; behavior: the behaviour a behaviour mutant changes (target is its transition)
 */

/** The operators, in report order, with what each breaks. */
export const MUTATION_OPERATORS = Object.freeze({
  'drop-guard': 'a transition loses its guard',
  'negate-guard': 'a transition\'s guard is negated',
  'drop-transition': 'a transition never fires (its guard becomes false)',
  'drop-effect': 'a transition loses one assignment (a set effect)',
  'drop-emit': 'a transition loses one immediate emit',
  'drop-timer': 'a transition loses one timer or delayed emit (a timeout or retry)',
  'drop-cancel': 'a transition loses one timer cancel',
  'shift-delay': 'the delay of a timer or delayed emit is doubled or halved',
  'swap-emits': 'two consecutive emits or timers of a transition swap order',
  'drop-ref': 'a reference is removed (a list loses the element, a single reference is unset)',
  'widen-auth': 'a contract loses a restriction of its auth (roles, requires, policies, tenantPolicies, stepUp) or its scheme becomes anonymous',
  'widen-exposure': 'a local or internal contract becomes public',
  'drop-error': 'a contract loses one declared error',
  'drop-precondition': 'a contract loses one precondition',
});

/** The operators that change what a behaviour does; they never touch a faultOnly transition (a modelled defect). */
export const BEHAVIOUR_OPERATORS = new Set(['drop-guard', 'negate-guard', 'drop-transition', 'drop-effect', 'drop-emit', 'drop-timer', 'drop-cancel', 'shift-delay', 'swap-emits']);

const AUTH_RESTRICTIONS = ['roles', 'requires', 'policies', 'tenantPolicies', 'stepUp'];

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);

/** @param {any} root @param {(string|number)[]} path */
function at(root, path) {
  let v = root;
  for (const k of path) v = v == null ? undefined : v[k];
  return v;
}

/** @param {any[]} xs @param {number} i */
const without = (xs, i) => xs.filter((_, j) => j !== i);

/** Whether an effect queues an event: an emit or a timer. @param {any} e */
const queues = (e) => isObj(e) && (e.emit !== undefined || e.timer !== undefined);

/** The delay of an emit or timer when it is a plain amount (a number or "<decimal> <unit>"), else null. @param {any} e */
function plainDelay(e) {
  const a = e.after;
  if (typeof a === 'number' && Number.isFinite(a)) return { n: a, unit: null };
  if (typeof a === 'string') {
    const m = /^\s*(\d+(?:\.\d+)?)\s*([A-Za-z]+)\s*$/.exec(a);
    if (m) return { n: Number(m[1]), unit: m[2] };
  }
  return null;
}

/** @param {{n: number, unit: string|null}} d @param {number} n */
const withDelay = (d, n) => (d.unit === null ? n : `${n} ${d.unit}`);

/**
 * Every mutant the operators give on a model, in declaration order.
 * @param {Model} model @returns {Mutant[]}
 */
export function mutationCandidates(model) {
  /** @type {Mutant[]} */
  const out = [];
  /** @type {Set<string>} */
  const ids = new Set();
  /** @param {string} operator @param {string} target @param {string} description @param {any[]} ops @param {string} [suffix] @param {string|null} [behavior] */
  const add = (operator, target, description, ops, suffix = '', behavior = null) => {
    let id = `${operator}:${target}${suffix}`;
    for (let k = 2; ids.has(id); k++) id = `${operator}:${target}${suffix}~${k}`;
    ids.add(id);
    out.push({ id, operator, target, description, ops, ...(behavior ? { behavior } : {}) });
  };
  /** @param {string} id @param {(string|number)[]} property @param {any} value */
  const setOp = (id, property, value) => [{ type: 'SetProperty', id, property, value }];

  for (const t of model.byKind.transition ?? []) {
    if (t.data.faultOnly === true) continue;
    const b = t.owner ?? null;
    /** @param {string} op @param {string} text @param {(string|number)[]} prop @param {any} value @param {string} [suffix] */
    const tm = (op, text, prop, value, suffix) => add(op, t.id, `transition "${t.id}" ${text}`, setOp(t.id, prop, value), suffix, b);
    const g = t.data.guard;
    if (g !== undefined && g !== null) {
      tm('drop-guard', 'loses its guard', ['guard'], null);
      if (typeof g === 'string') tm('negate-guard', `has its guard negated to !(${g})`, ['guard'], `!(${g})`);
      else if (typeof g === 'boolean') tm('negate-guard', `has its guard negated to ${!g}`, ['guard'], !g);
    }
    if (g !== false && g !== 'false') tm('drop-transition', 'never fires (guard false)', ['guard'], 'false');
    const effects = Array.isArray(t.data.effects) ? t.data.effects : [];
    effects.forEach((e, i) => {
      if (!isObj(e)) return;
      const drop = without(effects, i);
      if (e.set !== undefined) tm('drop-effect', `loses effect ${i} (set ${e.set})`, ['effects'], drop, `#${i}`);
      if (e.cancel !== undefined) tm('drop-cancel', `loses effect ${i} (cancel ${e.cancel})`, ['effects'], drop, `#${i}`);
      if (!queues(e)) return;
      const d = plainDelay(e);
      const delayed = e.timer !== undefined || (d !== null && d.n > 0) || (e.after !== undefined && d === null);
      const what = e.timer !== undefined ? `timer ${e.timer}` : `emit ${e.emit}`;
      if (delayed) tm('drop-timer', `loses effect ${i} (${what}${e.after !== undefined ? ` after ${JSON.stringify(e.after)}` : ''})`, ['effects'], drop, `#${i}`);
      else tm('drop-emit', `loses effect ${i} (${what})`, ['effects'], drop, `#${i}`);
      if (d !== null && d.n > 0) {
        /** @param {number} n @param {string} suffix */
        const shift = (n, suffix) => {
          const next = effects.map((x, j) => (j === i ? { ...x, after: withDelay(d, n) } : x));
          tm('shift-delay', `has effect ${i} (${what}) delayed ${JSON.stringify(withDelay(d, n))} instead of ${JSON.stringify(e.after)}`, ['effects'], next, `#${i}${suffix}`);
        };
        shift(d.n * 2, '*2');
        const half = d.unit === null ? Math.floor(d.n / 2) : d.n / 2;
        if (half !== d.n) shift(half, '/2');
      }
      const j = effects.findIndex((x, k) => k > i && queues(x));
      if (j > i && JSON.stringify(effects[j]) !== JSON.stringify(e)) {
        const next = effects.map((x, k) => (k === i ? effects[j] : k === j ? e : x));
        tm('swap-emits', `swaps effects ${i} and ${j}`, ['effects'], next, `#${i}-${j}`);
      }
    });
  }
  for (const r of model.refs) {
    const e = model.entities.get(r.from);
    if (!e || r.path.length <= e.path.length) continue;
    const rel = r.path.slice(e.path.length);
    const last = rel[rel.length - 1];
    if (typeof last === 'number') {
      const list = at(e.data, rel.slice(0, -1));
      if (Array.isArray(list)) add('drop-ref', e.id, `"${e.id}" ${rel.slice(0, -1).join('.')} no longer names "${r.target}"`, setOp(e.id, rel.slice(0, -1), without(list, last)), `@${rel.join('.')}`);
    } else if (rel.length === 1 && rel[0] !== 'id') {
      add('drop-ref', e.id, `"${e.id}" ${rel.join('.')} no longer names "${r.target}"`, setOp(e.id, rel, null), `@${rel.join('.')}`);
    }
  }
  for (const c of model.byKind.contract ?? []) {
    const d = c.data;
    if (isObj(d.auth)) {
      for (const k of AUTH_RESTRICTIONS) {
        if (d.auth[k] !== undefined) add('widen-auth', c.id, `contract "${c.id}" loses auth.${k}`, setOp(c.id, ['auth', k], null), `@${k}`);
      }
      if (d.auth.scheme !== undefined && d.auth.scheme !== 'anonymous') add('widen-auth', c.id, `contract "${c.id}" becomes anonymous`, setOp(c.id, ['auth', 'scheme'], 'anonymous'), '@scheme');
    }
    if (d.exposure === 'local' || d.exposure === 'internal') add('widen-exposure', c.id, `contract "${c.id}" becomes public`, setOp(c.id, ['exposure'], 'public'));
    if (Array.isArray(d.errors)) d.errors.forEach((x, i) => add('drop-error', c.id, `contract "${c.id}" loses error "${isObj(x) ? x.name : i}"`, setOp(c.id, ['errors'], without(d.errors, i)), `#${i}`));
    if (Array.isArray(d.preconditions)) d.preconditions.forEach((_, i) => add('drop-precondition', c.id, `contract "${c.id}" loses precondition ${i}`, setOp(c.id, ['preconditions'], without(d.preconditions, i)), `#${i}`));
  }
  return out;
}

/** Every string inside a value. @param {any} v @param {string[]} out */
function strings(v, out = []) {
  if (typeof v === 'string') out.push(v);
  else if (Array.isArray(v)) for (const x of v) strings(x, out);
  else if (isObj(v)) for (const x of Object.values(v)) strings(x, out);
  return out;
}

/**
 * What `--scope` names: the behaviours whose transitions may be mutated and the entities the other operators may
 * target. A behaviour names itself; a transition itself; a scenario its behaviours; a claim the behaviours of the
 * scenarios its evaluate names (negatives included); a component the behaviours whose subject it is and itself;
 * any other entity itself. Throws on an unknown id.
 * @param {Model} model @param {string[]} ids
 * @returns {{behaviors: Set<string>, entities: Set<string>}}
 */
export function mutationScope(model, ids) {
  const behaviors = new Set();
  const entities = new Set();
  /** @param {any} sc */
  const ofScenario = (sc) => { for (const b of Array.isArray(sc?.data.behaviors) ? sc.data.behaviors : []) if (typeof b === 'string') behaviors.add(b); };
  for (const id of ids) {
    const e = model.entities.get(id);
    if (!e) throw new Error(`No entity has id "${id}".`);
    if (e.kind === 'behavior') behaviors.add(id);
    else if (e.kind === 'scenario') ofScenario(e);
    else if (e.kind === 'claim') {
      for (const s of strings(e.data.evaluate ?? null)) {
        const x = model.entities.get(s);
        if (x?.kind === 'scenario') ofScenario(x);
        else if (x?.kind === 'behavior') behaviors.add(x.id);
        else if (x?.kind === 'transition') entities.add(x.id);
      }
    } else if (e.kind === 'component') {
      entities.add(id);
      for (const b of model.byKind.behavior ?? []) if (b.data.subject === id) behaviors.add(b.id);
    } else entities.add(id);
  }
  return { behaviors, entities };
}

/** @param {Mutant} m @param {{behaviors: Set<string>, entities: Set<string>}} scope */
export function inScope(m, scope) {
  return (m.behavior !== undefined && scope.behaviors.has(m.behavior)) || scope.entities.has(m.target);
}

/** A seeded generator of numbers in [0, 1) (mulberry32). @param {number} seed */
function random(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * A sample of `count` mutants (all when count is 0): shuffled per operator by the seed, then taken in turn from
 * each operator so a small sample still covers every operator that has candidates.
 * @param {Mutant[]} candidates @param {number} seed @param {number} count @returns {Mutant[]}
 */
export function sampleMutants(candidates, seed, count) {
  const next = random(seed);
  /** @type {Mutant[][]} */
  const pools = Object.keys(MUTATION_OPERATORS).map((op) => {
    const pool = candidates.filter((m) => m.operator === op);
    for (let i = pool.length - 1; i > 0; i--) {
      const j = Math.floor(next() * (i + 1));
      [pool[i], pool[j]] = [pool[j], pool[i]];
    }
    return pool;
  });
  const limit = count > 0 ? Math.min(count, candidates.length) : candidates.length;
  /** @type {Mutant[]} */
  const out = [];
  for (let i = 0; out.length < limit; i++) {
    for (const pool of pools) if (i < pool.length && out.length < limit) out.push(pool[i]);
  }
  return out;
}

/**
 * @typedef {{mutant: Mutant, killedBy: string[], refusedBy?: string[], claims?: string[], kills?: {claim: string, status: string}[], blurred?: {claim: string, status: string}[]}} MutantOutcome
 *   killedBy: what killed it (validation codes, or claim.regressed); refusedBy: the validation codes that refused
 *   it; claims: the positive claims it was evaluated against; kills: those it turned violated, with the status;
 *   blurred: those it turned inconclusive (vacuous or undecided), which did not detect it
 */

/**
 * The mutation score: per operator the mutants, those killed, those refused by validation and those killed by a
 * claim, the codes that killed them, and the survivors.
 * @param {MutantOutcome[]} outcomes
 */
export function mutationReport(outcomes) {
  /** @type {Record<string, {mutants: number, killed: number, refused: number, killedByClaim: number}>} */
  const operators = {};
  /** @type {Record<string, number>} */
  const killedBy = {};
  const survivors = [];
  let refused = 0, killedByClaim = 0, unreached = 0;
  for (const { mutant, killedBy: codes, refusedBy, claims, kills } of outcomes) {
    const o = (operators[mutant.operator] ??= { mutants: 0, killed: 0, refused: 0, killedByClaim: 0 });
    o.mutants++;
    if (refusedBy?.length) { o.refused++; refused++; }
    if (kills?.length) { o.killedByClaim++; killedByClaim++; }
    if (claims && !refusedBy?.length && !claims.length) unreached++;
    if (codes.length) {
      o.killed++;
      for (const c of new Set(codes)) killedBy[c] = (killedBy[c] ?? 0) + 1;
    } else {
      survivors.push({ id: mutant.id, operator: mutant.operator, target: mutant.target, description: mutant.description, ops: mutant.ops, ...(claims ? { claims } : {}) });
    }
  }
  const killed = outcomes.length - survivors.length;
  return { mutants: outcomes.length, killed, refused, killedByClaim, unreached, score: outcomes.length ? killed / outcomes.length : null, operators, killedBy, survivors };
}

/**
 * Per claim: the valid mutants evaluated against it, those that killed it (with the status it fell to), those it
 * survived, and the mutants on its footprint that validation refused.
 * @param {MutantOutcome[]} outcomes
 * @returns {Record<string, {mutants: number, killed: number, refused: number, kills: Record<string, string>, survivors: string[]}>}
 */
export function perClaim(outcomes) {
  /** @type {Record<string, {mutants: number, killed: number, refused: number, kills: Record<string, string>, survivors: string[]}>} */
  const out = {};
  const entry = (/** @type {string} */ c) => (out[c] ??= { mutants: 0, killed: 0, refused: 0, kills: {}, survivors: [] });
  for (const o of outcomes) {
    if (o.refusedBy?.length) { for (const c of o.claims ?? []) entry(c).refused++; continue; }
    const kills = new Map((o.kills ?? []).map((k) => [k.claim, k.status]));
    for (const c of o.claims ?? []) {
      const e = entry(c);
      e.mutants++;
      const s = kills.get(c);
      if (s !== undefined) { e.killed++; e.kills[o.mutant.id] = s; } else e.survivors.push(o.mutant.id);
    }
  }
  return Object.fromEntries(Object.keys(out).sort().map((k) => [k, out[k]]));
}

/**
 * The recorded mutation result (specs/<project>/mutation/results.json) after a run: a record of the same
 * semantic hash is merged mutant by mutant (this run's outcome wins), one of another hash is replaced.
 * @param {any} prev @param {{semanticHash: string, operators: string[], scope: string[]|null, perClaim: ReturnType<typeof perClaim>}} run
 */
export function mergeRecord(prev, run) {
  const same = isObj(prev) && prev.semanticHash === run.semanticHash && isObj(prev.perClaim);
  /** @type {Record<string, any>} */
  const claims = {};
  const ids = new Set([...(same ? Object.keys(prev.perClaim) : []), ...Object.keys(run.perClaim)]);
  for (const id of [...ids].sort()) {
    const a = same ? prev.perClaim[id] : undefined;
    const b = run.perClaim[id];
    if (!b) { claims[id] = a; continue; }
    if (!isObj(a)) { claims[id] = { mutants: b.mutants, killed: b.killed, refused: b.refused, kills: b.kills, survivors: b.survivors }; continue; }
    /** @type {Record<string, string>} */
    const kills = { ...(isObj(a.kills) ? a.kills : {}) };
    const survivors = new Set(Array.isArray(a.survivors) ? a.survivors : []);
    for (const m of b.survivors) { survivors.add(m); delete kills[m]; }
    for (const [m, s] of Object.entries(b.kills)) { kills[m] = s; survivors.delete(m); }
    const killed = Object.keys(kills).length;
    claims[id] = { mutants: killed + survivors.size, killed, refused: Math.max(Number(a.refused) || 0, b.refused), kills, survivors: [...survivors].sort() };
  }
  const scope = !run.scope || (same && prev.scope === null) ? null : same && Array.isArray(prev.scope) ? [...new Set([...prev.scope, ...run.scope])].sort() : [...run.scope].sort();
  const operators = same && Array.isArray(prev.operators) ? [...new Set([...prev.operators, ...run.operators])].sort() : [...run.operators].sort();
  return { version: 1, semanticHash: run.semanticHash, operators, scope, perClaim: claims };
}
