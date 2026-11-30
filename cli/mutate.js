// The mutants behind `exegra mutate`: generic breakages of a specification, each a list of operations for
// Project.apply, and a seeded sample of them. Pure functions of a model; cli/commands.js applies each mutant
// to the loaded project and records what refused it.

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {{operator: string, target: string, description: string, ops: any[]}} Mutant */

/** The operators, in report order, with what each breaks. */
export const MUTATION_OPERATORS = Object.freeze({
  'drop-guard': 'a transition loses its guard',
  'drop-ref': 'a reference is removed (a list loses the element, a single reference is unset)',
  'widen-auth': 'a contract loses a restriction of its auth (roles, requires, policies, tenantPolicies, stepUp) or its scheme becomes anonymous',
  'widen-exposure': 'a local or internal contract becomes public',
  'drop-error': 'a contract loses one declared error',
  'drop-precondition': 'a contract loses one precondition',
});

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

/**
 * Every mutant the operators give on a model, in declaration order.
 * @param {Model} model @returns {Mutant[]}
 */
export function mutationCandidates(model) {
  /** @type {Mutant[]} */
  const out = [];
  /** @param {string} operator @param {string} target @param {string} description @param {string} id @param {(string|number)[]} property @param {any} value */
  const set = (operator, target, description, id, property, value) => out.push({ operator, target, description, ops: [{ type: 'SetProperty', id, property, value }] });

  for (const t of model.byKind.transition ?? []) {
    if (t.data.guard !== undefined) set('drop-guard', t.id, `transition "${t.id}" loses its guard`, t.id, ['guard'], null);
  }
  for (const r of model.refs) {
    const e = model.entities.get(r.from);
    if (!e || r.path.length <= e.path.length) continue;
    const rel = r.path.slice(e.path.length);
    const last = rel[rel.length - 1];
    if (typeof last === 'number') {
      const list = at(e.data, rel.slice(0, -1));
      if (Array.isArray(list)) set('drop-ref', e.id, `"${e.id}" ${rel.slice(0, -1).join('.')} no longer names "${r.target}"`, e.id, rel.slice(0, -1), without(list, last));
    } else if (rel.length === 1 && rel[0] !== 'id') {
      set('drop-ref', e.id, `"${e.id}" ${rel.join('.')} no longer names "${r.target}"`, e.id, rel, null);
    }
  }
  for (const c of model.byKind.contract ?? []) {
    const d = c.data;
    if (isObj(d.auth)) {
      for (const k of AUTH_RESTRICTIONS) {
        if (d.auth[k] !== undefined) set('widen-auth', c.id, `contract "${c.id}" loses auth.${k}`, c.id, ['auth', k], null);
      }
      if (d.auth.scheme !== undefined && d.auth.scheme !== 'anonymous') set('widen-auth', c.id, `contract "${c.id}" becomes anonymous`, c.id, ['auth', 'scheme'], 'anonymous');
    }
    if (d.exposure === 'local' || d.exposure === 'internal') set('widen-exposure', c.id, `contract "${c.id}" becomes public`, c.id, ['exposure'], 'public');
    if (Array.isArray(d.errors)) d.errors.forEach((x, i) => set('drop-error', c.id, `contract "${c.id}" loses error "${isObj(x) ? x.name : i}"`, c.id, ['errors'], without(d.errors, i)));
    if (Array.isArray(d.preconditions)) d.preconditions.forEach((_, i) => set('drop-precondition', c.id, `contract "${c.id}" loses precondition ${i}`, c.id, ['preconditions'], without(d.preconditions, i)));
  }
  return out;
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
 * The mutation score: per operator the mutants and those refused, the codes that refused them, and the survivors.
 * @param {{mutant: Mutant, killedBy: string[]}[]} outcomes
 */
export function mutationReport(outcomes) {
  /** @type {Record<string, {mutants: number, killed: number}>} */
  const operators = {};
  /** @type {Record<string, number>} */
  const killedBy = {};
  const survivors = [];
  for (const { mutant, killedBy: codes } of outcomes) {
    const o = (operators[mutant.operator] ??= { mutants: 0, killed: 0 });
    o.mutants++;
    if (codes.length) {
      o.killed++;
      for (const c of new Set(codes)) killedBy[c] = (killedBy[c] ?? 0) + 1;
    } else {
      survivors.push({ operator: mutant.operator, target: mutant.target, description: mutant.description, ops: mutant.ops });
    }
  }
  const killed = outcomes.length - survivors.length;
  return { mutants: outcomes.length, killed, score: outcomes.length ? killed / outcomes.length : null, operators, killedBy, survivors };
}
