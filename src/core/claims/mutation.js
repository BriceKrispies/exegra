// The recorded model-mutation result (`exegra mutate --record`, specs/<project>/mutation/results.json) as a verdict
// input: per claim, how many valid model mutants on what it reads were evaluated, how many it killed, and whether
// the record is about the current model. Lean decides the label (Exegra.Verdict.mutationLabel); here the record is
// read and the result worded.

import { decideMutation } from '../verdict.js';

/** @typedef {import('./types.js').Ctx} Ctx */
/** @typedef {import('./types.js').Prepared} Prepared */
/** @typedef {import('./types.js').ClaimResult} ClaimResult */
/** @typedef {{mutants: number, killed: number, current: boolean}} MutationRecord */
/** @typedef {{record: MutationRecord, label: string, reason: string, recordedHash: string|null, survivors: string[]}|null} MutationVerdict */

/** @param {any} v */
const count = (v) => (Number.isInteger(v) && v >= 0 ? v : 0);

/**
 * A claim's entry in the recorded mutation result, or null when the record names it not.
 * @param {any} recorded @param {string} claimId @param {string} hash the current semantic hash
 */
export function mutationEntry(recorded, claimId, hash) {
  const m = recorded?.mutation;
  if (!m || typeof m !== 'object' || !m.perClaim || typeof m.perClaim !== 'object' || !Object.hasOwn(m.perClaim, claimId)) return null;
  const e = m.perClaim[claimId] ?? {};
  return {
    record: { mutants: count(e.mutants), killed: count(e.killed), current: m.semanticHash === hash },
    recordedHash: typeof m.semanticHash === 'string' ? m.semanticHash : null,
    survivors: Array.isArray(e.survivors) ? e.survivors.filter((/** @type {any} */ s) => typeof s === 'string') : [],
  };
}

/**
 * The mutation verdict of each prepared claim, decided in Lean from its shown label and its record.
 * @param {Ctx} ctx @param {Prepared[]} prepared @param {import('../verdict.js').Verdict[]} verdicts
 * @returns {MutationVerdict[]}
 */
export function mutationVerdicts(ctx, prepared, verdicts) {
  const entries = prepared.map((p) => mutationEntry(ctx.recorded, p.entity.id, ctx.hash));
  const idx = entries.flatMap((e, i) => (e ? [i] : []));
  if (!idx.length) return entries.map(() => null);
  const out = decideMutation(idx.map((i) => ({ label: verdicts[i].label, record: /** @type {any} */ (entries[i]).record })));
  /** @type {MutationVerdict[]} */
  const res = entries.map(() => null);
  idx.forEach((i, k) => { res[i] = { .../** @type {any} */ (entries[i]), label: out[k].label, reason: out[k].reason }; });
  return res;
}

/**
 * The result with its mutation verdict applied: the label Lean gave, the record, and the wording.
 * @param {ClaimResult} result @param {MutationVerdict} m @param {string} hash
 * @returns {ClaimResult}
 */
export function withMutation(result, m, hash) {
  if (!m) return result;
  const { mutants, killed } = m.record;
  result.mutation = { mutants, killed, reason: m.reason, ...(m.survivors.length ? { survivors: m.survivors } : {}) };
  /** @type {import('./types.js').ClaimDiagnostic[]} */
  const diagnostics = result.diagnostics ?? [];
  if (m.reason === 'stale') {
    diagnostics.push({ code: 'claim.stale-mutation', severity: 'info', entityId: result.claimId,
      message: `The recorded mutation result was made on another model (semantic hash ${m.recordedHash ?? 'unknown'}, now ${hash}); it is ignored until exegra mutate --record runs again.` });
  } else if (m.reason === 'all-survived') {
    result.status = /** @type {ClaimResult['status']} */ (m.label);
    const shown = m.survivors.slice(0, 5).map((s) => `"${s}"`).join(', ');
    result.explanation += ` Weak: all ${mutants} model ${mutants === 1 ? 'mutant' : 'mutants'} recorded on what it reads (exegra mutate, this model) survived it${shown ? ` (${shown}${m.survivors.length > 5 ? ', ...' : ''})` : ''}: no change of those behaviours turned it non-positive, so the check is not told apart from one that passes whatever they do.`;
    diagnostics.push({ code: 'claim.mutants-survived', severity: 'warning', entityId: result.claimId,
      message: `Every one of the ${mutants} recorded model ${mutants === 1 ? 'mutant' : 'mutants'} on this claim's footprint survived it.` });
  }
  if (diagnostics.length) result.diagnostics = diagnostics;
  return result;
}
