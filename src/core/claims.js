// Claim evaluation. The one rule of this module: never confuse "declared" with
// "true". It runs the checks Exegra can run itself (structural, trace,
// refinement and metric checks over the model), reads the recorded results of
// evidence and Lean theorem checks, and turns each into a fact in the schema
// formal/Exegra/Verdict.lean defines. The status of every claim is decided in
// Lean from those facts (src/core/verdict.js); here it is only worded: every
// result says precisely what was and was not checked (`scope`).
//
// This file is the entry point; the evaluators live in src/core/claims/.
// Deterministic: no DOM, no clocks, no randomness.

import { semanticHash } from './hash.js';
import { decide } from './claims/prepare.js';
import { attachModelledBy, modellingClaims } from './claims/present.js';
import { withPassRuns } from './claims/run-cache.js';

export { checkTrace, verdictsOn } from './claims/check-trace.js';
export { theoremRequests } from './claims/lean-theorems.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./claims/types.js').ClaimResult} ClaimResult */
/** @typedef {import('./claims/types.js').Counterexample} Counterexample */
/** @typedef {import('./claims/types.js').EvidenceItem} EvidenceItem */
/** @typedef {import('./claims/types.js').ClaimDiagnostic} ClaimDiagnostic */
/** @typedef {import('./claims/types.js').NegativeRun} NegativeRun */
/** @typedef {import('./claims/types.js').Recorded} Recorded */
/** @typedef {import('./claims/types.js').TheoremCheck} TheoremCheck */
/** @typedef {import('./claims/types.js').Stamps} Stamps */
/** @typedef {import('./claims/types.js').EvalOptions} EvalOptions */
/** @typedef {import('./claims/types.js').AssumptionFact} AssumptionFact */

/**
 * Evaluate every claim in declaration order. `stamps` are the current stamps recorded facts are compared with
 * (tools/tree-stamp.js currentStamps): a fact recorded on other stamps is stale and never makes a claim positive.
 * Without stamps (absent, or null as in the browser bundle) the freshness of every recorded fact is unverifiable,
 * and an unverifiable fact establishes nothing (Exegra.Verdict.strength_le_kind counts fresh facts only).
 * `assumptionFacts` are facts about assumptions (an import scan, a test) beside those `recorded.assumptions` holds.
 * The statuses are decided in Lean (src/core/verdict.js); this module produces the facts and formats the result.
 * @param {Model} model @param {EvalOptions} [opts]
 * @returns {ClaimResult[]}
 */
export function evaluateClaims(model, opts = {}) {
  const hash = semanticHash(model);
  return withPassRuns(() => {
    const results = decide(model, model.byKind.claim ?? [], hash, opts, evaluateClaim);
    attachModelledBy(model, results);
    return results;
  });
}

/**
 * Evaluate the named claims only, in declaration order, as evaluateClaims would (requirements get no modelledBy
 * unless their modelling claims are named too). Unknown ids are skipped.
 * @param {Model} model @param {Iterable<string>} ids @param {EvalOptions} [opts]
 * @returns {ClaimResult[]}
 */
export function evaluateClaimsIn(model, ids, opts = {}) {
  const want = new Set(ids);
  const claims = (model.byKind.claim ?? []).filter((c) => want.has(c.id));
  if (!claims.length) return [];
  const hash = semanticHash(model);
  return withPassRuns(() => {
    const results = decide(model, claims, hash, opts, evaluateClaim);
    attachModelledBy(model, results);
    return results;
  });
}

/**
 * Evaluate one claim (and, for a requirement, the claims that model it, for `modelledBy`).
 * @param {Model} model @param {string} claimId @param {EvalOptions} [opts]
 * @returns {ClaimResult}
 */
export function evaluateClaim(model, claimId, opts = {}) {
  const claim = model.entities.get(claimId);
  if (!claim || claim.kind !== 'claim') throw new Error(`Unknown claim "${claimId}".`);
  const hash = semanticHash(model);
  return withPassRuns(() => {
    const claims = claim.data.kind === 'requirement' ? [claim, ...modellingClaims(model, claim.id).filter((c) => c.id !== claim.id)] : [claim];
    const results = decide(model, claims, hash, opts, evaluateClaim);
    if (claim.data.kind === 'requirement') attachModelledBy(model, results);
    return results[0];
  });
}
