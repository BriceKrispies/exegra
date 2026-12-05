// A claim's result from its prepared facts and the Lean verdict: status, wording, involved entities, freshness
// diagnostics and footprint.

import { faultModelOf, faultModelScope, faultCoverage } from '../fault-model.js';
import { CLAIM_METHODS, methodEvaluation } from '../claim-methods.js';
import { claimSubjects } from '../query.js';
import { describe } from './describe.js';
import { unique, list } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('../types.js').Entity} Entity */
/** @typedef {import('./types.js').ClaimResult} ClaimResult */
/** @typedef {import('./types.js').ClaimDiagnostic} ClaimDiagnostic */
/** @typedef {import('./types.js').Ctx} Ctx */
/** @typedef {import('./types.js').Prepared} Prepared */

/** The claims whose `models` property names the requirement, in declaration order. @param {Model} model @param {string} requirementId */
export function modellingClaims(model, requirementId) {
  return (model.byKind.claim ?? []).filter((c) => (Array.isArray(c.data.models) ? c.data.models : [c.data.models]).includes(requirementId));
}

/**
 * Set `modelledBy` on the result of every requirement that some claim names in `models`: which model claims
 * restate it, and their statuses. It is information; it never changes the requirement's own status.
 * @param {Model} model @param {ClaimResult[]} results
 */
export function attachModelledBy(model, results) {
  const status = new Map(results.map((r) => [r.claimId, r.status]));
  for (const r of results) {
    if (model.entities.get(r.claimId)?.data.kind !== 'requirement') continue;
    const by = modellingClaims(model, r.claimId).filter((c) => status.has(c.id)).map((c) => ({ claimId: c.id, status: /** @type {string} */ (status.get(c.id)) }));
    if (by.length) r.modelledBy = by;
  }
}

/**
 * The result of a claim from its prepared facts and the Lean verdict: the status is the verdict's label; the rest
 * is wording.
 * @param {Ctx} ctx @param {Prepared} p @param {import('../verdict.js').Verdict} v
 * @returns {ClaimResult}
 */
export function present(ctx, p, v) {
  const { model, hash } = ctx;
  const claim = p.entity;
  const status = /** @type {ClaimResult['status']} */ (v.label);
  // The freshness Lean gave each fact, applied to the evidence items it came from.
  /** @type {Map<string, string[]>} */
  const freshBy = new Map();
  p.roles.forEach((role, i) => {
    const f = v.factFreshness[i];
    if (typeof f !== 'string') return;
    const key = `${role.role}\0${role.id}`;
    freshBy.set(key, [...(freshBy.get(key) ?? []), f]);
  });
  const worst = (/** @type {string} */ role, /** @type {string} */ id) => {
    const fs = freshBy.get(`${role}\0${id}`) ?? [];
    return fs.includes('stale') ? 'stale' : fs.includes('unverifiable') ? 'unverifiable' : fs.length ? 'fresh' : null;
  };
  for (const e of p.evidence) {
    if (e.derived || e.kind !== 'test' || !e.supports || e.recorded === 'none') continue;
    const f = worst('evidence', e.id);
    if (f === 'stale') {
      e.stale = true;
      if (e.recorded === 'pass') e.recorded = 'none';
    } else if (f === 'fresh' || f === 'unverifiable') e.freshness = f;
  }
  const refusedAssumptions = unique(p.assumptionFacts.filter((a) => a.outcome === 'fail').map((a) => a.assumption));

  const text = describe(ctx, p, v);
  /** @type {ClaimResult} */
  const result = {
    claimId: claim.id,
    kind: claim.data.kind,
    method: p.method,
    status,
    evaluator: text.evaluator,
    semanticHash: hash,
    scope: text.scope,
    explanation: text.explanation,
    assumptions: Array.isArray(claim.data.assumptions) ? [...claim.data.assumptions] : [],
    involved: [],
    evidence: p.evidence.map(({ raw, stamp, ...item }) => { void raw; void stamp; return item; }),
    verdict: { strength: v.strength, subject: v.subject, openAssumptions: v.openAssumptions, freshness: v.freshness, established: v.established },
  };
  // What the relationships the check read rest on: declared by authors, extracted from the code, or observed in a run.
  if (p.r?.basis) {
    result.basis = p.r.basis;
    if (p.r.basis.basis !== 'declared-only' && p.r.basis.basis !== 'none') result.scope = `${result.scope} ${p.r.basis.text}`.trim();
  }
  if (refusedAssumptions.length && v.strength === 'undecided') {
    const why = p.assumptionFacts.filter((a) => a.outcome === 'fail' && a.detail).map((a) => a.detail);
    result.explanation += ` However, ${refusedAssumptions.length === 1 ? 'the assumption' : 'the assumptions'} ${list(refusedAssumptions.map((a) => `"${a}"`))} ${refusedAssumptions.length === 1 ? 'is' : 'are'} recorded as refuted${why.length ? ` (${why.join('; ')})` : ''}, so the claim is undecided: it may still hold, but what it rests on does not.`;
  }
  const fm = faultModelOf(model, claim);
  if (fm) {
    result.scope = `${faultModelScope(model, fm)} ${result.scope}`.trim();
    if (methodEvaluation(p.method)?.family === 'trace') result.explanation = `${result.explanation} ${faultCoverage(model, fm, p.ev)}`.trim();
  }
  if (text.counterexample) result.counterexample = text.counterexample;
  if (p.r?.negatives) result.negatives = p.r.negatives;
  if (p.r?.qualifiers) result.qualifiers = p.r.qualifiers;
  if (p.r?.stage) result.stage = p.r.stage;
  if (p.r?.notModelled) result.notModelled = p.r.notModelled;
  if (p.r?.dataCases) result.dataCases = p.r.dataCases;
  if (p.r?.fidelity) result.fidelity = p.r.fidelity;
  const subjects = claimSubjects(model, claim, CLAIM_METHODS[claim.data.evaluate?.method]?.params);
  result.involved = unique([...subjects, ...(p.r?.selected ?? []), ...(result.counterexample?.entities ?? []), ...(result.counterexample?.path ?? [])]);

  // Freshness and its diagnostics, for a status that rests on recorded facts.
  /** @type {ClaimDiagnostic[]} */
  const diagnostics = [];
  const staleEvidence = result.evidence.filter((e) => e.stale);
  if (staleEvidence.length) {
    diagnostics.push({ code: 'claim.stale-evidence', severity: 'warning', entityId: claim.id,
      message: `The recorded result of ${staleEvidence.map((e) => `"${e.id}"`).join(', ')} was recorded on another tree than the current one; it is stale until exegra verify runs again.` });
  }
  if (p.theorem && worst('theorem', claim.id) === 'stale') {
    diagnostics.push({ code: 'claim.stale-theorem', severity: 'warning', entityId: claim.id, message: text.staleTheorem ?? 'The recorded Lean check is stale.' });
  }
  if (worst('external', claim.id) === 'stale' && !staleEvidence.length) {
    diagnostics.push({ code: 'claim.stale-evidence', severity: 'warning', entityId: claim.id, message: 'The outcome an external tool recorded for this claim was recorded on another tree than the current one.' });
  }
  for (const x of v.refused) {
    const role = p.roles[x.index];
    diagnostics.push({ code: 'claim.fact-refused', severity: 'warning', entityId: claim.id, message: `A fact${role ? ` from ${role.role} "${role.id}"` : ''} does not meet the fact schema and was refused: ${x.error}.` });
  }
  const recordedRoles = new Set(['evidence', 'external', 'theorem', 'assumption']);
  const usedRecorded = p.roles.some((role, i) => recordedRoles.has(role.role) && (p.family === 'evidence' || role.role !== 'evidence' || p.facts[i].outcome === 'fail'));
  if (usedRecorded) {
    result.freshness = v.freshness;
    if (v.freshness === 'unverifiable') {
      diagnostics.push({ code: 'claim.freshness-unverifiable', severity: 'info', entityId: claim.id,
        message: 'No stamp of the current files is available here, so whether the recorded facts this status rests on describe them cannot be checked.' });
      result.explanation += ' Freshness unverifiable: no stamp of the current files is available here, so the results recorded for files that may since have changed establish nothing here.';
    }
  }
  if (p.r?.level) result.level = p.r.level;
  if (p.r?.diagnostics?.length) diagnostics.push(...p.r.diagnostics.map((/** @type {any} */ d) => ({ ...d, entityId: claim.id })));
  result.footprint = footprintOf(claim, p.method, p.ev, p.r ?? {});
  if (diagnostics.length) result.diagnostics = diagnostics;
  return result;
}

/**
 * The footprint of a claim result (src/core/footprints.js): what it read. A graph method reads the claim, the
 * components its selectors picked, every relationship that passes its kind filter (only those between its source
 * and target components for a direct no-relationship check), every port (ports resolve endpoints) and, stated at a
 * cut, the abstraction structure of that cut. The other model-decided methods read the claim, the selected
 * components and every entity of the kinds they inspect; results resting on runs or recorded facts read everything.
 * @param {Entity} claim @param {string|null} method @param {any} ev @param {any} r
 * @returns {import('../footprints.js').Footprint}
 */
function footprintOf(claim, method, ev, r) {
  const entities = unique([claim.id, ...(r.selected ?? []), ...(typeof ev?.cut === 'string' ? [ev.cut] : [])]);
  const fp = methodEvaluation(method)?.footprint;
  if (fp === 'graph') {
    const q = r.query ?? { kinds: null, classes: null, where: null, from: null, to: null };
    return { entities, entityKinds: ['port'], selection: true, relationships: q, structure: r.level ? { hierarchy: r.level.hierarchy, cut: r.level.cut } : null };
  }
  if (Array.isArray(fp)) return { entities, entityKinds: [...fp], selection: true };
  if (method === null) return { entities: [claim.id] };
  return { all: true };
}
