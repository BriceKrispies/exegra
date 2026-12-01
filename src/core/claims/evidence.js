// The evidence attached to a claim, with its recorded results.

import { observedProblems } from '../contract-trace.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').EvidenceItem} EvidenceItem */
/** @typedef {import('./types.js').Recorded} Recorded */

/**
 * The evidence entities of a claim with their recorded results, as recorded (freshness is decided in Lean and
 * applied by `present`). `raw` and `stamp` carry the record into the fact and are not part of the result.
 * @param {Model} model @param {string} claimId @param {Recorded|undefined} recorded
 * @returns {(EvidenceItem & {raw?: string, stamp?: string|null})[]}
 */
export function collectEvidence(model, claimId, recorded) {
  /** @type {(EvidenceItem & {raw?: string, stamp?: string|null, observed?: unknown})[]} */
  const out = [];
  for (const e of model.byKind.evidence ?? []) {
    if (e.data.claim !== claimId) continue;
    const rec = recorded?.results && Object.hasOwn(recorded.results, e.id) ? recorded.results[e.id] : undefined;
    const outcome = rec && (rec.outcome === 'pass' || rec.outcome === 'fail') ? rec.outcome : 'none';
    /** @type {EvidenceItem & {raw?: string, stamp?: string|null, observed?: unknown}} */
    const item = {
      id: e.id,
      kind: e.data.kind,
      ref: typeof e.data.ref === 'string' ? e.data.ref : '',
      supports: e.data.supports !== false,
      recorded: outcome,
      raw: rec?.outcome,
      stamp: rec?.stamp ?? null,
    };
    const detail = rec?.detail ?? (typeof e.data.observed === 'string' ? e.data.observed : undefined);
    if (detail !== undefined) item.detail = detail;
    if (rec && rec.observed !== undefined) item.observed = rec.observed;
    out.push(item);
  }
  for (const d of recorded?.derived ?? []) {
    if (d.claim !== claimId) continue;
    /** @type {EvidenceItem & {raw?: string}} */
    const item = { id: d.id, kind: 'test', ref: d.ref, supports: true, recorded: d.outcome, title: d.title, derived: true, revision: d.revision, raw: d.outcome };
    if (d.detail !== undefined) item.detail = d.detail;
    if (d.proofs !== undefined) item.proofs = d.proofs;
    out.push(item);
  }
  return out;
}

/**
 * Interface conformance against a contract: a passing test result that recorded the payloads it observed
 * (`observed`) fails when one does not fit the contract, nested named types checked closed; the detail names
 * the path of each misfit.
 * @param {Model} model @param {any} ev @param {any[]} evidence
 */
export function checkObserved(model, ev, evidence) {
  const contract = model.entities.get(ev.contract);
  if (!contract || contract.kind !== 'contract') return;
  for (const e of evidence) {
    if (e.observed === undefined || e.raw !== 'pass') continue;
    const problems = observedProblems(model, contract, e.observed, ev.role === 'request' ? 'request' : 'response');
    if (!problems.length) continue;
    e.raw = 'fail';
    e.recorded = 'fail';
    e.detail = `The observed ${ev.role === 'request' ? 'request' : 'reply'} does not fit contract "${contract.id}": ${problems.slice(0, 5).map((p) => p.message).join('; ')}${problems.length > 5 ? `; ${problems.length - 5} more` : ''}.`;
  }
}
