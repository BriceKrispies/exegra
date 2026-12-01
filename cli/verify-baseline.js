// Regression gating of `exegra verify` (epistemics D8): the claim statuses the last passing run recorded, and what a
// later run regressed against them. Split from cli/admit.js, which re-exports it.

import { isRegression, statusOf } from '../src/core/verdict.js';

/** A status tuple in words. @param {any} v */
export const verdictText = (v) => (v ? `${v.strength}, ${v.subject}, ${v.freshness}${v.openAssumptions?.length ? `, open: ${v.openAssumptions.join(', ')}` : ''}` : 'no status');

/** @param {string} a @param {string} b */
export const byText = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

/**
 * A fingerprint of a counterexample: what it names (summary, entities, path, scenario, step and reason), so that
 * a change of any of them changes the fingerprint. Deterministic, entity order ignored, no dependency.
 * @param {any} cx
 * @returns {string|null}
 */
export function counterexampleFingerprint(cx) {
  if (!cx || typeof cx !== 'object') return null;
  const text = [
    String(cx.summary ?? ''),
    [...(Array.isArray(cx.entities) ? cx.entities : [])].map(String).sort(byText).join(','),
    (Array.isArray(cx.path) ? cx.path : []).map(String).join('>'),
    String(cx.scenario ?? ''),
    String(cx.stepIndex ?? ''),
    String(cx.reason ?? ''),
  ].join('\u0000');
  // Two FNV-1a passes with different offsets over the UTF-16 code units: a stable 64-bit hex text.
  let a = 0x811c9dc5;
  let b = 0x050c5d1f;
  for (let i = 0; i < text.length; i++) {
    const c = text.charCodeAt(i);
    a = Math.imul(a ^ c, 0x01000193) >>> 0;
    b = Math.imul(b ^ c, 0x01000193) >>> 0;
    b = (b ^ (b >>> 13)) >>> 0;
  }
  return a.toString(16).padStart(8, '0') + b.toString(16).padStart(8, '0');
}

/**
 * The baseline `exegra verify` records with a passing run: each claim's status word, the status tuple Lean decided
 * (Exegra.Verdict.Status) and, for a violated one, the fingerprint of its counterexample.
 * @param {{claimId: string, status: string, verdict?: import('../src/core/verdict.js').Status, counterexample?: any}[]} claimResults
 * @returns {Record<string, {status: string, verdict?: import('../src/core/verdict.js').Status, counterexample?: string}>}
 */
export function claimBaseline(claimResults) {
  /** @type {Record<string, {status: string, verdict?: import('../src/core/verdict.js').Status, counterexample?: string}>} */
  const out = {};
  for (const r of claimResults) {
    const fp = r.status === 'violated' ? counterexampleFingerprint(r.counterexample) : null;
    out[r.claimId] = { status: r.status, ...(r.verdict ? { verdict: statusOf(r.verdict) } : {}), ...(fp ? { counterexample: fp } : {}) };
  }
  return out;
}

/**
 * What a verify run regressed against the baseline of the last passing run. Whether a move is a regression is
 * decided in Lean (Exegra.Verdict.isRegression over the recorded status tuples).
 * - verify.claim-regressed: a claim whose status is not at least its baseline status in the status order; a fall to
 *   violated is not reported here when the claim is expected to be violated.
 * - verify.claim-removed: a claim of the baseline no longer exists.
 * - verify.counterexample-changed: an expected-violated claim that was violated is violated with another
 *   counterexample, so the violation is no longer the known one.
 * A claim named in `accept` is not reported. A baseline entry without a status tuple (recorded before verdicts were
 * decided in Lean) is not compared; the next passing run records the tuple.
 * @param {Record<string, {status: string, verdict?: any, counterexample?: string}>} baseline
 * @param {Record<string, {status: string, verdict?: any, counterexample?: string}>} current
 * @param {{expectViolated?: string[], accept?: string[]}} [options]
 * @returns {{code: string, id: string, before: string, after: string|null, message: string}[]}
 */
export function verifyRegressions(baseline, current, options = {}) {
  const expected = new Set(options.expectViolated ?? []);
  const accepted = new Set(options.accept ?? []);
  /** @type {{code: string, id: string, before: string, after: string|null, message: string}[]} */
  const out = [];
  /** @type {{id: string, b: any, a: any}[]} */
  const pending = [];
  for (const id of Object.keys(baseline).sort(byText)) {
    if (accepted.has(id)) continue;
    const b = baseline[id];
    if (!b || typeof b.status !== 'string') continue;
    const a = Object.hasOwn(current, id) ? current[id] : undefined;
    if (a && expected.has(id) && b.status === 'violated' && a.status === 'violated') {
      if (b.counterexample && a.counterexample && b.counterexample !== a.counterexample) {
        out.push({ code: 'verify.counterexample-changed', id, before: b.status, after: a.status, message: `Claim "${id}" is expected to be violated, but its counterexample changed (${b.counterexample} to ${a.counterexample}): the violation is no longer the known one.` });
      }
      continue;
    }
    if (a && a.status === 'violated' && expected.has(id)) continue;
    if (!b.verdict || (a && !a.verdict)) continue;
    pending.push({ id, b, a });
  }
  const regressions = isRegression(pending.map((x) => ({ old: x.b.verdict, new: x.a ? x.a.verdict : null })));
  pending.forEach((x, i) => {
    if (!regressions[i]) return;
    if (!x.a) out.push({ code: 'verify.claim-removed', id: x.id, before: x.b.status, after: null, message: `Claim "${x.id}" was ${x.b.status} and no longer exists.` });
    else out.push({ code: 'verify.claim-regressed', id: x.id, before: x.b.status, after: x.a.status, message: `Claim "${x.id}" moved from ${x.b.status} to ${x.a.status}${x.b.status === x.a.status ? ` (${verdictText(x.b.verdict)} to ${verdictText(x.a.verdict)})` : ''}.` });
  });
  const order = { 'verify.claim-removed': 0, 'verify.counterexample-changed': 1, 'verify.claim-regressed': 2 };
  return out.sort((x, y) => (order[/** @type {keyof typeof order} */ (x.code)] - order[/** @type {keyof typeof order} */ (y.code)]) || byText(x.id, y.id));
}
