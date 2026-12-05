// Facts and the Lean verdict: each claim is dispatched on its method's family (claim-methods.js), turned into the
// facts it rests on, and all statuses are decided in one Lean call.

import { conformanceStage, methodEvaluation } from '../claim-methods.js';
import { own } from '../own.js';
import { metricVerdictInput } from '../metric-claims.js';
import { decideStatuses } from '../verdict.js';
import { claimBasis } from '../extraction.js';
import { stampsOf, testFact, documentFact, theoremFact, checkFact, assumptionFact, theoremKey } from '../facts.js';
import { evaluateDataCases, DATA_CASES } from '../data-cases.js';
import { evaluateComposition } from './composition.js';
import { collectEvidence, checkObserved } from './evidence.js';
import { evaluateJourneyClaim } from './journey.js';
import { leanStamp } from './lean-theorems.js';
import { evaluateMetricBound } from './metric.js';
import { typed } from './outcome.js';
import { present } from './present.js';
import { mutationVerdicts, withMutation } from './mutation.js';
import { evaluateRefines } from './refines.js';
import { evaluateReplaysClaim } from './replays.js';
import { evaluateFidelity, FIDELITY } from './fidelity.js';
import { evaluateStructural } from './structural.js';
import { evaluateTraceClaim } from './trace.js';
import { STRUCTURAL, TRACE, EVIDENCE, METRIC, REFINEMENT, COMPOSITION, LEAN, JOURNEY, REPLAY } from './types.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('../types.js').Entity} Entity */
/** @typedef {import('./types.js').ClaimResult} ClaimResult */
/** @typedef {import('./types.js').EvalOptions} EvalOptions */
/** @typedef {import('./types.js').AssumptionFact} AssumptionFact */
/** @typedef {import('./types.js').FactRole} FactRole */
/** @typedef {import('./types.js').Prepared} Prepared */
/** @typedef {import('./types.js').Ctx} Ctx */

/**
 * The evaluator of each family of methods Exegra decides over the model.
 * @type {Record<string, (ctx: Ctx, claim: Entity, ev: any) => any>}
 */
const MODEL_EVALUATORS = {
  'data-cases': (ctx, claim, ev) => evaluateDataCases(ctx.model, ev),
  journey: (ctx, claim, ev) => evaluateJourneyClaim(ctx.model, claim, ev),
  replay: (ctx, claim, ev) => evaluateReplaysClaim(ctx.model, ev),
  refinement: (ctx, claim, ev) => evaluateRefines(ctx.model, ev),
  composition: (ctx, claim, ev) => ({ ...evaluateComposition(ctx.model, ev, ctx.evaluateClaim), evaluator: COMPOSITION }),
  trace: (ctx, claim, ev) => evaluateTraceClaim(ctx.model, ev, { claimId: claim.id, explorations: ctx.explorations ?? null }),
  structural: (ctx, claim, ev) => ({ ...evaluateStructural(ctx.model, ev), evaluator: STRUCTURAL }),
  'data-model': (ctx, claim, ev) => ({ ...evaluateStructural(ctx.model, ev), evaluator: STRUCTURAL }),
};

/** The evaluator id a family's result names when its evaluator fails. @type {Record<string, string>} */
const MODEL_EVALUATOR_IDS = {
  'data-cases': DATA_CASES, journey: JOURNEY, replay: REPLAY, refinement: REFINEMENT, composition: COMPOSITION,
  trace: TRACE, structural: STRUCTURAL, 'data-model': STRUCTURAL,
};

/**
 * Prepare every claim's facts, have Lean decide all statuses in one call, and format the results.
 * @param {(model: Model, claimId: string, opts?: EvalOptions) => ClaimResult} evaluateClaim
 * @param {Ctx['evaluateClaim']} evaluateClaim
 * @returns {ClaimResult[]}
 */
export function decide(model, claims, hash, opts, evaluateClaim) {
  /** @type {Ctx} */
  const ctx = { model, hash, recorded: opts.recorded ?? undefined, stamps: opts.stamps ?? null, assumptionFacts: opts.assumptionFacts ?? [], atCut: opts.atCut ?? null, explorations: opts.explorations ?? null,
    // A claim evaluated on behalf of another (a transfers claim reads its source's status) sees the same evidence:
    // recorded results, stamps and explorations. Without them its source would read inconclusive although it holds.
    evaluateClaim: (/** @type {Model} */ m, /** @type {string} */ id) => evaluateClaim(m, id, opts) };
  const prepared = claims.map((c) => prepare(ctx, c));
  const verdicts = decideStatuses(prepared.map((p) => ({ claim: p.claim, facts: p.facts })));
  const mutation = mutationVerdicts(ctx, prepared, verdicts);
  return prepared.map((p, i) => withMutation(present(ctx, p, verdicts[i]), mutation[i], hash));
}

/**
 * The subject a claim is about: the model for the checks Exegra runs over it; reality for a requirement realised
 * operationally (measured on a running deployment); the implementation otherwise, including a `measured` claim,
 * whose evidence (a load test, a benchmark) runs the implementation.
 * @param {Entity} claim @param {string} family @returns {import('../verdict.js').Subject}
 */
function subjectOf(claim, family) {
  if (family === 'model' || family === 'metric') return 'model';
  if (claim.data.kind === 'requirement' && claim.data.realisation === 'operational') return 'reality';
  return 'implementation';
}

/** The facts about the assumptions a claim declares: recorded (recorded.assumptions) and given. @param {Ctx} ctx @param {string[]} assumptions */
function assumptionFactsOf(ctx, assumptions) {
  /** @type {AssumptionFact[]} */
  const out = [];
  const rec = ctx.recorded?.assumptions ?? {};
  for (const a of assumptions) {
    const r = Object.hasOwn(rec, a) ? rec[a] : undefined;
    if (r && (r.outcome === 'pass' || r.outcome === 'fail' || r.outcome === 'not-run')) out.push({ assumption: a, outcome: r.outcome, kind: r.kind, stamp: r.stamp ?? null, ...(r.detail ? { detail: r.detail } : {}) });
    for (const f of ctx.assumptionFacts) if (f.assumption === a) out.push(f);
  }
  return out;
}

/**
 * The facts a claim rests on, and its structure for the verdict.
 * @param {Ctx} ctx @param {Entity} claim @returns {Prepared}
 */
export function prepare(ctx, claim) {
  const { model, hash, recorded, stamps } = ctx;
  const declaredEv = claim.data.evaluate && typeof claim.data.evaluate === 'object' ? claim.data.evaluate : null;
  // A claim stated at a cut is evaluated at the cut a caller asks for (EvalOptions.atCut), with everything else kept.
  const ev = declaredEv && declaredEv.cut !== undefined && ctx.atCut ? { ...declaredEv, cut: ctx.atCut } : declaredEv;
  const method = ev && typeof ev.method === 'string' ? ev.method : null;
  const desc = methodEvaluation(method);
  const evidence = collectEvidence(model, claim.id, recorded);
  const assumptions = Array.isArray(claim.data.assumptions) ? claim.data.assumptions.filter((/** @type {any} */ a) => typeof a === 'string') : [];
  const modelStamps = stampsOf(hash, hash);
  /** @type {import('../verdict.js').Fact[]} */
  const facts = [];
  /** @type {FactRole[]} */
  const roles = [];
  /** @param {import('../verdict.js').Fact} f @param {FactRole} role */
  const add = (f, role) => { facts.push(f); roles.push(role); };

  /** @type {'none'|'model'|'metric'|'evidence'|'lean'|'fidelity'} */
  let family = 'none';
  /** @type {any} */
  let r;
  if (!ev || !method) {
    r = { evaluator: 'none', scope: 'Nothing was checked: the claim declares no evaluation method.', explanation: 'The claim has no "evaluate.method", so Exegra has nothing to run and does not report a result.', selected: [] };
  } else if (own(model.meta.verificationMethods, method) || desc?.family === 'evidence') {
    family = 'evidence';
    const label = own(model.meta.verificationMethods, method)?.label;
    r = desc?.family === 'evidence'
      ? { evaluator: EVIDENCE, scope: '', explanation: '', selected: evidence.map((e) => e.id) }
      : { evaluator: `external:${method}`, scope: `Exegra ran nothing. "${label}" verification is carried out outside Exegra; only recorded evidence is reported.`, explanation: '', selected: evidence.map((e) => e.id), label };
  } else if (!desc) {
    r = { evaluator: 'none', scope: `Nothing was checked: this build of Exegra has no evaluator for method "${method}".`, explanation: `Method "${method}" is not supported, so the claim stays not evaluated. It is declared, not established.`, selected: [] };
  } else if (desc.family === 'metric') {
    family = 'metric';
    try {
      r = evaluateMetricBound(model, ev, recorded?.measurements, claim.id);
    } catch (e) {
      r = { evaluator: METRIC, scope: 'The metric claim could not be completed.', explanation: `The evaluator failed: ${/** @type {Error} */ (e).message}`, selected: [], failed: true };
    }
  } else if (desc.family === 'liveness') {
    r = { evaluator: 'none', scope: 'Nothing was checked here: a liveness claim is about infinite runs under fairness, which no finite trace decides.', explanation: 'Liveness claims are decided only by `exegra prove` (a ranking proof, a lasso counterexample, incomplete or not supported), so the claim stays not evaluated in the live view.', selected: [] };
  } else if (desc.family === 'conformance') {
    // A conformance stage (WG-5685): verified-refinement is a Lean theorem, the other stages rest on test evidence.
    const stage = conformanceStage(method);
    family = stage === 'verified-refinement' ? 'lean' : 'evidence';
    r = stage === 'verified-refinement'
      ? { evaluator: LEAN, scope: '', explanation: '', selected: [], stage }
      : { evaluator: `exegra.conformance/${stage}`, scope: `Conformance stage "${stage}": established only by the executed test evidence attached to the claim, at most on the instances it ran.`, explanation: '', selected: evidence.map((e) => e.id), stage };
    if (stage === 'interface' && typeof ev.contract === 'string') checkObserved(model, ev, evidence);
  } else if (desc.family === 'lean') {
    family = 'lean';
    r = { evaluator: LEAN, scope: '', explanation: '', selected: [] };
  } else if (desc.family === 'fidelity') {
    // The model against recorded runs of the real system (docs/fidelity.md): a fact about the implementation.
    family = 'fidelity';
    try {
      r = evaluateFidelity(model, ev);
    } catch (e) {
      r = { outcome: 'undecided', evaluator: FIDELITY, scope: 'The fidelity claim could not be completed.', explanation: `The evaluator failed: ${/** @type {Error} */ (e).message}`, selected: [] };
    }
  } else {
    family = 'model';
    try {
      r = MODEL_EVALUATORS[desc.family](ctx, claim, ev);
      if (desc.basis) { const basis = claimBasis(model, ev); if (basis) r.basis = basis; }
    } catch (e) {
      r = { outcome: 'undecided', evaluator: MODEL_EVALUATOR_IDS[desc.family], scope: `Method "${method}" could not be completed.`, explanation: `The evaluator failed: ${/** @type {Error} */ (e).message}`, selected: [] };
    }
    r = typed(r);
  }

  const subject = subjectOf(claim, family);
  /** @param {string} id */
  const atom = (id) => ({ part: id, subject, assumptions });
  /** @type {import('../verdict.js').VerdictClaim} */
  let vclaim = atom(claim.id);
  /** @type {Prepared['metricParts']} */
  let metricParts;
  /** @type {string[]} */
  let evidenceTargets = [claim.id];
  let outside;
  let theorem;
  /** @type {string[]|undefined} */
  let about;

  if (family === 'model') {
    if (r.outcome === 'pass' || r.outcome === 'fail' || r.outcome === 'undecided') {
      const fact = checkFact(claim.id, /** @type {'traceCheck'|'modelCheck'} */ (desc?.factKind), r.outcome, hash);
      // A trace check's qualifiers (EX-22): Lean decides its outcome from them.
      add(r.qualifiers && fact.kind === 'traceCheck' ? { ...fact, qualifiers: r.qualifiers } : fact, { role: 'check', id: claim.id });
    }
    // A state invariant may name the Lean theorem that proves it for the scenario's calculus system (a module
    // `exegra prove --module` writes): the recorded check of that theorem is a fact about the model.
    if (desc?.theorem && typeof ev.theorem === 'string' && ev.theorem) {
      theorem = theoremKey(ev);
      about = Array.isArray(ev.about) ? ev.about.filter((/** @type {any} */ a) => typeof a === 'string') : [];
      const rec = recorded?.theorems && Object.hasOwn(recorded.theorems, theorem) ? recorded.theorems[theorem] : undefined;
      if (rec) add({ ...theoremFact(claim.id, rec, about ?? [], stampsOf(rec.formalHash, leanStamp(stamps, ev))), subject: 'model' }, { role: 'theorem', id: claim.id });
    }
  } else if (family === 'fidelity') {
    // A measurement that could not decide (a changed recording, another build, too few hold-out runs) is a fact that
    // ran and could not decide: the claim reads inconclusive, never not-evaluated.
    if (r.outcome === 'pass' || r.outcome === 'fail' || r.outcome === 'undecided') add({ ...testFact(claim.id, 'pass', modelStamps), outcome: r.outcome }, { role: 'check', id: claim.id });
  } else if (family === 'metric') {
    if (r.failed) {
      add(checkFact(claim.id, 'statistical', 'undecided', hash), { role: 'metric', id: claim.id });
    } else {
      const input = metricVerdictInput(r.result, claim.id, assumptions, hash);
      vclaim = input.claim;
      metricParts = input.parts;
      input.facts.forEach((f, i) => add(f, { role: 'metric', id: input.parts[i].id }));
    }
  } else if (family === 'lean') {
    theorem = theoremKey(ev);
    about = Array.isArray(ev.about) ? ev.about.filter((/** @type {any} */ a) => typeof a === 'string') : [];
    const rec = theorem && recorded?.theorems && Object.hasOwn(recorded.theorems, theorem) ? recorded.theorems[theorem] : undefined;
    if (rec) {
      add(theoremFact(claim.id, rec, about ?? [], stampsOf(rec.formalHash, leanStamp(stamps, ev))), { role: 'theorem', id: claim.id });
    }
  } else if (family === 'evidence') {
    // The claim is the conjunction of what each piece of executable evidence shows; author-entered items back
    // every part (with no executable evidence they are the one part).
    const parts = evidence.filter((e) => e.kind === 'test').map((e) => e.id);
    outside = recorded?.claims && Object.hasOwn(recorded.claims, claim.id) ? recorded.claims[claim.id] : undefined;
    const withOutside = outside && (outside.outcome === 'pass' || outside.outcome === 'fail');
    const partIds = [...parts, ...(withOutside || !parts.length ? [claim.id] : [])];
    vclaim = partIds.length === 1 ? atom(partIds[0]) : { all: partIds.map(atom) };
    evidenceTargets = partIds;
    if (withOutside) {
      add({ kind: 'externalTool', subject: 'implementation', target: { part: claim.id }, stamps: stampsOf(outside.stamp, stamps?.tree), outcome: outside.outcome }, { role: 'external', id: claim.id });
    }
  }

  // Evidence. For the evidence-based methods each test item is its own part and every other item backs every part;
  // for the model methods and lean-theorem everything targets the claim (only a contradiction can bear on them:
  // Lean considers a fact about another subject only when it fails).
  if (family !== 'none') {
    for (const e of evidence) {
      const targets = family === 'evidence' && e.kind === 'test' ? [e.id] : evidenceTargets;
      for (const t of targets) {
        if (!e.supports) {
          add(e.kind === 'test' ? { ...testFact(t, 'fail', modelStamps), subject } : documentFact(t, subject, false, modelStamps), { role: e.derived ? 'derived' : 'evidence', id: e.id });
        } else if (e.derived) {
          // A Concordance result is applied only when its results file names this specification text or none
          // (src/core/concordance.js); it describes the model as applied.
          if (e.raw === 'pass' || e.raw === 'fail') add(testFact(t, e.raw, modelStamps), { role: 'derived', id: e.id });
        } else if (e.kind === 'test') {
          if (e.raw === 'pass' || e.raw === 'fail' || e.raw === 'not-run') add(testFact(t, e.raw, stampsOf(e.stamp, stamps?.tree)), { role: 'evidence', id: e.id });
          // Attached but with no recorded result: a fact of the current files that the test has not run.
          else add(testFact(t, 'not-run', stampsOf(stamps?.tree, stamps?.tree)), { role: 'pending', id: e.id });
        } else {
          add(documentFact(t, subject, true, modelStamps), { role: 'evidence', id: e.id });
        }
      }
    }
  }

  // Facts about the assumptions the claim rests on.
  const aFacts = assumptionFactsOf(ctx, assumptions);
  for (const a of aFacts) {
    add(assumptionFact(a.assumption, a.kind ?? 'importScan', a.outcome, stampsOf(a.stamp, stamps?.tree)), { role: 'assumption', id: a.assumption });
  }

  return { entity: claim, method, ev, family, r, evidence, claim: vclaim, facts, roles, outside, theorem, about, assumptionFacts: aFacts, metricParts };
}
