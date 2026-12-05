// The wording of a claim result for the status Lean decided: evaluator, scope, explanation, counterexample.

import { leanStamp } from './lean-theorems.js';
import { LEAN } from './types.js';
import { list, capitalise } from './text.js';

/** @typedef {import('./types.js').Ctx} Ctx */
/** @typedef {import('./types.js').Prepared} Prepared */
/** @typedef {import('./types.js').EvidenceItem} EvidenceItem */
/** @typedef {import('./types.js').Counterexample} Counterexample */

/** @param {EvidenceItem[]} bad */
function describeContradictions(bad) {
  return bad.map((e) => (e.derived ? `evidence "${e.id}" (Concordance recorded: fail)` : e.recorded === 'fail' ? `evidence "${e.id}" (recorded result: fail)` : `evidence "${e.id}" (declared as contradicting)`)).join(' and ');
}

/**
 * The wording of a result: evaluator, scope, explanation and counterexample, for the status Lean decided.
 * @param {Ctx} ctx @param {Prepared} p @param {import('../verdict.js').Verdict} v
 * @returns {{evaluator: string, scope: string, explanation: string, counterexample?: Counterexample, staleTheorem?: string}}
 */
export function describe(ctx, p, v) {
  const label = v.label;
  const bad = p.evidence.filter((e) => !e.supports || e.recorded === 'fail');
  const contradicted = (/** @type {string} */ what) => ` However, ${describeContradictions(bad)} contradict${bad.length === 1 ? 's' : ''} ${what}, so the claim is reported as violated.`;
  const badCx = () => ({ summary: `Contradicting evidence: ${bad.map((e) => e.id).join(', ')}.`, entities: bad.map((e) => e.id) });
  const r = p.r;
  if (p.family === 'none') return { evaluator: r.evaluator, scope: r.scope, explanation: r.explanation };
  if (p.family === 'fidelity') {
    const out = { evaluator: r.evaluator, scope: r.scope, explanation: r.explanation, counterexample: r.counterexample };
    if (label === 'violated' && r.outcome !== 'fail' && bad.length) {
      out.explanation += contradicted('this result');
      out.counterexample = badCx();
    }
    return out;
  }
  if (p.family === 'model') {
    const out = { evaluator: r.evaluator, scope: r.scope, explanation: r.explanation, counterexample: r.counterexample };
    // The reason Lean gave a qualified trace check (EX-22) picks its wording.
    const idx = p.roles.findIndex((role) => role.role === 'check');
    const q = (v.qualified ?? []).find((x) => x.index === idx);
    const text = q && r.qualifierTexts?.[q.reason];
    if (text) {
      out.explanation = text.explanation;
      if (text.counterexample) out.counterexample = text.counterexample;
    }
    if (label === 'violated' && r.outcome !== 'fail' && bad.length) {
      out.explanation += contradicted('this result');
      out.counterexample = badCx();
    }
    return out;
  }
  if (p.family === 'metric') return describeMetric(p, v, bad, contradicted, badCx);
  if (p.family === 'lean') return describeLean(ctx, p, v, bad, contradicted, badCx);
  return describeEvidence(ctx, p, v, bad);
}

/**
 * @param {Prepared} p @param {import('../verdict.js').Verdict} v @param {EvidenceItem[]} bad
 * @param {(what: string) => string} contradicted @param {() => Counterexample} badCx
 */
function describeMetric(p, v, bad, contradicted, badCx) {
  const r = p.r;
  if (r.failed) return { evaluator: r.evaluator, scope: r.scope, explanation: r.explanation };
  const res = r.result;
  const claim = r.claim;
  const failing = res.scenarios.some((/** @type {any} */ s) => s.verdict === 'fails');
  const reason = res.scenarios.some((/** @type {any} */ s) => s.verdict !== 'holds' && s.verdict !== 'fails') ? 'a scenario is inconclusive'
    : r.weak.length ? 'a negative does not fail (vacuous)'
      : res.controlNegatives.some((/** @type {any} */ n) => n.verdict !== 'holds') ? 'a control negative does not hold (fails for another reason)'
        : (res.calibrations ?? []).some((/** @type {any} */ c) => c.outcome !== 'pass') ? 'a calibration against a measurement does not pass' : 'every part holds';
  const cals = res.calibrations ?? [];
  const head = v.label === 'model-holds'
    ? `Holds in the model at ${claim.confidence} confidence over ${claim.runs} runs per scenario; ${cals.length ? `calibrated against ${cals.map((/** @type {any} */ c) => `"${c.id}"`).join(', ')}` : 'parameters assumed, unvalidated'}.`
    : v.label === 'violated' && failing ? `Fails in the model at ${claim.confidence} confidence over ${claim.runs} runs.`
      : v.label === 'violated' ? `The statistical tests hold, but the claim is violated.` : `Inconclusive over ${claim.runs} runs: ${reason}.`;
  /** @type {{evaluator: string, scope: string, explanation: string, counterexample?: Counterexample}} */
  const out = { evaluator: r.evaluator, scope: r.scope, explanation: `${head} ${r.parts.join('; ')}.` };
  if (v.label === 'violated' && failing) {
    const s = res.scenarios.find((/** @type {any} */ x) => x.verdict === 'fails');
    const worst = s?.statistics?.find((/** @type {any} */ x) => x.value === 'inf') ?? s?.statistics?.[0];
    out.counterexample = { summary: `A failing scenario; replay seed ${worst?.seed ?? '?'} as a trace.`, entities: [...r.selected] };
  } else if (v.label === 'violated' && bad.length) {
    out.explanation += contradicted('it');
    out.counterexample = badCx();
  }
  return out;
}

/** The text of a refusal of a theorem check, from the reason Lean gave. @param {string} reason @param {string} detail */
function refusalText(reason, detail) {
  const [a, b] = detail.split(':');
  switch (reason) {
    case 'not-found': return 'no such constant exists in the Lean core.';
    case 'not-a-theorem': return `it is ${detail === 'axiom' ? 'an axiom' : `a ${detail}`}, not a theorem.`;
    case 'kernel': return `the kernel does not accept its proof (${detail}).`;
    case 'axioms': return `it depends on ${detail.split(',').map((x) => {
      const [name, why] = x.split(':');
      return why === 'sorry' ? `${name} (the proof uses sorry)` : why === 'native' ? `${name} (the proof uses native_decide, which trusts compiled code instead of the kernel)` : `${name} (an axiom beyond Lean's standard ones)`;
    }).join(', ')}.`;
    case 'no-about': return 'the claim names no implementation constant ("about"), so the theorem is not shown to be about any code.';
    case 'about-missing': return `the implementation constant "${a}" does not exist.`;
    case 'about-opaque': return `"${a}" is an opaque constant: a theorem about it says nothing about the body that runs (a partial def and an implemented_by opaque compile to one).`;
    case 'about-kind': return `"${a}" is a ${b}, not an implementation constant (a definition).`;
    case 'about-implemented-by': return `"${a}" is implemented_by ${b}: the code that runs is not the definition the theorem is about.`;
    case 'about-extern': return `"${a}" is extern: the code that runs is foreign code, not the definition the theorem is about.`;
    case 'about-partial': return `"${a}" is a partial definition: its compiled body is not the definition the theorem is about.`;
    case 'about-not-in-statement': return `its statement does not mention the implementation constant "${a}", so it is not a theorem about that code.`;
    default: return `${reason} ${detail}`.trim();
  }
}

/**
 * @param {Ctx} ctx @param {Prepared} p @param {import('../verdict.js').Verdict} v @param {EvidenceItem[]} bad
 * @param {(what: string) => string} contradicted @param {() => Counterexample} badCx
 */
function describeLean(ctx, p, v, bad, contradicted, badCx) {
  const thm = p.theorem ?? '';
  const rec = thm && ctx.recorded?.theorems && Object.hasOwn(ctx.recorded.theorems, thm) ? ctx.recorded.theorems[thm] : undefined;
  const lean = rec?.lean ? `Lean ${rec.lean}` : 'Lean';
  const evaluator = rec?.lean ? `${LEAN}/${rec.lean}` : LEAN;
  const scope = `Checked by ${lean}${rec?.checkedAt ? ` at ${rec.checkedAt}` : ''}, as recorded: the theorem's proof re-checked by the kernel and its axioms collected. It establishes the statement about the Lean definitions it names. That the code which runs is those definitions rests on the trusted base: the Lean compiler and runtime, the WebAssembly toolchain and the JS glue (the claim's assumptions).`;
  const notChecked = { evaluator, scope: 'Nothing was checked: there is no recorded Lean check for this claim.' };
  if (!thm) return { ...notChecked, explanation: 'The claim names no theorem.' };
  if (!rec) return { ...notChecked, explanation: `Lean has not checked "${thm}": run "exegra verify" (or "exegra claims" where Lean is installed) to record the check.` };
  const idx = p.roles.findIndex((role) => role.role === 'theorem');
  const t = v.theorems.find((x) => x.index === idx);
  if (!t) return { ...notChecked, explanation: `The recorded check of "${thm}" could not be read.` };
  if (t.outcome === 'fail') {
    const why = refusalText(t.reason, t.detail);
    return { evaluator, scope, explanation: `Lean refuses "${thm}" as a proof of this claim: ${why}`, counterexample: { summary: `Lean refuses ${thm}: ${why}`, entities: [] } };
  }
  if (t.outcome === 'not-run') {
    return { ...notChecked, explanation: `The recorded check of "${thm}" did not cover ${t.detail.split(',').map((a) => `"${a}"`).join(', ')}: run "exegra verify" again.` };
  }
  if (v.factFreshness[idx] === 'stale') {
    const pkg = typeof p.ev?.package === 'string' && p.ev.package ? p.ev.package : '';
    const sources = pkg ? `the sources of Lean package "${pkg}"` : 'formal/ sources';
    const formal = String(leanStamp(ctx.stamps, p.ev) ?? '');
    const why = `Stale: the recorded Lean check of "${thm}" ${rec.formalHash ? `ran on ${sources} with hash ${String(rec.formalHash).slice(0, 12)}` : `carries no hash of the ${sources} it ran on`}, not on the current ones (${formal ? formal.slice(0, 12) : 'not computable here'}); run "exegra verify" where Lean is installed to check it again.`;
    return { evaluator, scope: 'Nothing was checked against the current sources: the recorded Lean check is stale.', explanation: why, staleTheorem: why };
  }
  const axioms = Array.isArray(rec.axioms) ? rec.axioms : [];
  const out = {
    evaluator, scope,
    explanation: `"${thm}" is a theorem; the Lean kernel accepted its proof again; it depends only on ${axioms.length ? axioms.join(', ') : 'no axiom'}; its statement is about ${(p.about ?? []).join(', ')}${rec.statementHash ? ` (statement hash ${String(rec.statementHash).slice(0, 12)})` : ''}.`,
  };
  if (v.label === 'violated' && bad.length) return { ...out, explanation: out.explanation + contradicted('it'), counterexample: badCx() };
  return out;
}

/** @param {Ctx} ctx @param {Prepared} p @param {import('../verdict.js').Verdict} v @param {EvidenceItem[]} bad */
function describeEvidence(ctx, p, v, bad) {
  const r = p.r;
  const evidence = p.evidence;
  const label = v.label;
  const outside = p.outside && (p.outside.outcome === 'pass' || p.outside.outcome === 'fail') ? p.outside : null;
  const tool = typeof ctx.recorded?.tool === 'string' && ctx.recorded.tool ? ctx.recorded.tool : 'an external tool';
  const prefix = r.scope ? `${r.scope} ` : '';
  if (!evidence.length && !outside) {
    return { evaluator: r.evaluator, scope: `${prefix}Nothing was checked: the model cannot establish this claim and no evidence is attached to it.`.trim(),
      explanation: `Claim "${p.entity.id}" relies on external evidence, but no evidence entity refers to it. It is declared, not established.` };
  }
  const recordedCount = evidence.filter((e) => e.recorded !== 'none').length;
  const scope = outside
    ? `Exegra ran nothing. The status rests on the outcome ${tool} recorded for this claim${evidence.length ? ` and on ${evidence.length} evidence ${evidence.length === 1 ? 'entity' : 'entities'}` : ''}.`
    : `${prefix}No model evaluation was performed. This rests on ${evidence.length} evidence ${evidence.length === 1 ? 'entity' : 'entities'} (${evidence.map((e) => e.id).join(', ')}), of which ${recordedCount} ${recordedCount === 1 ? 'has' : 'have'} a recorded execution result; the rest is author-entered.`;
  const proofs = outside && Array.isArray(outside.proofs) && outside.proofs.length ? ` Proofs: ${outside.proofs.join(', ')}.` : '';
  const detail = outside && typeof outside.detail === 'string' && outside.detail ? ` ${outside.detail}` : '';
  if (label === 'violated') {
    if (outside?.outcome === 'fail') {
      return { evaluator: r.evaluator, scope, explanation: `Recorded by ${tool} as failing.${detail}${proofs}`, counterexample: { summary: `${tool} reports this requirement as not met.${detail}`, entities: [p.entity.id] } };
    }
    return { evaluator: r.evaluator, scope,
      explanation: `${outside ? `Recorded by ${tool} as passing, but evidence in this specification contradicts it. ` : ''}${capitalise(describeContradictions(bad))} contradict${bad.length === 1 ? 's' : ''} the claim.`,
      counterexample: { summary: `Contradicting evidence: ${bad.map((e) => e.id).join(', ')}.`, entities: bad.map((e) => e.id) } };
  }
  const stale = evidence.filter((e) => e.stale);
  const outsideStale = outside && p.roles.some((role, i) => role.role === 'external' && v.factFreshness[i] === 'stale');
  if (label === 'not-evaluated' && (stale.length || outsideStale)) {
    const parts = [];
    if (stale.length) parts.push(`the recorded result${stale.length === 1 ? '' : 's'} of ${list(stale.map((e) => `"${e.id}"`))} ${stale.length === 1 ? 'was' : 'were'} recorded on another tree than the current one (the stamp differs or is missing), so ${stale.length === 1 ? 'it establishes' : 'they establish'} nothing now`);
    if (outsideStale) parts.push(`${tool} recorded this claim as passing on ${outside.stamp ? `tree stamp ${String(outside.stamp).slice(0, 12)}` : 'a tree it did not stamp'}, not on the current tree (${String(ctx.stamps?.tree ?? '').slice(0, 12)}), so it establishes nothing now`);
    return { evaluator: r.evaluator, scope, explanation: `Stale: ${parts.join('; and ')}; run exegra verify to record ${stale.length + (outsideStale ? 1 : 0) === 1 ? 'it' : 'them'} again.` };
  }
  const passedTests = evidence.filter((e) => e.kind === 'test' && !e.derived && e.recorded === 'pass');
  const passedDerived = evidence.filter((e) => e.derived && e.recorded === 'pass');
  const nonTests = evidence.filter((e) => e.kind !== 'test');
  const pendingTests = evidence.filter((e) => e.kind === 'test' && !e.derived && e.recorded === 'none');
  const notRun = pendingTests.filter((e) => e.raw === 'not-run');
  const parts = [];
  if (outside?.outcome === 'pass') parts.push(`Recorded by ${tool} as established by "${r.label ?? 'external'}" verification.${detail}${proofs} Exegra did not check this itself; the result is as current as the recorded file.`);
  if (passedTests.length) parts.push(`Exegra holds a recorded result of executing ${list(passedTests.map((e) => e.id))}: pass.`);
  for (const e of passedDerived) parts.push(`Concordance recorded "${e.id}" as passing, a result Exegra did not execute.${e.revision === 'unknown' ? ' It was computed for an unknown revision of the specification (the results file names no specSha256), so it may describe an earlier text.' : ''}${e.detail ? ` ${e.detail}` : ''}${e.proofs?.length ? ` Proofs: ${e.proofs.join(', ')}.` : ''}`);
  if (nonTests.length) parts.push(`${capitalise(list(nonTests.map((e) => `${e.kind} "${e.id}"`)))} ${nonTests.length === 1 ? 'is' : 'are'} author-entered only; Exegra did not execute or check ${nonTests.length === 1 ? 'it' : 'them'}.`);
  if (notRun.length) parts.push(`Test evidence ${list(notRun.map((e) => `"${e.id}"`))} did not run (${notRun.map((e) => e.detail ?? 'skipped').join('; ')}).`);
  const unrecorded = pendingTests.filter((e) => e.raw !== 'not-run');
  if (unrecorded.length) parts.push(`Test evidence ${list(unrecorded.map((e) => `"${e.id}"`))} has no recorded result.`);
  if (!passedTests.length && !outside) parts.unshift('Exegra executed nothing for this claim.');
  if (label === 'asserted') parts.push('Asserted: what is written down is not established by anything Exegra checked.');
  if ((label === 'inconclusive' || label === 'not-evaluated') && (passedTests.length || passedDerived.length || nonTests.length || outside)) {
    parts.push('A claim is as strong as its weakest part, so it is not established.');
  }
  if (label === 'inconclusive' && !passedTests.length && !passedDerived.length && !nonTests.length && !outside && pendingTests.length) {
    return { evaluator: r.evaluator, scope, explanation: `Only test evidence (${list(pendingTests.map((e) => `"${e.id}"`))}) is attached and no result of running it ${notRun.length ? 'counts (it did not run)' : 'is recorded'}, so Exegra cannot tell whether the test passes.` };
  }
  return { evaluator: r.evaluator, scope, explanation: parts.join(' ') };
}

