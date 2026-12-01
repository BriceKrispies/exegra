// `exegra verify`: the verification pipeline and the readers of test runner output and recorded results it uses.

import fs from 'node:fs';
import path from 'node:path';
import { checkTraceability } from '../tools/traceability.js';
import { splitRootRef, collectExternalResults } from '../tools/realisation-roots.js';
import { evaluateClaims } from '../src/core/claims.js';
import { explorationsFor, EXPLORE_OPTIONS } from '../tools/claim-explorer.js';
import { treeStamp } from '../tools/tree-stamp.js';
import { scanImports, importScanRecord, IMPORT_ASSUMPTION } from '../tools/import-scan.js';
import { dependencyGraph, impactedClaims, fileNodes } from '../src/core/impact.js';
import { executeEvidence, pendingTestEvidence } from './evidence-run.js';
import { createOutcomeReuse } from './outcomes.js';
import { collectCargoResults, isCargoRef } from '../tools/cargo-outcomes.js';
import { evidenceRefDiagnostics } from '../tools/test-names.js';
import { countPassedBrowserTests, coveredFiles, createCoverHasher, expandCoverage, planReuse, runTestBatches, tapTests } from './test-batch.js';
import { claimBaseline, verifyRegressions } from './verify-baseline.js';
import { CliError, serializeDiagnostic, countSeverities, summarize, listValue, requireEntity, loadProject, loadRoots, loadCargo } from './context.js';
import { stampsFor, leanTheoremChecks, withMeasurements } from './recorded.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Diagnostic} Diagnostic */
/** @typedef {import('./context.js').CommandDef} CommandDef */

/**
 * Read the summary counts of a node:test run: "# tests N" / "# pass N" / "# fail N"
 * (tap reporter) or "ℹ tests N" (spec reporter). Null when no tests line is found.
 * @param {string} output
 * @returns {{tests: number, pass: number, fail: number}|null}
 */
export function parseTestCounts(output) {
  /** @type {Record<string, number>} */
  const found = {};
  for (const m of String(output).matchAll(/^[ \t]*(?:#|ℹ)[ \t]+(tests|pass|fail)[ \t]+(\d+)[ \t]*$/gm)) found[m[1]] = Number(m[2]);
  if (found.tests === undefined) return null;
  return { tests: found.tests, pass: found.pass ?? 0, fail: found.fail ?? 0 };
}

// The readers of test runner output live in cli/test-batch.js; these are re-exported for their callers.
export { countPassedBrowserTests, coveredFiles, tapTests };

/**
 * Number of executed, passing leaf tests in node's TAP output (tapTests): skipped tests, todo tests, suites and
 * the entry for the test file itself are not passes. A pattern that matches no test counts zero.
 * @param {string} output TAP text @param {string} file the test file that was run
 */
export function countPassingTests(output, file) {
  return tapTests(output, file).filter((t) => !t.suite && t.outcome === 'pass').length;
}

/**
 * The `results` object to record after a verify run. Outcomes that ran replace the earlier ones. A reference
 * that skipped (a test that skipped itself, a match part of which skipped, or browser evidence under
 * --skip-browser) did not execute in full, so it is recorded as not-run, which counts as no result, and never
 * keeps an older pass; the one exception is a browser test that was not started and whose earlier result was
 * recorded on the same tree stamp.
 * @param {Record<string, any>} prior the `results` object recorded before this run
 * @param {{id: string, outcome: 'pass'|'fail'|'skipped'|'not-run', detail?: string, ranAt: string, obtained?: 'run'|'reused'|'impact', attempted?: boolean, covers?: string[], coverage?: string, ref?: string}[]} runs
 *   this run, per evidence id (not-run: a realisation root's test that did not run; attempted false: a browser
 *   test verify did not start, under --skip-browser)
 * @param {string|null} [stamp] the stamp of the tree the run recorded (tools/tree-stamp.js, recordsStamp), written
 *   into every result so a later read can tell whether the result still describes the tree
 * @returns {Record<string, any>}
 */
export function mergeRecordedResults(prior, runs, stamp = null) {
  /** @type {Record<string, any>} */
  const results = {};
  for (const run of runs) {
    if (run.outcome === 'skipped') {
      // A test that skipped itself, or any of whose matched tests skipped, established nothing on this tree: an
      // older pass is not kept, the reference is recorded as not run. Only a browser test that verify did not
      // start (--skip-browser) keeps a result recorded on this very tree, which is still a fact about it.
      const kept = Object.hasOwn(prior, run.id) ? prior[run.id] : undefined;
      if (run.attempted === false && kept && stamp !== null && kept.stamp === stamp) { results[run.id] = kept; continue; }
      results[run.id] = {
        outcome: 'not-run',
        detail: run.detail ?? (run.attempted === false ? 'not started (--skip-browser)' : 'the matching test skipped itself'),
        ranAt: run.ranAt,
        ...(run.obtained ? { obtained: run.obtained } : {}),
        ...(run.ref !== undefined ? { ref: run.ref } : {}), ...(run.coverage ? { coverage: run.coverage } : {}),
        ...(stamp !== null ? { stamp } : {}),
      };
      continue;
    }
    results[run.id] = {
      outcome: run.outcome, ...(run.detail !== undefined ? { detail: run.detail } : {}), ranAt: run.ranAt,
      ...(run.obtained ? { obtained: run.obtained } : {}), ...(run.ref !== undefined ? { ref: run.ref } : {}), ...(run.covers ? { covers: run.covers } : {}), ...(run.coverage ? { coverage: run.coverage } : {}), ...(stamp !== null ? { stamp } : {}),
    };
  }
  return results;
}

/**
 * Read a change set: `{ops?: [operation], files?: [path], entities?: [id]}`. `ops` are transaction operations
 * applied to the specification (admit, impact); `files` are the repository files the change touches (Lean sources,
 * tests, measurements); `entities` are specification entities that changed since the last verification (verify).
 * @param {any} ctx @param {string} file
 * @returns {{ops: any[], files: string[], entities: string[]}}
 */
export function readChangeSet(ctx, file) {
  const abs = path.resolve(ctx.cwd ?? process.cwd(), file);
  let value;
  try {
    value = JSON.parse(fs.readFileSync(abs, 'utf8'));
  } catch (e) {
    throw new CliError('change.invalid', `Cannot read the change set ${file}: ${/** @type {Error} */ (e).message}`);
  }
  const strs = (/** @type {any} */ v, /** @type {string} */ what) => {
    if (v === undefined) return [];
    if (!Array.isArray(v) || !v.every((x) => typeof x === 'string')) throw new CliError('change.invalid', `The change set's "${what}" must be a list of strings.`);
    return v;
  };
  if (!value || typeof value !== 'object' || Array.isArray(value)) throw new CliError('change.invalid', 'A change set is an object {ops, files, entities}.');
  if (value.ops !== undefined && !Array.isArray(value.ops)) throw new CliError('change.invalid', 'The change set\'s "ops" must be a list of operations.');
  return { ops: value.ops ?? [], files: strs(value.files, 'files'), entities: strs(value.entities, 'entities') };
}

/** The nodes of named specification entities (unknown ids are specification entities that no longer exist). @param {Model} model @param {string[]} ids */
export function changedEntityNodes(model, ids) {
  return ids.map((id) => {
    const e = model.entities.get(id);
    const kind = e?.kind === 'claim' ? 'claim' : e?.kind === 'assumption' ? 'assumption' : e?.kind === 'evidence' ? 'evidence' : 'specEntity';
    return { kind: /** @type {import('../src/core/impact.js').NodeKind} */ (kind), id };
  });
}

/**
 * The verification pipeline. See docs/agent-interface.md.
 * @param {any} ctx
 */
export async function runVerify(ctx) {
  const { ws, data, project } = await loadProject(ctx);
  if (!project.model) {
    throw new CliError('verify.failed', 'The specification has syntax errors; verification did not run.', {
      diagnostics: project.diagnostics.map(serializeDiagnostic),
    });
  }
  const model = project.model;
  const expectViolated = listValue(ctx.values['expect-violated']);
  for (const id of expectViolated) requireEntity(model, id, 'claim');

  // (1) validation
  const diagnostics = [...project.diagnostics, ...evidenceRefDiagnostics(model, ctx.repoRoot)];
  const counts = countSeverities(diagnostics);
  const validationErrors = diagnostics.filter((d) => d.severity === 'error').map(serializeDiagnostic);

  // (2) traceability
  const roots = loadRoots(ws, ctx);
  const traceability = checkTraceability(model, ctx.repoRoot, roots);

  // (3) execute test evidence; evidence in a realisation root comes from its JUnit reports
  const skipBrowser = ctx.values['skip-browser'] === true;
  const testEvidence = (model.byKind.evidence ?? []).filter((ev) => ev.data.kind === 'test');
  const externalEvidence = roots.length
    ? testEvidence.filter((ev) => splitRootRef(String(ev.data.ref)) !== null).map((ev) => ({ id: ev.id, ref: String(ev.data.ref) }))
    : [];
  const external = collectExternalResults(externalEvidence, roots, { ingestOnly: ctx.values['ingest-only'] === true, log: ctx.log });
  // Rust tests (<file>.rs::<test>) are read from the recorded cargo run (tools/cargo-outcomes.js), never run here.
  const cargoEvidence = testEvidence.filter((ev) => !external.results.has(ev.id) && isCargoRef(String(ev.data.ref))).map((ev) => ({ id: ev.id, ref: String(ev.data.ref) }));
  const cargo = collectCargoResults(cargoEvidence, loadCargo(ws, ctx));
  if (cargo.note) ctx.log(`verify: cargo test evidence not run: ${cargo.note}`);
  for (const [id, r] of cargo.results) external.results.set(id, /** @type {any} */ (r));
  // The stamps every recorded result is written with, taken before anything runs (tools/tree-stamp.js).
  const stamps = stampsFor(ctx);
  // Outcomes recorded by earlier runs. A reference that skips now is recorded as not run, never as its older pass.
  // Outcomes that `npm test` and `npm run test:browser` recorded on this very tree are reused (cli/outcomes.js).
  const reuse = ctx.values.fresh === true ? null : createOutcomeReuse(ctx.repoRoot, treeStamp(ctx.repoRoot));
  if (reuse) for (const [kind, why] of Object.entries(reuse.notes)) ctx.log(`verify: not reusing ${kind} outcomes: ${why}`);
  // (2b) the import scan: a fact about the assumption that the extracted facts describe the tree (tools/import-scan.js)
  const importScan = scanImports(model, ctx.repoRoot);
  const assumptions = { [IMPORT_ASSUMPTION]: importScanRecord(importScan, stamps.tree) };
  const priorRecorded = (await ws.read(ctx.projectName)).recorded;
  const priorResults = priorRecorded && typeof priorRecorded === 'object' && priorRecorded.results && typeof priorRecorded.results === 'object'
    ? priorRecorded.results : {};
  // (3b) with a change set, only the evidence of the claims it re-marks runs (src/core/impact.js, decided in Lean);
  // the others keep the results the last verification recorded fresh
  const change = ctx.values.change !== undefined ? readChangeSet(ctx, String(ctx.values.change)) : null;
  if (change && change.ops.length) throw new CliError('verify.change-ops', 'A change set for verify names the entities and files that changed since the last verification ("entities", "files"); the specification on disk already holds the change, so it takes no operations.');
  const remark = change ? new Set(impactedClaims(dependencyGraph(model, { recorded: expandCoverage(priorRecorded) ?? undefined }), [...changedEntityNodes(model, change.entities), ...fileNodes(change.files)])) : null;
  const priorStamp = priorRecorded && typeof priorRecorded === 'object' && typeof priorRecorded.stamp === 'string' ? priorRecorded.stamp : null;
  // The test references that nothing else answers run in batches, once per test file and once for the browser
  // (cli/test-batch.js); a file whose recorded pass still stands, because nothing it covered changed, does not run.
  const hasher = createCoverHasher(ctx.repoRoot);
  const priorCoverage = priorRecorded && typeof priorRecorded === 'object' && priorRecorded.coverage && typeof priorRecorded.coverage === 'object' ? priorRecorded.coverage : {};
  const pending = pendingTestEvidence(model, { external: external.results, remark, priorResults, priorStamp });
  const plan = ctx.values.fresh === true ? { reused: new Map(), run: pending } : planReuse(pending, { priorResults, priorCoverage, hasher });
  if (plan.reused.size) ctx.log(`verify: ${plan.reused.size} of ${pending.length} test evidence entities keep their recorded pass: what they covered is unchanged`);
  const expectedMs = Object.fromEntries(Object.entries(priorCoverage).map(([f, c]) => [f, Number(/** @type {any} */ (c)?.ms) || 0]));
  const batch = await runTestBatches(plan.run, { repoRoot: ctx.repoRoot, skipBrowser, log: ctx.log, hasher, reuse, expectedMs });
  const executed = executeEvidence(model, {
    run: (ref, id) => {
      const kept = plan.reused.get(id);
      if (kept) return { outcome: kept.outcome, ...(kept.detail !== undefined ? { detail: kept.detail } : {}), obtained: 'reused', ranAt: kept.ranAt, coverage: kept.coverage };
      return batch.results.get(id) ?? { outcome: 'fail', detail: 'the reference was not run', obtained: 'run' };
    },
    external: external.results, remark, priorResults, priorStamp,
  });
  const runs = executed.runs;
  const evidence = executed.evidence;
  const results = mergeRecordedResults(priorResults, runs, stamps.tree);
  // A root's results also carry the root and its reports, which the merge would drop.
  for (const [id, ext] of external.results) results[id] = { ...ext, ...(stamps.tree !== null ? { stamp: stamps.tree } : {}) };

  // (4) record the results. Outcomes an external verification tool recorded per claim live in the same file;
  // this command owns `results`, `traceability`, `assumptions`, `theorems` and `claimBaseline` and keeps the rest.
  /** @type {Record<string, any>} */
  const kept = {};
  const prior = priorRecorded;
  if (prior && typeof prior === 'object') for (const k of ['tool', 'version', 'source', 'claims', 'lint']) if (Object.hasOwn(prior, k)) kept[k] = /** @type {any} */ (prior)[k];
  // (4b) the Lean checks of the lean-theorem claims; without Lean the recorded checks are kept, and claim
  // evaluation reads those checked on other formal/ sources as stale
  const { theorems } = leanTheoremChecks(model, prior, ctx);
  const baseline = prior && typeof prior === 'object' && prior.claimBaseline && typeof prior.claimBaseline === 'object' ? prior.claimBaseline : null;
  // What each test file's run covered, for the references that point at it (and only those).
  const coverage = Object.fromEntries([...new Set(Object.values(results).map((r) => r.coverage).filter((k) => typeof k === 'string'))].sort()
    .flatMap((k) => { const c = Object.hasOwn(batch.coverage, k) ? batch.coverage[k] : Object.hasOwn(priorCoverage, k) ? priorCoverage[k] : null; return c ? [[k, c]] : []; }));
  const recordedNow = { ...kept, ...(stamps.tree !== null ? { stamp: stamps.tree } : {}), results, ...(Object.keys(coverage).length ? { coverage } : {}), traceability, assumptions, ...(Object.keys(theorems).length ? { theorems } : {}), ...(baseline ? { claimBaseline: baseline } : {}) };
  await ws.writeRecorded(ctx.projectName, recordedNow);

  // (5) evaluate the claims with the new results, against the stamps they were recorded with
  const explorations = await explorationsFor(model, ctx);
  const claimResults = evaluateClaims(model, { recorded: withMeasurements(model, { results, theorems, assumptions, ...(data.recorded?.derived ? { derived: data.recorded.derived } : {}), ...(data.recorded?.mutation ? { mutation: data.recorded.mutation } : {}) }, ctx), stamps, explorations });
  const violated = claimResults.filter((r) => r.status === 'violated').map((r) => r.claimId);
  const unexpectedViolated = violated.filter((id) => !expectViolated.includes(id));
  const failedEvidence = evidence.filter((e) => e.outcome === 'fail');
  // Downgrades against the statuses the last passing verify recorded (claimBaseline): a positive claim that fell or
  // was removed, and a changed counterexample of an expected-violated claim, fail unless --accept-change names it.
  const acceptChange = listValue(ctx.values['accept-change']);
  const current = claimBaseline(claimResults);
  const regressions = baseline ? verifyRegressions(baseline, current, { expectViolated, accept: acceptChange }) : [];

  const result = {
    validation: { errors: counts.errors, warnings: counts.warnings, gaps: counts.gaps },
    traceability,
    importScan: { checked: importScan.checked, imports: importScan.imports, undeclared: importScan.undeclared },
    ...(remark ? { change: { remark: [...remark].sort(), reused: executed.reused } } : {}),
    evidence,
    ...(cargoEvidence.length ? { cargo: { evidence: cargoEvidence.length, ...(cargo.note ? { notRead: cargo.note } : {}) } } : {}),
    ...(roots.length ? { roots: external.reports, notRun: evidence.filter((e) => e.outcome === 'not-run').map((e) => e.id) } : {}),
    claims: {
      summary: summarize(claimResults),
      violated,
      expectedViolated: violated.filter((id) => expectViolated.includes(id)),
      unexpectedViolated,
      regressions,
      ...(acceptChange.length ? { acceptedChanges: acceptChange } : {}),
    },
  };

  const problems = [];
  if (counts.errors) problems.push(`${counts.errors} validation error(s)`);
  if (failedEvidence.length) problems.push(`${failedEvidence.length} evidence item(s) failed`);
  if (unexpectedViolated.length) problems.push(`${unexpectedViolated.length} claim(s) violated`);
  if (regressions.length) problems.push(`${regressions.length} claim(s) regressed (${regressions.map((r) => r.id).join(', ')})`);

  // (6) a passing run records its claim statuses as the new baseline, in the same file. The baseline moves only
  // with a passing run, so running verify again does not wave a regression through.
  if (!problems.length && JSON.stringify(current) !== JSON.stringify(baseline)) {
    await ws.writeRecorded(ctx.projectName, { ...recordedNow, claimBaseline: current });
  }

  if (problems.length) {
    throw new CliError('verify.failed', `Verification failed: ${problems.join(', ')}.`, { diagnostics: validationErrors, result });
  }
  return { result, semanticHash: project.semanticHash };
}

/** @type {Record<string, CommandDef>} */
export const VERIFY_COMMANDS = {
  verify: {
    usage: 'verify [--skip-browser] [--ingest-only] [--fresh] [--expect-violated a,b] [--accept-change a,b] [--change <change.json>]',
    summary: "Validate, check traceability, execute test evidence (reusing outcomes recorded on the same tree unless --fresh), record the results with the tree stamp and re-evaluate the claims. Fails on a claim that fell from a positive status or was removed since the last passing run, and on a changed counterexample of an expected-violated claim, unless --accept-change names it. Evidence in a realisation root is read from its JUnit reports; --ingest-only reads them without running the roots' test commands. With --change (a change set naming the entities and files changed since the last verification), only the evidence of the claims the change re-marks runs; the others keep the results the last verification recorded fresh.",
    options: { 'skip-browser': { type: 'boolean' }, 'ingest-only': { type: 'boolean' }, fresh: { type: 'boolean' }, 'expect-violated': { type: 'string' }, 'accept-change': { type: 'string' }, change: { type: 'string' }, ...EXPLORE_OPTIONS },
    run: async (ctx) => {
      const result = await runVerify(ctx);
      return result;
    },
  },
};
