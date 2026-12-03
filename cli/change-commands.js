// Commands that judge a change to the specification without writing it unless asked: admit, mutate, impact,
// plan-delete, replay-edits and revise.

import fs from 'node:fs';
import { planDelete } from '../src/core/operations.js';
import { evaluateClaims, evaluateClaimsIn } from '../src/core/claims.js';
import { claimsToRecompute } from '../src/core/footprints.js';
import { checkEditHistory } from '../src/core/edit-history.js';
import { dependencyGraph, impactedClaims, fileNodes, changeImpact, changedNode } from '../src/core/impact.js';
import { expandCoverage } from './test-batch.js';
import { snapshot, compare, sideCounts, NON_ACKNOWLEDGEABLE, withClaimStrength, POSITIVE_STATUSES } from './admit.js';
import { mutationCandidates, sampleMutants, mutationReport, mutationScope, inScope, perClaim, mergeRecord, MUTATION_OPERATORS, BEHAVIOUR_OPERATORS } from './mutate.js';
import { CliError, usage, INLINE_OPTIONS, serializeDiagnostic, listValue, requireEntity, requireModel, positional, loadProject, readOperations, writeProjectFiles, applyOperationList } from './context.js';
import { Project } from '../src/core/project.js';
import { schemaOf, replay, diffSchemas, applyStep, dataEffect } from '../src/core/revisions.js';
import { stampsFor, withLean } from './recorded.js';
import { exploreClaims } from '../tools/claim-explorer.js';
import { readChangeSet, changedEntityNodes } from './verify.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Diagnostic} Diagnostic */
/** @typedef {import('./context.js').CommandDef} CommandDef */

/** @type {Record<string, CommandDef>} */
export const CHANGE_COMMANDS = {
  admit: {
    usage: "admit [--file <ops.json> | --ops '<json>' | --change <change.json>] [--label <text>] [--write] [--accept <code-or-claim[,...]>]...",
    summary: "Admit a change set only if everything the specification held still holds and the change's own claims hold: the before/after diff and a verdict with every reason. A change set (--change: {ops, files}) may also touch Lean sources, tests and measurement files; the claims it re-marks and the changes to guarantees are listed, and a weakened lean-theorem claim is refused (admit.theorem-weakened) unless --accept names the claim. Writes only with --write and only when admitted; fails with admit.rejected otherwise.",
    options: { file: { type: 'string' }, ops: { type: 'string' }, change: { type: 'string' }, label: { type: 'string' }, write: { type: 'boolean' }, accept: { type: 'string', multiple: true } },
    run: async (ctx) => {
      const accept = (/** @type {string[]} */ (ctx.values.accept ?? [])).flatMap(listValue);
      const fixed = accept.filter((c) => NON_ACKNOWLEDGEABLE.has(c));
      if (fixed.length) throw new CliError('admit.not-acknowledgeable', `Cannot accept ${fixed.join(', ')}: a reason without "acknowledgeable" is a failure to fix, not a decision to accept.`);
      if (ctx.values.change !== undefined && (ctx.values.file !== undefined || ctx.values.ops !== undefined)) throw usage('invalid-argument', 'Give --change or --file/--ops, not both.');
      const changeSet = ctx.values.change !== undefined ? readChangeSet(ctx, String(ctx.values.change)) : null;
      const list = changeSet ? changeSet.ops : await readOperations(ctx);
      const { ws, data, project } = await loadProject(ctx);
      const beforeModel = requireModel(project);
      const initialSpec = project.specText;
      const initialLayout = project.layoutText;
      const hashBefore = project.semanticHash;
      const { label } = ctx.values;
      const write = ctx.values.write === true;
      // Both sides read the recorded results against the same current stamps.
      const stamps = stampsFor(ctx);
      const before = snapshot(beforeModel, project.diagnostics, evaluateClaims(beforeModel, { recorded: withLean(beforeModel, data.recorded, ctx), stamps }));
      // The transaction runs on this in-memory project; nothing reaches disk unless the verdict allows it.
      const tx = project.apply(list, { label, origin: 'cli' });
      /** @type {any} */
      let report;
      if (!tx.ok) {
        const diagnostics = tx.diagnostics.map(serializeDiagnostic);
        report = {
          verdict: 'rejected',
          reasons: [{ code: 'admit.transaction-refused', transactionCode: tx.code, message: tx.message ?? 'The transaction was refused.', diagnostics }],
          transaction: { accepted: false, code: tx.code, message: tx.message, diagnostics },
          diff: null,
          counts: { before: sideCounts(before) },
        };
      } else {
        const afterModel = requireModel(project);
        const recordedAfter = withLean(afterModel, data.recorded, ctx);
        const after = snapshot(afterModel, project.diagnostics, evaluateClaims(afterModel, { recorded: recordedAfter, stamps }));
        const theorems = { old: data.recorded?.theorems ?? {}, new: recordedAfter?.theorems ?? {} };
        const impact = changeImpact(beforeModel, afterModel, { files: changeSet?.files ?? [], recorded: expandCoverage(data.recorded) ?? undefined });
        report = {
          ...withClaimStrength(compare(before, after, { accept, theorems }), beforeModel, afterModel, accept),
          impact: { remark: impact.remark, files: changeSet?.files ?? [] },
          transaction: { accepted: true, affected: [...tx.affected].sort(), semanticChanged: tx.semanticChanged },
        };
      }
      if (report.refusedAccept) {
        throw new CliError('admit.not-acknowledgeable', `Cannot accept ${report.refusedAccept.join(', ')}: the reason is not acknowledgeable.`, { result: report });
      }
      const admitted = report.verdict === 'admitted';
      /** @type {string[]} */
      let written = [];
      /** @type {string[]} */
      let journalWarnings = [];
      if (admitted && write) {
        ({ written, journalWarnings } = await writeProjectFiles(ctx, ws, data, project, initialSpec, initialLayout, { label: label ?? list.map((o) => o.type).join(', '), origin: 'cli' }));
      }
      const result = {
        ...report,
        semanticHashBefore: hashBefore,
        semanticHashAfter: admitted ? project.semanticHash : hashBefore,
        written,
        ...(journalWarnings.length ? { journalWarnings } : {}),
      };
      if (!admitted) {
        throw new CliError('admit.rejected', `Rejected: ${report.reasons.map((/** @type {any} */ r) => r.code + (r.id ? ` (${r.id})` : '')).join(', ')}. Nothing was written.`, { result });
      }
      return { result, semanticHash: write ? project.semanticHash : hashBefore };
    },
  },

  mutate: {
    usage: 'mutate [--seed <n>] [--count <n>] [--operator <name>[,...]] [--scope <id>[,...]] [--claims] [--record]',
    summary: "A mutation score for the checks and the claims: applies a seeded sample of generic breakages one at a time through the transaction pipeline. Behaviour operators change what a non-faultOnly transition does (drop-guard, negate-guard, drop-transition, drop-effect, drop-emit, drop-timer, drop-cancel, shift-delay, swap-emits); the others widen or drop a reference, a contract's auth or exposure, an error or a precondition. A mutant refused by validation or the integrity ratchet is reported as refused, apart from one a claim kills (a claim that was proved, verified, supported or model-holds becomes violated; one that only becomes inconclusive, for example vacuous, did not detect the mutant and is listed under blurred). With --claims, --scope or --record each committed mutant re-evaluates only the claims it can change: those the change-impact graph reaches from the mutated transition and its behaviour (a scenario depends on the behaviours it runs), and those whose footprint the edit touches; Lean theorem checks are read once, since a specification mutant changes no Lean source. --scope names the entities to mutate (a behaviour, transition, scenario, claim (the behaviours of its scenarios), component (the behaviours whose subject it is) or any other entity). Reports per operator the mutants, those refused and those killed by a claim, per claim the mutants on its footprint, those that killed it (with the status it fell to) and the survivors, and the wall time. --record merges the per-claim result into specs/<project>/mutation/results.json for the current semantic hash; a claim whose recorded mutants all survived then reads weak. --count 0 runs every candidate (default 40, seed 1). Changes nothing in the specification; always exits 0.",
    options: { seed: { type: 'string' }, count: { type: 'string' }, operator: { type: 'string', multiple: true }, scope: { type: 'string', multiple: true }, claims: { type: 'boolean' }, record: { type: 'boolean' } },
    run: async (ctx) => {
      const started = Date.now();
      const seed = ctx.values.seed === undefined ? 1 : Number(ctx.values.seed);
      const count = ctx.values.count === undefined ? 40 : Number(ctx.values.count);
      if (!Number.isInteger(seed) || seed < 0) throw usage('invalid-argument', '--seed is a non-negative integer.');
      if (!Number.isInteger(count) || count < 0) throw usage('invalid-argument', '--count is a non-negative integer (0 for every candidate).');
      const operators = (/** @type {string[]} */ (ctx.values.operator ?? [])).flatMap(listValue);
      const unknown = operators.filter((o) => !Object.hasOwn(MUTATION_OPERATORS, o));
      if (unknown.length) throw usage('invalid-argument', `Unknown operator ${unknown.join(', ')}; the operators are ${Object.keys(MUTATION_OPERATORS).join(', ')}.`);
      const scopeIds = (/** @type {string[]} */ (ctx.values.scope ?? [])).flatMap(listValue);
      const record = ctx.values.record === true;
      if (record && ctx.projectName === null) throw usage('invalid-argument', '--record needs a project (--project).');
      const { ws, data, project } = await loadProject(ctx);
      const model = requireModel(project);
      const hash = project.semanticHash;
      /** @type {ReturnType<typeof mutationScope>|null} */
      let scope = null;
      if (scopeIds.length) {
        try { scope = mutationScope(model, scopeIds); } catch (e) { throw new CliError('entity.unknown', /** @type {Error} */ (e).message); }
      }
      const withClaims = ctx.values.claims === true || scope !== null || record;
      const stamps = stampsFor(ctx);
      // The record being measured must not weaken the baseline it is measured against.
      const { mutation: _prior, ...plain } = data.recorded ?? {};
      void _prior;
      // Theorem checks are of Lean sources, which no specification mutant changes: read once.
      const recorded = withClaims ? withLean(model, data.recorded ? plain : null, ctx) : null;
      /** @param {Diagnostic} d */
      const errorKey = (d) => `${d.code}\u0000@${d.entityId ?? ''}\u0000@${d.message}`;
      const baseErrors = new Set(project.diagnostics.filter((d) => d.severity === 'error').map(errorKey));
      const candidates = mutationCandidates(model).filter((m) => (!operators.length || operators.includes(m.operator)) && (!scope || inScope(m, scope)));
      const sample = sampleMutants(candidates, seed, count);

      // The claims each mutant can change: by the impact graph for every claim, and by footprint for those whose
      // result has one narrower than everything.
      const graph = withClaims ? dependencyGraph(model, { recorded: expandCoverage(data.recorded) ?? undefined }) : null;
      /** @type {Map<string, string[]>} */
      const reachCache = new Map();
      /** @param {import('./mutate.js').Mutant} m */
      const reached = (m) => {
        const nodes = [m.target, ...(m.behavior ? [m.behavior] : [])];
        const key = nodes.join('\u0001');
        if (!reachCache.has(key)) reachCache.set(key, impactedClaims(/** @type {any} */ (graph), nodes.map((id) => changedNode(model, id))));
        return /** @type {string[]} */ (reachCache.get(key));
      };
      const needFootprints = withClaims && sample.some((m) => !BEHAVIOUR_OPERATORS.has(m.operator));
      const baseIds = new Set(withClaims ? (needFootprints ? (model.byKind.claim ?? []).map((c) => c.id) : sample.flatMap(reached)) : []);
      // Claims whose scenarios have other runs are decided with the bounded exploration, as claims does.
      const baseExplorations = withClaims ? await exploreClaims(model, { claims: [...baseIds] }) : undefined;
      const baseline = withClaims ? evaluateClaimsIn(model, baseIds, { recorded, stamps, explorations: baseExplorations }) : [];
      const positive = new Set(baseline.filter((r) => POSITIVE_STATUSES.has(r.status)).map((r) => r.claimId));
      const narrow = baseline.filter((r) => positive.has(r.claimId) && r.footprint && !r.footprint.all);
      let evaluations = 0;

      /** @type {import('./mutate.js').MutantOutcome[]} */
      const outcomes = [];
      for (const mutant of sample) {
        const tx = project.apply(mutant.ops, { origin: 'cli' });
        if (!tx.ok) {
          // Only errors the mutant adds count, so a specification that already has errors does not kill every mutant.
          const codes = tx.diagnostics.filter((d) => d.severity === 'error' && !baseErrors.has(errorKey(d))).map((d) => d.code);
          const refusedBy = codes.length ? [...new Set(codes)] : [tx.code ?? 'transaction.refused'];
          outcomes.push({ mutant, killedBy: refusedBy, refusedBy, ...(withClaims ? { claims: reached(mutant).filter((id) => positive.has(id)).sort() } : {}) });
          continue;
        }
        if (!withClaims) {
          project.undo();
          outcomes.push({ mutant, killedBy: [] });
          continue;
        }
        const after = requireModel(project);
        const ids = new Set(reached(mutant).filter((id) => positive.has(id)));
        for (const id of claimsToRecompute(narrow, model, after, tx.affected)) if (positive.has(id)) ids.add(id);
        const explorations = ids.size ? await exploreClaims(after, { claims: [...ids] }) : undefined;
        const results = evaluateClaimsIn(after, ids, { recorded, stamps, explorations });
        evaluations += results.length;
        project.undo();
        // A claim kills a mutant only by becoming violated; one that merely loses its trigger (vacuous) or cannot
        // be decided did not detect it, and is reported apart.
        const kills = results.filter((r) => r.status === 'violated').map((r) => ({ claim: r.claimId, status: r.status }));
        const blurred = results.filter((r) => r.status !== 'violated' && !POSITIVE_STATUSES.has(r.status)).map((r) => ({ claim: r.claimId, status: r.status }));
        outcomes.push({ mutant, killedBy: kills.length ? ['claim.regressed'] : [], claims: [...ids].sort(), kills, ...(blurred.length ? { blurred } : {}) });
      }
      if (project.semanticHash !== hash) throw new CliError('mutate.not-restored', 'A mutant was not undone; the project no longer has the hash it was loaded with.');
      const claims = withClaims ? perClaim(outcomes) : null;
      /** @type {string|null} */
      let recordFile = null;
      if (record && claims) {
        const next = mergeRecord(data.mutation ?? null, { semanticHash: hash, operators: [...new Set(sample.map((m) => m.operator))], scope: scope ? scopeIds : null, perClaim: claims });
        recordFile = (await ws.writeMutation(ctx.projectName, next)).file;
      }
      const result = {
        seed,
        candidates: candidates.length,
        ...(scope ? { scope: scopeIds } : {}),
        ...mutationReport(outcomes),
        ...(claims ? { claimEvaluations: evaluations, perClaim: claims } : {}),
        ...(recordFile ? { recorded: recordFile } : {}),
        wallMs: Date.now() - started,
      };
      return { result, semanticHash: hash };
    },
  },

  impact: {
    usage: 'impact --change <change.json>',
    summary: 'The claims a change set re-marks: those that depend, through the dependency graph (assumptions, discharging claims, the entities their evaluate names, evidence and the files its tests cover, theorems, the declarations and files their statements use, measurements), on an entity the change\'s operations add, change or remove, or on a file it names. Decided in Lean (formal/Exegra/Impact.lean). Changes to guarantees (a claim\'s statement or evaluate) are listed apart. Changes nothing.',
    options: { change: { type: 'string' } },
    run: async (ctx) => {
      if (ctx.values.change === undefined) throw usage('missing-argument', 'Give the change set with --change <change.json>.');
      const change = readChangeSet(ctx, String(ctx.values.change));
      const { data, project } = await loadProject(ctx);
      const beforeModel = requireModel(project);
      const hash = project.semanticHash;
      let afterModel = beforeModel;
      if (change.ops.length) {
        const tx = project.apply(change.ops, { origin: 'cli' });
        if (!tx.ok) throw new CliError('impact.transaction-refused', tx.message ?? 'The change set\'s operations were refused.', { diagnostics: tx.diagnostics.map(serializeDiagnostic) });
        afterModel = requireModel(project);
      }
      const nodes = [...changedEntityNodes(afterModel, change.entities), ...fileNodes(change.files)];
      const fromOps = changeImpact(beforeModel, afterModel, { files: change.files, recorded: expandCoverage(data.recorded) ?? undefined });
      const extra = change.entities.length ? impactedClaims(dependencyGraph(afterModel, { recorded: expandCoverage(data.recorded) ?? undefined }), nodes) : [];
      const remark = [...new Set([...fromOps.remark, ...extra])].sort();
      return { result: { remark, guaranteeChanges: fromOps.guaranteeChanges, changed: [...fromOps.changed, ...changedEntityNodes(afterModel, change.entities)] }, semanticHash: hash };
    },
  },

  'plan-delete': {
    usage: 'plan-delete <id>',
    summary: 'What a cascade delete of an entity would remove and repair. Changes nothing.',
    options: { ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = positional(ctx, 0, 'id');
      requireEntity(model, id);
      return { result: planDelete(model, id), semanticHash: project.semanticHash };
    },
  },

  'replay-edits': {
    usage: 'replay-edits --file <capture.json>',
    summary: 'Check captured replies and a durable read against both serial orders of the two-session edit scenario.',
    options: { file: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      if (!ctx.values.file) throw usage('missing-argument', 'Give a capture with --file.');
      let capture;
      try {
        capture = JSON.parse(fs.readFileSync(ctx.values.file, 'utf8'));
      } catch (err) {
        throw usage('invalid-argument', `Cannot read the edit capture: ${/** @type {Error} */ (err).message}`);
      }
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      requireEntity(model, 'two-session-edit-race', 'scenario');
      const result = checkEditHistory(model, capture);
      if (result.verdict !== 'compatible') {
        throw new CliError(`replay.${result.verdict}`, result.reason, { result: { ...result, semanticHash: project.semanticHash } });
      }
      return { result, semanticHash: project.semanticHash };
    },
  },

  revise: {
    usage: 'revise [--id <revision id>] [--from <spec file>] [--description <text>] [--write] [--label <text>]',
    summary: 'Record a revision: the steps (add, remove, rename, retype, change) that turn an earlier stored-data schema into the current one, each with its effect on stored data. The earlier schema is where the recorded revisions end, or that of the specification --from names (an earlier copy; uids match through recorded identities). Prints the revision; --write appends it to the revisions section through apply.',
    options: { id: { type: 'string' }, from: { type: 'string' }, description: { type: 'string' }, write: { type: 'boolean' }, label: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const loaded = await loadProject(ctx);
      const model = requireModel(loaded.project);
      /** @type {Map<string, any>} */
      let before;
      if (typeof ctx.values.from === 'string') {
        const earlier = new Project({ specText: fs.readFileSync(String(ctx.values.from), 'utf8') });
        if (!earlier.model) throw new CliError('revise.from', `${ctx.values.from} does not parse.`);
        before = schemaOf(earlier.model);
      } else {
        const r = replay(model);
        if (r.problems.length) throw new CliError('revise.replay', `The recorded revisions do not apply (${r.problems[0].revision.id}, step ${r.problems[0].step + 1}: ${r.problems[0].reason}); fix them before recording another.`);
        before = r.schema;
      }
      const steps = diffSchemas(before, schemaOf(model));
      /** @type {{effect: string}[]} */
      const effects = [];
      let s = before;
      /** @type {Set<string>} */
      const fresh = new Set();
      for (const st of steps) {
        effects.push({ effect: dataEffect(s, st, fresh) });
        if (st.op === 'add') fresh.add(st.element);
        const next = applyStep(s, st);
        if (!next.ok) throw new CliError('internal.revise', `A computed step does not apply: ${next.reason}.`);
        s = next.schema;
      }
      const taken = new Set(model.entities.keys());
      let id = typeof ctx.values.id === 'string' ? ctx.values.id : `revision-${(model.byKind.revision ?? []).length + 1}`;
      if (ctx.values.id === undefined) for (let n = 2; taken.has(id); n++) id = `revision-${(model.byKind.revision ?? []).length + n}`;
      const data = { id, ...(typeof ctx.values.description === 'string' ? { description: ctx.values.description } : {}), steps };
      const result = { revision: data, effects: steps.map((st, i) => ({ step: i, op: st.op, element: st.element, effect: effects[i].effect })), empty: steps.length === 0 };
      if (ctx.values.write !== true || !steps.length) return { result, semanticHash: loaded.project.semanticHash };
      const applied = await applyOperationList(ctx, [{ type: 'CreateEntity', kind: 'revision', data }], { loaded, label: ctx.values.label ?? `revise ${id}` });
      return { result: { ...result, applied: applied.result }, semanticHash: applied.semanticHash };
    },
  },
};
