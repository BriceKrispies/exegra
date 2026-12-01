// Commands that judge a change to the specification without writing it unless asked: admit, mutate, impact,
// plan-delete and replay-edits.

import fs from 'node:fs';
import { planDelete } from '../src/core/operations.js';
import { evaluateClaims } from '../src/core/claims.js';
import { checkEditHistory } from '../src/core/edit-history.js';
import { dependencyGraph, impactedClaims, fileNodes, changeImpact } from '../src/core/impact.js';
import { expandCoverage } from './test-batch.js';
import { snapshot, compare, sideCounts, NON_ACKNOWLEDGEABLE, withClaimStrength, POSITIVE_STATUSES } from './admit.js';
import { mutationCandidates, sampleMutants, mutationReport, MUTATION_OPERATORS } from './mutate.js';
import { CliError, usage, INLINE_OPTIONS, serializeDiagnostic, listValue, requireEntity, requireModel, positional, loadProject, readOperations, writeProjectFiles } from './context.js';
import { stampsFor, withLean } from './recorded.js';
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
    usage: 'mutate [--seed <n>] [--count <n>] [--operator <name>[,...]] [--claims]',
    summary: "A mutation score for the checks: applies a seeded sample of generic breakages (a transition loses its guard, a reference is removed, a contract's auth or exposure is widened, a contract loses an error or a precondition) one at a time through the transaction pipeline and reports the fraction refused by validation and the integrity ratchet (with --claims also those that turn a positive claim non-positive), per operator, with the codes that refused them and every surviving mutant. --count 0 runs every candidate (default 40, seed 1). Changes nothing; always exits 0.",
    options: { seed: { type: 'string' }, count: { type: 'string' }, operator: { type: 'string', multiple: true }, claims: { type: 'boolean' } },
    run: async (ctx) => {
      const seed = ctx.values.seed === undefined ? 1 : Number(ctx.values.seed);
      const count = ctx.values.count === undefined ? 40 : Number(ctx.values.count);
      if (!Number.isInteger(seed) || seed < 0) throw usage('invalid-argument', '--seed is a non-negative integer.');
      if (!Number.isInteger(count) || count < 0) throw usage('invalid-argument', '--count is a non-negative integer (0 for every candidate).');
      const operators = (/** @type {string[]} */ (ctx.values.operator ?? [])).flatMap(listValue);
      const unknown = operators.filter((o) => !Object.hasOwn(MUTATION_OPERATORS, o));
      if (unknown.length) throw usage('invalid-argument', `Unknown operator ${unknown.join(', ')}; the operators are ${Object.keys(MUTATION_OPERATORS).join(', ')}.`);
      const { data, project } = await loadProject(ctx);
      const model = requireModel(project);
      const hash = project.semanticHash;
      const stamps = stampsFor(ctx);
      /** @param {Model} m */
      const positive = (m) => new Set(evaluateClaims(m, { recorded: withLean(m, data.recorded, ctx), stamps }).filter((r) => POSITIVE_STATUSES.has(r.status)).map((r) => r.claimId));
      const before = ctx.values.claims === true ? positive(model) : null;
      /** @param {Diagnostic} d */
      const errorKey = (d) => `${d.code} ${d.entityId ?? ''} ${d.message}`;
      const baseErrors = new Set(project.diagnostics.filter((d) => d.severity === 'error').map(errorKey));
      const candidates = mutationCandidates(model).filter((m) => !operators.length || operators.includes(m.operator));
      const outcomes = [];
      for (const mutant of sampleMutants(candidates, seed, count)) {
        const tx = project.apply(mutant.ops, { origin: 'cli' });
        /** @type {string[]} */
        let killedBy = [];
        if (!tx.ok) {
          // Only errors the mutant adds count, so a specification that already has errors does not kill every mutant.
          const codes = tx.diagnostics.filter((d) => d.severity === 'error' && !baseErrors.has(errorKey(d))).map((d) => d.code);
          killedBy = codes.length ? [...new Set(codes)] : [tx.code ?? 'transaction.refused'];
        } else {
          if (before) {
            const after = positive(requireModel(project));
            if ([...before].some((id) => !after.has(id))) killedBy = ['claim.regressed'];
          }
          project.undo();
        }
        outcomes.push({ mutant, killedBy });
      }
      if (project.semanticHash !== hash) throw new CliError('mutate.not-restored', 'A mutant was not undone; the project no longer has the hash it was loaded with.');
      return { result: { seed, candidates: candidates.length, ...mutationReport(outcomes) }, semanticHash: hash };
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
};
