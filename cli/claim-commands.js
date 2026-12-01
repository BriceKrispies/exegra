// Commands that evaluate claims: claims, evaluate and gaps.

import { hierarchyIds, hierarchyOf } from '../src/core/query.js';
import { evaluateClaims, evaluateClaim } from '../src/core/claims.js';
import { CLAIM_STATUSES } from '../src/core/claim-methods.js';
import { claimStrength } from '../src/core/claim-strength.js';
import { levelOf } from '../src/core/abstraction.js';
import { usage, INLINE_OPTIONS, serializeDiagnostic, strengthFields, summarize, listValue, requireEntity, requireModel, loadProject } from './context.js';
import { stampsFor, withLean, withMeasurements } from './recorded.js';
import { explorationsFor, EXPLORE_OPTIONS } from '../tools/claim-explorer.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Diagnostic} Diagnostic */
/** @typedef {import('./context.js').CommandDef} CommandDef */

/** @type {Record<string, CommandDef>} */
export const CLAIM_COMMANDS = {
  claims: {
    usage: 'claims [--status <status>] [--explore-max-states N] [--explore-timeout S] [--no-explore]',
    summary: 'Evaluated claim results, with the recorded evidence results applied. A trace claim whose scenarios have other runs than the scripted one (fault subsets, draws, simultaneous deliveries) is also explored by the explorer of exegra prove, within a budget per call (--explore-max-states, default 20000; --explore-timeout in seconds, default 10), with the results cached; --no-explore skips it, and such claims are then not verified.',
    options: { status: { type: 'string' }, ...EXPLORE_OPTIONS, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { data, project } = await loadProject(ctx);
      const model = requireModel(project);
      const { status } = ctx.values;
      if (status !== undefined && !(status in CLAIM_STATUSES)) {
        throw usage('invalid-argument', `--status must be one of: ${Object.keys(CLAIM_STATUSES).join(', ')}.`);
      }
      const strength = claimStrength(model);
      const explorations = await explorationsFor(model, ctx);
      const result = evaluateClaims(model, { recorded: withLean(model, data.recorded, ctx), stamps: stampsFor(ctx), explorations })
        .map((r) => {
          const claim = model.entities.get(r.claimId);
          return { ...r, statement: claim?.data.statement ?? null, kind: claim?.data.kind ?? r.kind, ...strengthFields(strength, r.claimId) };
        })
        .filter((r) => status === undefined || r.status === status);
      return { result, semanticHash: project.semanticHash };
    },
  },

  evaluate: {
    usage: 'evaluate [<claimId>] [--cut <id> | --hierarchy <id> --depth N | --expand a,b | --finest] [--explore-max-states N] [--explore-timeout S] [--no-explore]',
    summary: 'Evaluate one claim or all claims. A violated claim is a finding; the command still succeeds. With a cut (--cut names a declared one; --hierarchy with --depth, --expand or --finest gives an ad hoc one), every claim stated at a cut is evaluated at that cut instead: what the application shows for it at the cut a view draws.',
    options: { cut: { type: 'string' }, hierarchy: { type: 'string' }, depth: { type: 'string' }, expand: { type: 'string' }, finest: { type: 'boolean' }, ...EXPLORE_OPTIONS, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { data, project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = ctx.positionals[0];
      // Lean theorem checks matter only to lean-theorem claims (and to a requirement, through the claims modelling it).
      const one = id !== undefined ? model.entities.get(id) : undefined;
      const needsLean = !one || one.data.kind === 'requirement' || one.data.evaluate?.method === 'lean-theorem' || one.data.evaluate?.method === 'conformance-verified-refinement';
      const recorded = needsLean ? withLean(model, data.recorded, ctx) : withMeasurements(model, data.recorded ?? undefined, ctx);
      const stamps = stampsFor(ctx);
      const strength = claimStrength(model);
      const { cut, hierarchy, depth, expand, finest } = ctx.values;
      /** @type {string|{hierarchy: string, blocks: string[]}|null} */
      let atCut = null;
      if (cut !== undefined) {
        if (hierarchy !== undefined || depth !== undefined || expand !== undefined || finest !== undefined) throw usage('invalid-argument', '--cut names a declared cut; it takes none of --hierarchy, --depth, --expand, --finest.');
        atCut = requireEntity(model, cut, 'cut').id;
      } else if (hierarchy !== undefined || depth !== undefined || expand !== undefined || finest !== undefined) {
        const hid = hierarchy ?? 'logical';
        if (!hierarchyOf(model, hid)) throw usage('invalid-argument', `Unknown hierarchy "${hid}"; the hierarchies are: ${hierarchyIds(model).join(', ')}.`);
        const d = depth === undefined ? undefined : Number(depth);
        if (d !== undefined && (!Number.isInteger(d) || d < 0)) throw usage('invalid-argument', '--depth must be a whole number of at least 0.');
        const level = /** @type {any} */ (levelOf(model, { hierarchy: hid, expand: listValue(expand), depth: d, finest: finest === true }));
        atCut = { hierarchy: hid, blocks: level.blocks };
      }
      const claimId = id !== undefined ? requireEntity(model, id, 'claim').id : undefined;
      const explorations = await explorationsFor(model, ctx, claimId === undefined ? null : [claimId, ...(model.byKind.claim ?? []).filter((c) => (Array.isArray(c.data.models) ? c.data.models : [c.data.models]).includes(claimId)).map((c) => c.id)]);
      const results = (claimId !== undefined
        ? [evaluateClaim(model, claimId, { recorded, stamps, atCut, explorations })]
        : evaluateClaims(model, { recorded, stamps, atCut, explorations })).map((r) => ({ ...r, ...strengthFields(strength, r.claimId) }));
      return { result: { results, summary: summarize(results) }, semanticHash: project.semanticHash };
    },
  },

  gaps: {
    usage: 'gaps',
    summary: 'Unspecified or inconsistent things: warnings and gaps, open unknowns, unevaluated claims, components without realisation.',
    options: { ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { data, project } = await loadProject(ctx);
      const model = requireModel(project);
      const components = model.byKind.component ?? [];
      /** @type {{component: string, text: string}[]} */
      const unknowns = [];
      for (const c of components) {
        if (!Array.isArray(c.data.unknowns)) continue;
        for (const text of c.data.unknowns) unknowns.push({ component: c.id, text });
      }
      const results = evaluateClaims(model, { recorded: data.recorded ?? undefined, stamps: stampsFor(ctx) });
      const result = {
        diagnostics: project.diagnostics.filter((d) => d.severity !== 'error').map(serializeDiagnostic),
        unknowns,
        unevaluatedClaims: results.filter((r) => r.status === 'not-evaluated').map((r) => r.claimId),
        undeclaredRealisation: components.filter((c) => c.data.implementation === undefined).map((c) => c.id),
      };
      return { result, semanticHash: project.semanticHash };
    },
  },
};
