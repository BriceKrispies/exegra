// Commands over the model as a whole: generated artifacts, Markdown, traceability, extraction, cuts and derived
// models, decomposition, the SQLite store, readiness and coverage.

import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { createWorkspace, FACT_FILES } from '../tools/workspace.js';
import { checkTraceability } from '../tools/traceability.js';
import { extractRepository, readFacts, factsDrift, factsText } from '../tools/extract.js';
import { attachObserved, reconcile, extractionOf, stripExtracted } from '../src/core/extraction.js';
import { readinessGaps } from '../src/core/readiness.js';
import { machineCoverage, coverageOperations, DEFAULT_BOUND, DEFAULT_MAX_RUNS } from '../src/core/machine-coverage.js';
import { functionCoverage } from '../src/core/function-coverage.js';
import { hierarchyIds, hierarchyOf, cutMap, cutBlocksOf, abstractionOf, elementKindOf } from '../src/core/query.js';
import { evaluateClaims } from '../src/core/claims.js';
import { deriveModel, derivedJson } from '../src/core/abstraction.js';
import { coherenceReport, checkCoherence, checkContractConformance } from '../src/core/coherence.js';
import { functionComposition } from '../src/core/function-composition.js';
import { liftFaults } from '../src/core/fault-lifting.js';
import { generateCandidates, compareCandidates, candidatesOfData, acceptCandidate, VALIDITY_CONDITIONS, BEHAVIOURAL_CONDITIONS, GRAINS, SOURCES, NOT_MEANING } from '../src/core/decomposition.js';
import { PROVENANCES } from '../src/core/interactions.js';
import { HERE, CliError, usage, INLINE_OPTIONS, serializeDiagnostic, listValue, requireEntity, requireModel, positional, sha256Hex, loadProject, loadRoots, applyOperationList, positiveInt } from './context.js';
import { stampsFor } from './recorded.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Diagnostic} Diagnostic */
/** @typedef {import('./context.js').CommandDef} CommandDef */

/**
 * The candidates a decompose or accept-decomposition command works on: those given in --file, then the generated ones.
 * @param {any} ctx @param {Model} model
 */
function gatherCandidates(ctx, model) {
  const v = ctx.values;
  const scope = v.scope ?? model.system?.id;
  if (!scope || !elementKindOf(model, scope)) throw usage('invalid-argument', `--scope must name an element; "${String(scope)}" is not one.`);
  const grain = v.grain ?? 'children';
  if (!GRAINS.includes(/** @type {any} */ (grain))) throw usage('invalid-argument', `--grain is one of ${GRAINS.join(', ')}.`);
  const sources = listValue(v.source);
  for (const s of sources) if (!SOURCES.includes(s)) throw usage('invalid-argument', `--source names "${s}"; the sources are ${SOURCES.join(', ')}.`);
  const provenance = v.provenance === undefined ? null : listValue(v.provenance);
  if (provenance) for (const p of provenance) if (!PROVENANCES.includes(/** @type {any} */ (p))) throw usage('invalid-argument', `--provenance names "${p}"; the provenances are ${PROVENANCES.join(', ')}.`);
  const dirDepth = v['dir-depth'] === undefined ? undefined : Number(v['dir-depth']);
  if (dirDepth !== undefined && (!Number.isInteger(dirDepth) || dirDepth < 1)) throw usage('invalid-argument', '--dir-depth must be a whole number of at least 1.');
  /** @type {any[]} */
  let given = [];
  if (v.file !== undefined) {
    const file = path.resolve(process.cwd(), v.file);
    let doc;
    try { doc = JSON.parse(fs.readFileSync(file, 'utf8')); } catch (err) { throw usage('invalid-argument', `--file ${v.file} is not readable JSON: ${/** @type {Error} */ (err).message}`); }
    given = candidatesOfData(doc);
  }
  const common = { scope, grain: /** @type {any} */ (grain), provenance };
  const generated = generateCandidates(model, { ...common, sources: sources.length ? sources : undefined, dirDepth, bases: given.map((c) => ({ scope, grain, ...c })) });
  const all = [...given.map((c) => ({ scope, grain, ...c })), ...generated.candidates];
  const ids = new Set();
  for (const c of all) { if (ids.has(c.id)) throw usage('invalid-argument', `Two candidates have the id "${c.id}".`); ids.add(c.id); }
  return { scope, grain, provenance, common, generated, all };
}

/** @type {Record<string, CommandDef>} */
export const MODEL_COMMANDS = {
  generate: {
    usage: 'generate [--all] [--write]',
    summary: 'Generate artifacts from the model. Deterministic: same model, same bytes. --write also stores them under generated/.',
    options: { all: { type: 'boolean' }, write: { type: 'boolean' } },
    run: async (ctx) => {
      const { ws, data, project } = await loadProject(ctx);
      const model = requireModel(project);
      const claimResults = evaluateClaims(model, { recorded: data.recorded ?? undefined, stamps: stampsFor(ctx) });
      const traceability = checkTraceability(model, ctx.repoRoot, loadRoots(ws, ctx));
      const generatorFile = path.join(HERE, '..', 'src', 'core', 'generate', 'index.js');
      if (!fs.existsSync(generatorFile)) throw new CliError('generate.unavailable', 'src/core/generate/index.js does not exist.');
      const { generateAll } = await import(pathToFileURL(generatorFile).href);
      // The documents describe the declared model: the extracted relationships (hundreds of them) are facts to query, not prose.
      const files = generateAll(stripExtracted(model), { claimResults, diagnostics: project.diagnostics, traceability });
      /** @type {Record<string, {bytes: number, sha256: string}>} */
      const summary = {};
      for (const name of Object.keys(files).sort()) {
        summary[name] = { bytes: Buffer.byteLength(files[name], 'utf8'), sha256: sha256Hex(files[name]) };
      }
      if (ctx.values.write !== true) return { result: { files: summary }, semanticHash: project.semanticHash };
      const written = await ws.writeGenerated(ctx.projectName, files);
      return { result: { files: summary, written: written.written }, semanticHash: project.semanticHash };
    },
  },

  markdown: {
    usage: 'markdown [<documentPath>] [--out <dir>]',
    summary: 'Render documents to Markdown from a specification that holds them (document, section and caseTable entities, as an imported Markdown specification does). With a path: the text of that document. With --out: every document written under <dir>. Otherwise: the document paths.',
    options: { out: { type: 'string' } },
    run: async (ctx) => {
      const { data, project } = await loadProject(ctx);
      const { parse } = await import('jsonc-parser');
      const { reconstructMarkdown } = await import('../tools/import-markdown.js');
      const value = parse(data.spec.text);
      if (!Array.isArray(value?.documents) || value.documents.length === 0) throw new CliError('markdown.none', 'The specification declares no documents to render.');
      /** @type {Map<string, string>} */
      let files;
      try { files = reconstructMarkdown(value); } catch (err) { throw new CliError('markdown.render', /** @type {Error} */ (err).message); }
      const wanted = ctx.positionals[0];
      if (wanted !== undefined) {
        const text = files.get(wanted);
        if (text === undefined) throw new CliError('markdown.unknown', `No document has the path "${wanted}".`);
        return { result: { path: wanted, text }, semanticHash: project.semanticHash };
      }
      if (typeof ctx.values.out === 'string') {
        const outDir = path.resolve(ctx.values.out);
        for (const [p, text] of files) {
          const dest = path.resolve(outDir, ...p.split('/'));
          if (path.relative(outDir, dest).startsWith('..') || path.isAbsolute(path.relative(outDir, dest))) throw new CliError('markdown.path', `Document path "${p}" leaves the output directory.`);
          fs.mkdirSync(path.dirname(dest), { recursive: true });
          fs.writeFileSync(dest, text);
        }
        return { result: { out: outDir, written: files.size }, semanticHash: project.semanticHash };
      }
      return { result: { documents: [...files.keys()] }, semanticHash: project.semanticHash };
    },
  },

  traceability: {
    usage: 'traceability',
    summary: 'Compare declared implementation modules with the files on disk: this repository, or the realisation roots project.jsonc declares. Missing modules and unclaimed files are listed and exit 0; a file covered by two module elements (traceability.multiple-owners) is an error.',
    run: async (ctx) => {
      const { ws, project } = await loadProject(ctx);
      const model = requireModel(project);
      const result = checkTraceability(model, ctx.repoRoot, loadRoots(ws, ctx));
      if (result.errors.length) throw new CliError('traceability.multiple-owners', `${result.errors.length} file(s) belong to more than one module element.`, { diagnostics: result.errors, result });
      return { result, semanticHash: project.semanticHash };
    },
  },

  extract: {
    usage: 'extract [--check]',
    summary: 'Run the static extractor (tools/extract.js) over the implementation surface and write the fact file (specs/<project>/extracted/facts.json): per file its digest and its imports, re-exports and dynamic imports, with the extractor identity and version, and the claim markers of the test files (// @evidence <claim>...), from which the model derives the test evidence. With --check, write nothing and report whether the fact file describes the tree (exit 1 when it does not). Static structure only.',
    options: { check: { type: 'boolean' } },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const target = path.join(ctx.specs, ctx.projectName, FACT_FILES.extracted);
      if (ctx.values.check === true) {
        const stored = readFacts(target);
        const drift = stored ? factsDrift(stored, ctx.repoRoot) : null;
        const ok = !!drift && !drift.changed.length && !drift.missing.length && !drift.gone.length && !drift.extractor && !drift.evidence;
        if (!ok) throw new CliError('extract.stale', stored ? `The fact file does not describe the tree: ${drift?.changed.length} changed, ${drift?.missing.length} new, ${drift?.gone.length} gone file(s)${drift?.evidence ? ', and the claim markers of the tests changed' : ''}${drift?.extractor ? ', and another extractor version wrote it' : ''}.` : 'There is no fact file.', { result: { drift } });
        return { result: { current: true, files: stored?.files.length ?? 0 }, semanticHash: project.semanticHash };
      }
      const facts = extractRepository(ctx.repoRoot);
      fs.mkdirSync(path.dirname(target), { recursive: true });
      fs.writeFileSync(target, factsText(facts));
      return { result: { wrote: path.relative(ctx.repoRoot, target).split(path.sep).join('/'), files: facts.files.length, imports: facts.files.reduce((n, f) => n + f.imports.length, 0), evidence: facts.evidence?.length ?? 0, evidenceProblems: facts.evidenceProblems?.length ?? 0, extractor: facts.extractor }, semanticHash: project.semanticHash };
    },
  },

  reconcile: {
    usage: 'reconcile [--observed <recording facts file>]',
    summary: 'Reconcile the declared relationships with the extracted facts attached to the project (inside the extraction surface a static dependency is derived from the code, so a declared one is redundant, unwitnessed, reversed or of another kind), and with an observed recording when --observed names its fact file (tools/observe.js): an observed interaction with no declared relationship is reported, and a declared runtime interaction the recording does not show is reported as not observed, never as false. Extracted dependencies with no declared counterpart are not reported: they are the dependency. Runtime wiring is declared and never flagged for being unextracted.',
    options: { observed: { type: 'string' } },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const base = requireModel(project);
      /** @type {any} */
      let observed = null;
      if (typeof ctx.values.observed === 'string') {
        try { observed = JSON.parse(fs.readFileSync(path.resolve(process.cwd(), ctx.values.observed), 'utf8')); } catch (e) { throw new CliError('reconcile.observed', `The observed facts ${ctx.values.observed} cannot be read: ${/** @type {Error} */ (e).message}`); }
      }
      const model = attachObserved(base, observed);
      const r = reconcile(model);
      return { result: { extraction: extractionOf(model) ? { extractor: extractionOf(model)?.facts.extractor, files: extractionOf(model)?.facts.files.length, relationships: extractionOf(model)?.edges.length, external: extractionOf(model)?.external.length } : null, observed: observed ? observed.recording : null, ...r }, semanticHash: project.semanticHash };
    },
  },

  cut: {
    usage: 'cut [--cut <id>] [--hierarchy <id>] [--depth N | --expand a,b | --finest]',
    summary: 'The blocks of a cut and its abstraction map: every element at or below the cut -> its block (alpha_C), and the elements the cut opens. --cut names a declared cut; otherwise --hierarchy (default logical) with --depth, --expand or --finest gives an ad hoc one. With no option, lists the hierarchies and the declared cuts.',
    options: { cut: { type: 'string' }, hierarchy: { type: 'string' }, depth: { type: 'string' }, expand: { type: 'string' }, finest: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const { cut, hierarchy, depth, expand, finest } = ctx.values;
      if (cut === undefined && hierarchy === undefined && depth === undefined && expand === undefined && finest === undefined) {
        const hierarchies = hierarchyIds(model).map((id) => {
          const h = /** @type {any} */ (hierarchyOf(model, id));
          return { id, roots: h.roots.length, elements: h.order.length, depth: Math.max(0, ...h.depth.values()) };
        });
        const cuts = (model.byKind.cut ?? []).map((c) => {
          const m = cutMap(model, c.id);
          return { id: c.id, name: c.data.name ?? null, hierarchy: m?.hierarchy ?? null, blocks: m?.blocks.length ?? null };
        });
        return { result: { hierarchies, cuts }, semanticHash: project.semanticHash };
      }
      /** @type {{cut: string|null, hierarchy: string, blocks: string[], expanded: string[], map: Map<string, string>, problems: any[]}} */
      let m;
      if (cut !== undefined) {
        if (hierarchy !== undefined || depth !== undefined || expand !== undefined || finest !== undefined) throw usage('invalid-argument', '--cut names a declared cut; it takes none of --hierarchy, --depth, --expand, --finest.');
        requireEntity(model, cut, 'cut');
        const found = cutMap(model, cut);
        if (!found) throw new CliError('cut.hierarchy', `Cut "${cut}" is of a hierarchy the model does not have.`);
        m = found;
      } else {
        const hid = hierarchy ?? 'logical';
        const h = hierarchyOf(model, hid);
        if (!h) throw usage('invalid-argument', `Unknown hierarchy "${hid}"; the hierarchies are: ${hierarchyIds(model).join(', ')}.`);
        let d;
        if (depth !== undefined) {
          d = Number(depth);
          if (!Number.isInteger(d) || d < 0) throw usage('invalid-argument', '--depth must be a whole number of at least 0.');
        }
        const r = cutBlocksOf(h, { expand: listValue(expand), depth: d, finest: finest === true });
        m = { cut: null, hierarchy: hid, blocks: r.blocks, expanded: r.expanded, map: abstractionOf(h, r.blocks), problems: r.problems };
      }
      if (m.problems.length) throw new CliError('cut.invalid', `The cut is not well formed: ${m.problems.map((p) => p.message).join(' ')}`, { result: { problems: m.problems } });
      /** @type {Record<string, string[]>} */
      const members = {};
      for (const [e, b] of m.map) (members[b] ??= []).push(e);
      return {
        result: {
          cut: m.cut, hierarchy: m.hierarchy,
          blocks: m.blocks.map((b) => ({ id: b, kind: elementKindOf(model, b), elements: members[b]?.length ?? 0 })),
          expanded: m.expanded,
          map: Object.fromEntries(m.map),
        },
        semanticHash: project.semanticHash,
      };
    },
  },

  'compose-functions': {
    usage: 'compose-functions [<functionId>]',
    summary: 'Functional composition along the hierarchy (src/core/function-composition.js): the functions attached to elements (function.element) and, for each function that declares a composition, its stages with their signatures, the signature the composition derives (first stage parameters, last stage returns, the shared error union), the declared one, and every disagreement (function.composition-*). With a function id, only that composite. A project whose composition does not hold still succeeds; the problems are the finding.',
    options: { ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = ctx.positionals[0];
      const r = functionComposition(model);
      if (id !== undefined) requireEntity(model, id, 'function');
      const composites = id === undefined ? r.composites : r.composites.filter((c) => c.function === id);
      return { result: { attached: id === undefined ? r.attached : r.attached.filter((a) => a.function === id), composites, holds: composites.every((c) => c.holds) }, semanticHash: project.semanticHash };
    },
  },

  'lift-faults': {
    usage: 'lift-faults [--cut <id>] [--hierarchy <id>] [--depth N | --expand a,b | --finest]',
    summary: 'Fault lifting (src/core/fault-lifting.js): each failure mode located at an element or an interaction, with the logical interactions it fails directly and through realisation maps (a hop of a realisation path, or an element of the realisation hierarchy such as a host that a hop runs through), as the interaction failure its kind causes (unavailable, delayed, lost, ...). Then lifted with a cut: the failure of each derived interaction (from, to, kind) and the failures internal to a block. A deployment-level fault thus appears at the logical level as the interaction failures it causes. --cut names a declared cut; otherwise --hierarchy (default logical) with --depth, --expand or --finest (default: finest) gives an ad hoc one.',
    options: { cut: { type: 'string' }, hierarchy: { type: 'string' }, depth: { type: 'string' }, expand: { type: 'string' }, finest: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const { cut, hierarchy, depth, expand, finest } = ctx.values;
      /** @type {{hierarchy: string, cut: string|null, map: Map<string, string>}} */
      let level;
      if (cut !== undefined) {
        if (hierarchy !== undefined || depth !== undefined || expand !== undefined || finest !== undefined) throw usage('invalid-argument', '--cut names a declared cut; it takes none of --hierarchy, --depth, --expand, --finest.');
        requireEntity(model, cut, 'cut');
        const found = cutMap(model, cut);
        if (!found) throw new CliError('cut.hierarchy', `Cut "${cut}" is of a hierarchy the model does not have.`);
        if (found.problems.length) throw new CliError('cut.invalid', `The cut is not well formed: ${found.problems.map((p) => p.message).join(' ')}`, { result: { problems: found.problems } });
        level = { hierarchy: found.hierarchy, cut: found.cut, map: found.map };
      } else {
        const hid = hierarchy ?? 'logical';
        const h = hierarchyOf(model, hid);
        if (!h) throw usage('invalid-argument', `Unknown hierarchy "${hid}"; the hierarchies are: ${hierarchyIds(model).join(', ')}.`);
        let d;
        if (depth !== undefined) {
          d = Number(depth);
          if (!Number.isInteger(d) || d < 0) throw usage('invalid-argument', '--depth must be a whole number of at least 0.');
        }
        const useFinest = finest === true || (d === undefined && expand === undefined);
        const r = cutBlocksOf(h, { expand: listValue(expand), depth: d, finest: useFinest });
        if (r.problems.length) throw new CliError('cut.invalid', `The cut is not well formed: ${r.problems.map((p) => p.message).join(' ')}`, { result: { problems: r.problems } });
        level = { hierarchy: hid, cut: null, map: abstractionOf(h, r.blocks) };
      }
      return { result: liftFaults(model, level), semanticHash: project.semanticHash };
    },
  },

  derive: {
    usage: 'derive [--cut <id>] [--hierarchy <id>] [--depth N | --expand a,b | --finest] [--coarsen <kinds>|all]',
    summary: 'The derived architectural model at a cut (src/core/abstraction.js): its blocks (with the implicit blocks of opened elements that facts are attached to), the lifted interactions per kind with their complete witness sets, summaries and footprints, the fibre of each block, its boundary, and its derived interface compared with its declared ports, connector contractions, contract realisation paths, realisation maps between hierarchies, and the diagnostics of the abstraction (V1 partition, V2 witnessed facts, V3 interface agreement, V4 kind preservation, port connections, realisations). --cut names a declared cut; otherwise --hierarchy (default logical) with --depth, --expand or --finest gives an ad hoc one. --coarsen relabels each kind to its nearest listed ancestor kind (all: to the kinds directly under interacts-with). Loads no renderer code.',
    options: { cut: { type: 'string' }, hierarchy: { type: 'string' }, depth: { type: 'string' }, expand: { type: 'string' }, finest: { type: 'boolean' }, coarsen: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const { cut, hierarchy, depth, expand, finest, coarsen } = ctx.values;
      /** @type {any} */
      let ref;
      if (cut !== undefined) {
        if (hierarchy !== undefined || depth !== undefined || expand !== undefined || finest !== undefined) throw usage('invalid-argument', '--cut names a declared cut; it takes none of --hierarchy, --depth, --expand, --finest.');
        requireEntity(model, cut, 'cut');
        ref = { cut };
      } else {
        const hid = hierarchy ?? 'logical';
        if (!hierarchyOf(model, hid)) throw usage('invalid-argument', `Unknown hierarchy "${hid}"; the hierarchies are: ${hierarchyIds(model).join(', ')}.`);
        let d;
        if (depth !== undefined) {
          d = Number(depth);
          if (!Number.isInteger(d) || d < 0) throw usage('invalid-argument', '--depth must be a whole number of at least 0.');
        }
        ref = { hierarchy: hid, expand: listValue(expand), depth: d, finest: finest === true };
      }
      const kinds = coarsen === undefined ? null : coarsen === 'all' ? 'all' : listValue(coarsen);
      if (Array.isArray(kinds)) for (const k of kinds) if (!Object.hasOwn(model.meta.relationshipKinds, k)) throw usage('invalid-argument', `--coarsen names "${k}", which is not a relationship kind.`);
      const derived = deriveModel(model, ref, { coarsen: kinds });
      if (!derived) throw new CliError('cut.hierarchy', 'The cut is of a hierarchy the model does not have.');
      const invalid = derived.diagnostics.filter((x) => x.condition === 'V1' && x.severity === 'error');
      if (invalid.length) throw new CliError('cut.invalid', `The cut is not a valid abstraction: ${invalid.map((x) => x.message).join(' ')}`, { result: { diagnostics: invalid } });
      return { result: derivedJson(derived), semanticHash: project.semanticHash };
    },
  },

  coherence: {
    usage: 'coherence [--cut <id>]',
    summary: 'Structure-behaviour coherence (V5, src/core/coherence.js). Message interactions are derived from behaviours alone: an event emitted by a behavior whose subject is one element and consumed by a behavior whose subject is another is a message between the two. Each must be witnessed by a relationship of message class (a kind that moves control or data) between the same two elements at the base, and at a cut by a derived interaction whose witnesses include such a relationship between those two elements: a coarse edge over a different witness is reported as different-witness, never accepted. Without --cut it checks the base, every hierarchy at its finest cut and every declared cut, and lists each unwitnessed message once with the cuts that report it. Reports the event, the emitting and consuming behaviors, the elements and the cut.',
    options: { cut: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const { cut } = ctx.values;
      if (cut === undefined) return { result: coherenceReport(model), semanticHash: project.semanticHash };
      requireEntity(model, cut, 'cut');
      const one = checkCoherence(model, { cut });
      return { result: { ok: one.findings.length === 0, ...one }, semanticHash: project.semanticHash };
    },
  },

  'boundary-contracts': {
    usage: 'boundary-contracts',
    summary: 'Contract conformance at boundaries (V7, src/core/coherence.js): every relationship that declares a contract must have the events that cross it typed by that contract. Reports each hop where events pass between the two elements and none belongs to the contract (untyped), with the events that pass; hops where no behavior exchanges an event are listed apart as unmodelled (nothing crosses, so nothing is untyped, but nothing shows the contract is followed).',
    options: { ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      return { result: checkContractConformance(requireModel(project)), semanticHash: project.semanticHash };
    },
  },

  decompose: {
    usage: 'decompose --scope <element> [--grain children|leaves|modules] [--source <sources>] [--file <candidates.json>] [--provenance <list>] [--dir-depth N] [--candidate <id>] [--evidence]',
    summary: 'Candidate decompositions of an element (src/core/decomposition.js, M7 structural): a candidate is a hierarchy over the same elements and never changes a fact. Candidates are generated from the established semantics (--source: declared, directory, cycles, contracts, connectors, refinement; default all) and read from --file (a JSON list, or {scope, grain, candidates: [{id, blocks: [{id, members}], rest}]}). Each is checked against the validity conditions: the structural ones V1 partition, V2 witnessed coarse facts, V3 interface agreement and V4 kind preservation, and the behavioural ones V5 structure-behaviour coherence of the messages between blocks, V6 refinement where a block declares abstract behaviour (not applicable, with the reason, where none does) and V7 contract conformance of the boundaries between blocks; an invalid candidate is rejected with its failing condition and witnesses. `accept-decomposition` records one as a named hierarchy. A valid one is measured (boundary size, cohesion, coupling, cycles by class with back edges, interface size, contract coverage, redundancy, knowledge and provenance mix) and the measurements are put side by side in `comparison`; nothing is ranked or accepted, valid is not meaningful, and no fact changes. --candidate reports one candidate in full with the evidence of each boundary (crossing witnesses, cycle back edges, interactions no contract covers); --evidence adds it to every candidate. --provenance restricts the fact base (declared reproduces the audit\'s declared-relationship base). --grain names the elements regrouped: the scope\'s children (default), its leaves, or its module elements.',
    options: { scope: { type: 'string' }, grain: { type: 'string' }, source: { type: 'string' }, file: { type: 'string' }, provenance: { type: 'string' }, 'dir-depth': { type: 'string' }, candidate: { type: 'string' }, evidence: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const { scope, grain, provenance, common, generated, all } = gatherCandidates(ctx, model);
      const v = ctx.values;
      const chosen = v.candidate === undefined ? all : all.filter((c) => c.id === v.candidate);
      if (v.candidate !== undefined && !chosen.length) throw new CliError('candidate.unknown', `No candidate "${v.candidate}"; the candidates are ${all.map((c) => c.id).join(', ')}.`);
      const cmp = compareCandidates(model, chosen, { ...common, evidence: true });
      const full = v.candidate !== undefined || v.evidence === true;
      const reports = cmp.reports.map((r) => (full ? r : { ...r, evidence: null, acceptance: undefined }));
      return {
        result: {
          scope, grain, provenance: provenance ?? 'all', grainElements: generated.universe.length,
          conditions: VALIDITY_CONDITIONS.map((c) => c.id), notEvaluated: BEHAVIOURAL_CONDITIONS.filter((id) => !VALIDITY_CONDITIONS.some((c) => c.id === id)),
          candidates: reports, comparison: { candidates: cmp.candidates, rows: cmp.rows }, skipped: generated.skipped, note: NOT_MEANING,
        },
        semanticHash: project.semanticHash,
      };
    },
  },

  'accept-decomposition': {
    usage: "accept-decomposition --candidate <id> [--scope <element>] [--grain children|leaves] [--source <sources>] [--file <candidates.json>] [--provenance <list>] [--dir-depth N] [--dry-run] [--label <text>] [--expect-hash <hash>]",
    summary: 'Accept one candidate decomposition (src/core/decomposition.js, M7): a person deciding, recorded as one transaction that is one entry of the undo history. The candidate is generated or read as `decompose` does and evaluated first; it is refused (accept.not-valid, with its report) unless every validity condition V1 to V7 holds, and a measurement never accepts anything. The transaction creates the components the blocks need, the named hierarchy (the logical placement with the blocks under the scope) and two cuts of it, `<id>-top` (the scope as one block) and `<id>-cut` (the scope opened into the blocks), so the application navigates it at once (hierarchy and cut selectors) and a claim stated at a cut evaluates at them. --dry-run runs the transaction and writes nothing. Blocks of module elements cannot be recorded (accept.unrecordable).',
    options: { scope: { type: 'string' }, grain: { type: 'string' }, source: { type: 'string' }, file: { type: 'string' }, provenance: { type: 'string' }, 'dir-depth': { type: 'string' }, candidate: { type: 'string' }, 'dry-run': { type: 'boolean' }, label: { type: 'string' }, 'expect-hash': { type: 'string' } },
    run: async (ctx) => {
      const loaded = await loadProject(ctx);
      const { project } = loaded;
      const model = requireModel(project);
      const { common, all } = gatherCandidates(ctx, model);
      const id = ctx.values.candidate;
      if (id === undefined) throw usage('missing-argument', '--candidate names the candidate to accept.');
      const cand = all.find((c) => c.id === id);
      if (!cand) throw new CliError('candidate.unknown', `No candidate "${id}"; the candidates are ${all.map((c) => c.id).join(', ')}.`);
      const decided = acceptCandidate(project, cand, { ...common, dryRun: true });
      if (!decided.ok) throw new CliError(/** @type {string} */ (decided.code), /** @type {string} */ (decided.message), { result: { candidate: decided.report } });
      const applied = await applyOperationList(ctx, decided.operations, { label: ctx.values.label ?? `Accept decomposition ${id}`, loaded });
      const a = /** @type {NonNullable<typeof decided.report.acceptance>} */ (decided.report.acceptance);
      return {
        result: {
          accepted: id, scope: decided.report.scope, hierarchy: a.hierarchy.id, unrecorded: a.unrecorded, emptied: a.emptied, cuts: a.cuts.map((c) => c.id), components: a.components.map((c) => c.id), operations: decided.operations,
          conditions: decided.report.conditions.map((c) => ({ id: c.id, status: c.status, ...('reason' in c ? { reason: c.reason } : {}) })),
          transaction: applied.result, note: 'Accepted by a person through a transaction; undo reverses it as one step. Valid is not meaningful.',
        },
        semanticHash: applied.semanticHash,
      };
    },
  },

  store: {
    usage: 'store import|export [--db <file>] [--out <file>]',
    summary: 'Copy the specification into its SQLite store (import) or write the store back as JSONC text (export), byte for byte. The store defaults to <spec>.sqlite beside the specification; export writes the specification itself unless --out names another file, and refuses when the specification changed since the store last synchronised with it.',
    options: { db: { type: 'string' }, out: { type: 'string' } },
    run: async (ctx) => {
      const action = positional(ctx, 0, 'import|export');
      if (action !== 'import' && action !== 'export') throw usage('invalid-argument', `Unknown store action "${action}"; expected import or export.`);
      const { importFile, exportFile, defaultDbPath, StoreError } = await import('../tools/spec-store.js');
      const ws = createWorkspace(ctx.specs);
      const specFile = ws.specFile(ctx.projectName);
      const db = ctx.values.db !== undefined ? path.resolve(process.cwd(), ctx.values.db) : defaultDbPath(specFile);
      try {
        if (action === 'import') {
          const started = performance.now();
          const r = importFile(specFile, db, { project: ctx.projectName });
          return { result: { action, spec: specFile, db, entities: r.entities, trivia: r.trivia, refs: r.refs, length: r.length, ms: Math.round(performance.now() - started) }, semanticHash: r.semanticHash };
        }
        const out = ctx.values.out !== undefined ? path.resolve(process.cwd(), ctx.values.out) : specFile;
        const started = performance.now();
        const r = exportFile(db, out, { guard: out === specFile });
        return { result: { action, db, out, changed: r.changed, length: r.length, bytes: r.bytes, sha256: r.sha256, ms: Math.round(performance.now() - started) } };
      } catch (err) {
        if (err instanceof StoreError) throw new CliError(err.code, err.message, { diagnostics: err.diagnostics });
        throw err;
      }
    },
  },

  readiness: {
    usage: 'readiness',
    summary: 'List what the specification still lacks before code can be generated from it (codes ready.*). Exits 0 with or without gaps; validate reports them as errors only when system.generation is set.',
    options: { ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      return { result: { gaps: readinessGaps(model) }, semanticHash: project.semanticHash };
    },
  },

  'cover-machines': {
    usage: `cover-machines [<behaviorId>] [--bound N] [--max-runs N] [--write <dir>]`,
    summary: `Transition and guard-outcome coverage of every shipped implementation machine: what the scenarios exercise (from their traces), and for the rest a bounded breadth-first search over sequences of the machine's input events (default bound ${DEFAULT_BOUND} actions, ${DEFAULT_MAX_RUNS} engine runs per machine) that generates the scenarios reaching them. A transition nothing reaches is a finding, machine.transition-unreachable (an error when system.generation is set, and the command fails). --write <dir> writes the generated scenarios as apply operations to <dir>/ops.json.`,
    options: { bound: { type: 'string' }, 'max-runs': { type: 'string' }, write: { type: 'string' } },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      /** @param {string} name */
      const count = (name) => positiveInt(ctx.values[name], `--${name}`);
      const id = ctx.positionals[0];
      if (id !== undefined) requireEntity(model, id, 'behavior');
      const { machines, findings } = machineCoverage(model, { bound: count('bound'), maxRuns: count('max-runs'), machines: id === undefined ? undefined : [id] });
      if (id !== undefined && !machines.length) throw new CliError('cover.not-shipped', `"${id}" is not a shipped implementation-level machine.`);
      const sum = (/** @type {'transitions'|'guards'} */ k, /** @type {'covered'|'total'|'byScenarios'} */ f) => machines.reduce((n, m) => n + m[k][f], 0);
      /** @type {Record<string, any>} */
      const result = {
        summary: {
          machines: machines.length,
          transitions: { covered: sum('transitions', 'covered'), total: sum('transitions', 'total'), byScenarios: sum('transitions', 'byScenarios') },
          guards: { covered: sum('guards', 'covered'), total: sum('guards', 'total'), byScenarios: sum('guards', 'byScenarios') },
          generated: machines.reduce((n, m) => n + m.generated.length, 0),
          unreachable: findings.length,
        },
        table: machines.map((m) => ({
          machine: m.machine,
          transitions: `${m.transitions.covered}/${m.transitions.total}`,
          guards: `${m.guards.covered}/${m.guards.total}`,
          byScenarios: `${m.transitions.byScenarios}/${m.transitions.total} transitions, ${m.guards.byScenarios}/${m.guards.total} guard outcomes`,
          generated: m.generated.length,
          open: m.items.filter((i) => i.by === null).map((i) => (i.kind === 'transition' ? i.transition : `${i.transition} (guard ${i.outcome})`)),
        })),
        machines,
        findings: findings.map(serializeDiagnostic),
      };
      if (ctx.values.write !== undefined) {
        const dir = path.resolve(process.cwd(), ctx.values.write);
        const ops = coverageOperations(model, machines);
        fs.mkdirSync(dir, { recursive: true });
        const target = path.join(dir, 'ops.json');
        fs.writeFileSync(target, `${JSON.stringify(ops, null, 2)}\n`, 'utf8');
        result.written = { file: target, operations: ops.length };
      }
      const errors = findings.filter((d) => d.severity === 'error');
      if (errors.length) throw new CliError('cover.unreachable', `${errors.length} transition(s) of shipped machines are reached by no scenario and no sequence the search tried.`, { diagnostics: result.findings, result });
      return { result, semanticHash: project.semanticHash };
    },
  },

  'cover-functions': {
    usage: 'cover-functions [<functionId>] [--branches]',
    summary: 'Branch coverage of the function examples: for each function, the branches (if then and else, match arms, try value and error paths, fail) its examples take, covered/total, with the uncovered branches and where they are. --branches lists every branch. Exits 0; informational only, readiness does not ask for every branch to be taken.',
    options: { branches: { type: 'boolean' } },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = ctx.positionals[0];
      if (id !== undefined) requireEntity(model, id, 'function');
      const all = functionCoverage(model);
      const rows = all.filter((c) => id === undefined || c.id === id);
      const branch = (/** @type {any} */ b) => ({ id: b.id, kind: b.kind, label: b.label, where: b.where, line: b.line, column: b.column, text: b.text, ...(ctx.values.branches === true ? { covered: b.covered } : {}) });
      const result = {
        summary: {
          functions: all.length,
          withBranches: all.filter((c) => c.total > 0).length,
          fullyCovered: all.filter((c) => c.total > 0 && c.covered === c.total).length,
          branches: { covered: all.reduce((n, c) => n + c.covered, 0), total: all.reduce((n, c) => n + c.total, 0) },
          notEvaluated: all.filter((c) => !c.usable).map((c) => c.id),
        },
        functions: rows.map((c) => ({
          id: c.id, line: c.line, covered: c.covered, total: c.total, examples: c.examples, failedExamples: c.failedExamples, usable: c.usable,
          uncovered: c.branches.filter((b) => !b.covered).map(branch),
          ...(ctx.values.branches === true ? { branches: c.branches.map(branch) } : {}),
        })),
      };
      return { result, semanticHash: project.semanticHash };
    },
  },
};
