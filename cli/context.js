// Shared by the command modules of the CLI: the error type, argument helpers, serialisation, and
// loading a project and its input. cli/commands.js is the registry that dispatches to the commands.

import { createHash } from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createWorkspace, WorkspaceError } from '../tools/workspace.js';
import { resolveRoots, RootsError } from '../tools/realisation-roots.js';
import { Project } from '../src/core/project.js';
import { locate, setLocator } from './locations.js';
import { OPERATIONS, OpError, Tx } from '../src/core/operations.js';
import { analyzeSpec } from '../src/core/analyze.js';
import { analyzeLayers } from '../src/core/layers.js';
import { entityLabel } from '../src/core/query.js';
import { applyConcordance } from '../src/core/concordance.js';
import { runScenario } from '../src/core/engine.js';
import { setTraceReader } from '../src/core/recorded-trace.js';
import { setBuildProvider } from '../src/core/claims/fidelity.js';
import { leanBuild } from '../tools/measure.js';
import { resolveCargo } from '../tools/cargo-outcomes.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Diagnostic} Diagnostic */

export const HERE = path.dirname(fileURLToPath(import.meta.url));
export const REPO_ROOT = path.resolve(HERE, '..');
export const DEFAULT_SPECS = path.join(REPO_ROOT, 'specs');
export const DEFAULT_PROJECT = 'exegra';


/** Failure raised by a command. `code` is stable and machine-readable. */
export class CliError extends Error {
  /**
   * @param {string} code
   * @param {string} message
   * @param {{diagnostics?: any[], result?: any}} [extra]
   */
  constructor(code, message, extra = {}) {
    super(message);
    this.name = 'CliError';
    this.code = code;
    this.diagnostics = extra.diagnostics ?? [];
    this.result = extra.result;
  }
}

/** @param {string} name @param {string} message */
export const usage = (name, message) => new CliError(`usage.${name}`, message);


/** Options accepted by every command. @type {Record<string, import('node:util').ParseArgsOptionDescriptor>} */
export const GLOBAL_OPTIONS = {
  project: { type: 'string' },
  specs: { type: 'string' },
  pretty: { type: 'boolean' },
};

/**
 * Options of the read-only commands that take --project: the project given inline, as a specification
 * file and its product files, with no registration under specs/.
 * @type {Record<string, import('node:util').ParseArgsOptionDescriptor>}
 */
export const INLINE_OPTIONS = {
  spec: { type: 'string' },
  product: { type: 'string', multiple: true },
};

// ---------------------------------------------------------------------------
// Serialisation and small helpers
// ---------------------------------------------------------------------------

/** @param {Diagnostic} d */
export function serializeDiagnostic(d) {
  const at = locate(d.loc);
  return {
    code: d.code,
    severity: d.severity,
    message: d.message,
    entityId: d.entityId ?? null,
    line: at.line,
    column: at.column,
    // The product file a diagnostic of a layered project is in, or the part file of a manifest; absent for a one-file specification.
    ...(at.file !== undefined ? { file: at.file } : {}),
  };
}

/** @param {Entity} e @param {boolean} withData */
export function entityJson(e, withData) {
  /** @type {Record<string, any>} */
  const out = {
    id: e.id,
    kind: e.kind,
    owner: e.owner ?? null,
    label: entityLabel(e),
    source: (({ file, line, column }) => ({ line, column, ...(file !== undefined ? { file } : {}) }))(locate(e.loc)),
  };
  if (withData) out.data = e.data;
  return out;
}

/**
 * Path of a reference relative to the entity that holds it, e.g. "from" or "ports.0.contract".
 * @param {Model} model @param {{from: string, path: (string|number)[]}} ref
 */
export function viaOf(model, ref) {
  const from = model.entities.get(ref.from);
  return ref.path.slice(from ? from.path.length : 0).map(String).join('.');
}

/** @param {Diagnostic[]} diagnostics */
export function countSeverities(diagnostics) {
  const count = (/** @type {string} */ s) => diagnostics.filter((d) => d.severity === s).length;
  return { errors: count('error'), warnings: count('warning'), gaps: count('info') };
}

/**
 * The check and grounding of a claim (src/core/claim-strength.js), as fields of its result.
 * @param {Map<string, import('../src/core/claim-strength.js').Strength>} strength @param {string} claimId
 */
export function strengthFields(strength, claimId) {
  const s = strength.get(claimId);
  return s ? { check: s.check, grounding: s.grounding, strength: s.details } : {};
}

/** @param {{status: string, verdict?: {established: boolean}}[]} results */
export function summarize(results) {
  /** @type {Record<string, number>} */
  const summary = { total: results.length, proved: 0, verified: 0, supported: 0, 'model-holds': 0, weak: 0, asserted: 0, violated: 0, inconclusive: 0, 'not-evaluated': 0, established: 0 };
  for (const r of results) {
    if (r.status in summary) summary[r.status] += 1;
    if (r.verdict?.established) summary.established += 1;
  }
  return summary;
}

/** Split "a,b" into ["a", "b"]; an absent flag gives []. @param {string|undefined} value */
export function listValue(value) {
  if (value === undefined) return [];
  return value.split(',').map((s) => s.trim()).filter((s) => s !== '');
}

/** @param {Model} model @param {string} id @param {string} [kind] @returns {Entity} */
export function requireEntity(model, id, kind) {
  const e = model.entities.get(id);
  if (!e) throw new CliError('entity.unknown', `No entity has id "${id}".`);
  if (kind && e.kind !== kind) throw new CliError('entity.kind', `"${id}" is a ${e.kind}, not a ${kind}.`);
  return e;
}

/** @param {Project} project @returns {Model} */
export function requireModel(project) {
  if (!project.model) {
    throw new CliError('model.unavailable', 'The specification has syntax errors; fix them before running this command.', {
      diagnostics: project.diagnostics.map(serializeDiagnostic),
    });
  }
  return project.model;
}

/** @param {any} ctx @param {number} index @param {string} name */
export function positional(ctx, index, name) {
  const value = ctx.positionals[index];
  if (value === undefined || value === '') throw usage('missing-argument', `Missing argument <${name}>.`);
  return value;
}

/** Parse a --faults value and check every id names a fault. @param {Model} model @param {string|undefined} value @returns {string[]|undefined} */
export function resolveFaults(model, value) {
  if (value === undefined) return undefined;
  const ids = listValue(value);
  for (const id of ids) requireEntity(model, id, 'fault');
  return ids;
}

/** @param {string} text */
export function sha256Hex(text) {
  return createHash('sha256').update(text, 'utf8').digest('hex');
}

// ---------------------------------------------------------------------------
// Project loading and input
// ---------------------------------------------------------------------------

/**
 * The project given inline (--spec <file> and --product <file or directory>...), as absolute paths
 * resolved against the working directory; null when the command was given a registered project.
 * @param {any} ctx @returns {{spec: string, products: string[]}|null}
 */
export function inlineProject(ctx) {
  const { spec, product } = ctx.values;
  if (spec === undefined) {
    if (product !== undefined) throw usage('invalid-argument', '--product needs --spec: it names a product file of the project given inline.');
    return null;
  }
  if (ctx.values.project !== undefined) throw usage('invalid-argument', 'Give --project or --spec, not both: --spec is the project given inline.');
  return { spec: path.resolve(process.cwd(), spec), products: (product ?? []).map((/** @type {string} */ p) => path.resolve(process.cwd(), p)) };
}

/**
 * A reader of recorded trace files under `dir`: the text, or null when the file does not exist.
 * @param {string} dir @returns {(file: string) => string|null}
 */
export function fileReader(dir) {
  return (file) => {
    try { return fs.readFileSync(path.resolve(dir, file), 'utf8'); } catch (e) {
      if (/** @type {any} */ (e)?.code === 'ENOENT') return null;
      throw e;
    }
  };
}

/**
 * Read the project's files and build a Project from them.
 * @param {any} ctx
 */
export async function loadProject(ctx) {
  const ws = createWorkspace(ctx.specs);
  const inline = inlineProject(ctx);
  let data;
  try {
    data = inline ? await ws.readInline(inline.spec, inline.products) : await ws.read(ctx.projectName);
  } catch (err) {
    if (err instanceof WorkspaceError && err.code === 'not-found') {
      throw new CliError('project.not-found', inline ? err.message : `Project "${ctx.projectName}" was not found in ${ctx.specs}.`);
    }
    throw err;
  }
  setLocator(data.spec.locate);
  // Recorded trace files a specification names are relative to the specification file's directory.
  setTraceReader(fileReader(path.dirname(inline ? inline.spec : ws.specFile(ctx.projectName))));
  // A fidelity claim ties a recording to the build of the Lean core it measured (docs/fidelity.md).
  setBuildProvider(leanBuild);
  const project = new Project({
    name: ctx.projectName,
    specText: data.spec.text,
    layoutText: data.layout?.text ?? null,
    layers: data.layers.map((/** @type {any} */ l) => ({ file: l.file, text: l.text, platform: l.platform })),
    extracted: data.extracted ?? null,
    observed: data.observed ?? null,
  });
  // Concordance results named by project.jsonc become derived evidence in the recorded results
  // handed to claim evaluation; their diagnostics are reported by validate.
  const applied = applyConcordance(project.model, data.recorded, data.concordance);
  data.recorded = applied.recorded;
  data.concordanceDiagnostics = applied.diagnostics;
  // The mutation record is read with the recorded results so every claim evaluation sees it; never written back.
  if (data.mutation && typeof data.mutation === 'object') data.recorded = { ...(data.recorded ?? {}), mutation: data.mutation };
  return { ws, data, project };
}

/**
 * The realisation roots project.jsonc declares (none for most projects).
 * @param {any} ws @param {any} ctx
 * @returns {import('../tools/realisation-roots.js').RealisationRoot[]}
 */
export function loadRoots(ws, ctx) {
  try {
    return resolveRoots(ws.projectConfig(ctx.projectName));
  } catch (err) {
    if (err instanceof RootsError) throw new CliError(err.code, `${ctx.projectName}/project.jsonc: ${err.message}`);
    throw err;
  }
}

/** The cargo test record a project reads (project.jsonc `cargo`). @param {any} ws @param {any} ctx */
export function loadCargo(ws, ctx) {
  try {
    return resolveCargo(ws.projectConfig(ctx.projectName), ctx.repoRoot);
  } catch (err) {
    throw new CliError('cargo.invalid', `${ctx.projectName}/project.jsonc: ${/** @type {Error} */ (err).message}`);
  }
}

/** Text of stdin when it is piped, '' when nothing is piped. */
export async function readStdin(ctx) {
  if (typeof ctx.stdin === 'string') return ctx.stdin;
  if (process.stdin.isTTY) return '';
  const chunks = [];
  for await (const chunk of process.stdin) chunks.push(chunk);
  return Buffer.concat(chunks).toString('utf8');
}

/**
 * The operations to apply: from --file, from --ops, or from stdin.
 * @param {any} ctx
 * @returns {Promise<any[]>}
 */
export async function readOperations(ctx) {
  const { file, ops } = ctx.values;
  if (file !== undefined && ops !== undefined) throw usage('invalid-argument', 'Give --file or --ops, not both.');
  let text;
  if (file !== undefined) {
    try {
      text = fs.readFileSync(path.resolve(process.cwd(), file), 'utf8');
    } catch {
      throw usage('invalid-argument', `Cannot read operations file "${file}".`);
    }
  } else if (ops !== undefined) {
    text = ops;
  } else {
    text = await readStdin(ctx);
    if (!text.trim()) throw usage('missing-argument', 'Give operations with --file, --ops, or on stdin.');
  }
  let parsed;
  try {
    parsed = JSON.parse(text);
  } catch (err) {
    throw usage('invalid-argument', `Operations are not valid JSON: ${/** @type {Error} */ (err).message}`);
  }
  const list = Array.isArray(parsed) ? parsed : [parsed];
  if (!list.every((o) => o !== null && typeof o === 'object' && !Array.isArray(o))) {
    throw usage('invalid-argument', 'Each operation must be a JSON object with a "type" field.');
  }
  return list;
}

/**
 * Write the files a committed transaction changed, each with the base hash read at the start.
 * @param {any} ctx @param {any} ws @param {any} data @param {Project} project
 * @param {string} initialSpec @param {string} initialLayout @param {{label: string, origin: string}} meta
 */
export async function writeProjectFiles(ctx, ws, data, project, initialSpec, initialLayout, meta) {
  /** @type {('spec'|'layout')[]} */
  const written = [];
  /** @type {string[]} */
  const journalWarnings = [];
  if (project.specText !== initialSpec) {
    const w = await ws.write(ctx.projectName, 'spec', project.specText, data.spec.hash, meta);
    if (!w.ok) throw new CliError('write.conflict', 'spec.jsonc changed on disk since it was read; nothing was written.');
    written.push('spec');
    if (w.journal && !w.journal.written) journalWarnings.push(`spec: ${w.journal.message}`);
  }
  if (project.layoutText !== initialLayout) {
    const w = await ws.write(ctx.projectName, 'layout', project.layoutText, data.layout?.hash ?? null, meta);
    if (!w.ok) {
      const note = written.length ? ' The specification was already written; the layout was not.' : ' Nothing was written.';
      throw new CliError('write.conflict', `layout.jsonc changed on disk since it was read.${note}`);
    }
    written.push('layout');
    if (w.journal && !w.journal.written) journalWarnings.push(`layout: ${w.journal.message}`);
  }
  return { written, journalWarnings };
}

/**
 * The model with the integrity rules of `--rules <file>` (a JSON array of integrityRule entities)
 * added in memory, so that rules can be tried on a specification without editing it. The ratchet
 * is not applied: the point is to see what a rule finds.
 * @param {any} ctx @param {Project} project
 * @returns {Model}
 */
export function modelWithRules(ctx, project) {
  const model = requireModel(project);
  const file = ctx.values.rules;
  if (file === undefined) return model;
  let rules;
  try {
    rules = JSON.parse(fs.readFileSync(path.resolve(process.cwd(), file), 'utf8'));
  } catch (err) {
    throw usage('invalid-argument', `Cannot read rules file "${file}": ${/** @type {Error} */ (err).message}`);
  }
  if (!Array.isArray(rules) || !rules.every((r) => r && typeof r === 'object' && !Array.isArray(r))) throw usage('invalid-argument', 'The rules file must be a JSON array of integrityRule entities.');
  const tx = new Tx(project.specText, project.layoutText, project.baseModel ?? model);
  try {
    for (const data of rules) OPERATIONS.CreateEntity.apply(tx, { type: 'CreateEntity', kind: 'integrityRule', data });
  } catch (err) {
    if (err instanceof OpError) throw new CliError(err.code, err.message, { diagnostics: err.diagnostics.map(serializeDiagnostic) });
    throw err;
  }
  const a = project.layers.length ? analyzeLayers(tx.specText, project.layers) : analyzeSpec(tx.specText);
  if (!a.model || a.errorCount) throw new CliError('validation.failed', 'The specification with these rules has validation errors.', { diagnostics: a.diagnostics.filter((d) => d.severity === 'error').map(serializeDiagnostic) });
  return a.model;
}

/** Integrity rule ids: the one named, or all. @param {any} ctx @param {Model} model */
export function selectRules(ctx, model) {
  const id = ctx.positionals[0];
  const all = (model.byKind.integrityRule ?? []).map((r) => r.id);
  if (id === undefined) return all;
  requireEntity(model, id, 'integrityRule');
  return [id];
}

/**
 * Run a scenario to completion, mapping engine failures to a command error.
 * @param {Model} model @param {string} scenarioId @param {string[]|undefined} faults
 */
export function runTrace(model, scenarioId, faults) {
  try {
    return runScenario(model, scenarioId, faults === undefined ? {} : { faults });
  } catch (err) {
    throw new CliError('simulate.failed', /** @type {Error} */ (err).message);
  }
}

/**
 * @typedef {{usage: string, summary: string, options?: Record<string, any>, run: (ctx: any) => Promise<{result: any, semanticHash?: string, project?: string}>}} CommandDef
 */

/**
 * Apply a list of operations as one transaction of the loaded project and write the changed files (the whole of `apply`,
 * shared with `accept-decomposition`, which builds its operations from a candidate). A dry run writes nothing.
 * @param {any} ctx @param {any[]} list
 * @param {{label?: string, loaded?: Awaited<ReturnType<typeof loadProject>>}} [extra] a project already loaded for this command
 */
export async function applyOperationList(ctx, list, extra = {}) {
  const { ws, data, project } = extra.loaded ?? await loadProject(ctx);
  const initialSpec = project.specText;
  const initialLayout = project.layoutText;
  const hashBefore = project.semanticHash;
  const label = extra.label ?? ctx.values.label;
  const tx = project.apply(list, { label, origin: 'cli', expectHash: ctx.values['expect-hash'] });
  if (!tx.ok) {
    throw new CliError(tx.code ?? 'apply.failed', tx.message ?? 'The transaction was rejected.', {
      diagnostics: tx.diagnostics.map(serializeDiagnostic),
    });
  }

  const dryRun = ctx.values['dry-run'] === true;
  const { written, journalWarnings } = dryRun
    ? { written: /** @type {('spec'|'layout')[]} */ ([]), journalWarnings: /** @type {string[]} */ ([]) }
    : await writeProjectFiles(ctx, ws, data, project, initialSpec, initialLayout, { label: label ?? list.map((o) => o.type).join(', '), origin: 'cli' });

  const result = {
    revision: project.revision,
    semanticHashBefore: hashBefore,
    semanticHashAfter: project.semanticHash,
    semanticChanged: tx.semanticChanged,
    affected: tx.affected,
    ...(tx.reports ? { reports: tx.reports } : {}),
    written,
    dryRun,
    ...(journalWarnings.length ? { journalWarnings } : {}),
  };
  return { result, semanticHash: dryRun ? hashBefore : project.semanticHash };
}

/**
 * A positive whole-number option, or `fallback` when it is absent.
 * @param {any} value @param {string} flag the option as written, e.g. "--bound" @param {number} [fallback]
 * @returns {number|undefined}
 */
export function positiveInt(value, flag, fallback) {
  if (value === undefined) return fallback;
  const n = Number(value);
  if (!Number.isInteger(n) || n < 1) throw usage('invalid-argument', `${flag} must be a positive integer.`);
  return n;
}
