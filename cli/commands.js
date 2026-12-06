// The command registry and dispatcher of the agent-facing CLI. The commands live in the cli/*-commands.js
// modules; each returns a plain result object, which runCommand wraps in the JSON envelope printed by
// cli/exegra.js.
//
// Every mutation goes through Project.apply with the operations in OPERATIONS,
// the same pipeline the UI uses. Nothing here edits specification text.
//
// Envelope:
//   success: { ok: true, command, project, semanticHash?, result }
//   failure: { ok: false, command, project, error: {code, message}, diagnostics, result? }
// `semanticHash` is present when the command read a project. `result` is present
// on a failure only for validate and verify, which report findings even when they fail.

import fs from 'node:fs';
import path from 'node:path';
import { parseArgs } from 'node:util';
import { createWorkspace, WorkspaceError, isValidProjectName, PROJECT_FILE } from '../tools/workspace.js';
import { OPERATIONS } from '../src/core/operations.js';
import { childrenOf, ancestorsOf, inboundRefs, relationshipsOf, dependencies, contractsOf, hierarchyOf, knowledgeOf } from '../src/core/query.js';
import { evidenceRefDiagnostics } from '../tools/test-names.js';
import { REPO_ROOT, DEFAULT_SPECS, DEFAULT_PROJECT, CliError, usage, GLOBAL_OPTIONS, INLINE_OPTIONS, serializeDiagnostic, entityJson, viaOf, countSeverities, listValue, requireEntity, requireModel, positional, loadProject, readOperations, applyOperationList } from './context.js';
import { VERIFY_COMMANDS } from './verify.js';
import { CLAIM_COMMANDS } from './claim-commands.js';
import { CHANGE_COMMANDS } from './change-commands.js';
import { SIM_COMMANDS } from './sim-commands.js';
import { MODEL_COMMANDS } from './model-commands.js';
import { READ_COMMANDS } from './read-commands.js';
import { COMPOSITION_COMMANDS } from './composition-commands.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Diagnostic} Diagnostic */
/** @typedef {import('./context.js').CommandDef} CommandDef */

export { CliError, serializeDiagnostic, REPO_ROOT, DEFAULT_SPECS, DEFAULT_PROJECT } from './context.js';
export { parseTestCounts, countPassingTests, mergeRecordedResults, countPassedBrowserTests, coveredFiles, tapTests } from './verify.js';

/**
 * project add / remove / list: the link a project is registered by, specs/<name>/project.jsonc
 * ({"spec": "<path relative to the project directory>", "products": [...]}).
 * @param {any} ctx
 */
async function runProjectCommand(ctx) {
  const verb = ctx.positionals[0];
  if (verb !== 'add' && verb !== 'remove' && verb !== 'list') throw usage('missing-argument', 'Give project add <name> --spec <file>, project remove <name> or project list.');
  const ws = createWorkspace(ctx.specs);
  if (verb === 'list') {
    if (ctx.positionals.length > 1 || ctx.values.spec !== undefined || ctx.values.product !== undefined || ctx.values.force) throw usage('invalid-argument', 'project list takes no argument.');
    const out = [];
    for (const p of await ws.listProjects()) {
      const config = ws.projectConfig(p.name);
      out.push({ name: p.name, title: p.title, spec: ws.specLocation(p.name), products: Array.isArray(config?.value.products) ? config.value.products : [] });
    }
    return { result: out };
  }
  const name = positional(ctx, 1, 'name');
  if (ctx.positionals.length > 2) throw usage('invalid-argument', `Unexpected argument "${ctx.positionals[2]}".`);
  if (!isValidProjectName(name)) throw new CliError('name.invalid', `"${name}" is not a valid project name: use lower-case letters, digits, "-" and "_", starting with a letter or digit, at most 64 characters.`);
  const dir = path.join(ctx.specs, name);
  const file = path.join(dir, PROJECT_FILE);
  if (verb === 'remove') {
    if (ctx.values.spec !== undefined || ctx.values.product !== undefined || ctx.values.force) throw usage('invalid-argument', 'project remove takes only the name.');
    if (!fs.existsSync(file)) {
      throw new CliError('project.not-found', fs.existsSync(path.join(dir, 'spec.jsonc'))
        ? `Project "${name}" keeps its specification in ${dir} and is not a registered link; remove it by hand.`
        : `Project "${name}" is not registered in ${ctx.specs}.`);
    }
    fs.rmSync(file);
    // The directory goes with the link only when nothing else (a layout, recorded results, a history) lives in it.
    let removedDirectory = false;
    if (fs.readdirSync(dir).length === 0) { fs.rmdirSync(dir); removedDirectory = true; }
    return { project: name, result: { name, removed: true, removedDirectory } };
  }
  const { spec, product, force } = ctx.values;
  if (spec === undefined) throw usage('missing-argument', 'project add needs --spec <file>.');
  if (fs.existsSync(path.join(dir, 'spec.jsonc'))) throw new CliError('project.exists', `Project "${name}" keeps its own specification (${path.join(dir, 'spec.jsonc')}); a registration would be refused beside it. Choose another name.`);
  const replaced = fs.existsSync(file);
  if (replaced && !force) throw new CliError('project.exists', `Project "${name}" is already registered (${file}); give --force to replace it.`);
  const specAbs = path.resolve(process.cwd(), spec);
  const productsAbs = (product ?? []).map((/** @type {string} */ p) => path.resolve(process.cwd(), p));
  if (!specAbs.endsWith('.jsonc')) throw new CliError('project.invalid', `The specification ${specAbs} must be a .jsonc file.`);
  // Refuse a spec or product that cannot be read before writing anything.
  await ws.readInline(specAbs, productsAbs);
  const rel = (/** @type {string} */ target) => {
    const r = path.relative(dir, target);
    if (path.isAbsolute(r)) throw new CliError('project.invalid', `${target} cannot be written relative to ${dir} (another drive); keep the specs directory and the specification on one drive.`);
    return r.split(path.sep).join('/');
  };
  const link = { spec: rel(specAbs), ...(productsAbs.length ? { products: productsAbs.map(rel) } : {}) };
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(file, `${JSON.stringify(link, null, 2)}\n`, 'utf8');
  return { project: name, result: { name, file, ...link, replaced } };
}

// ---------------------------------------------------------------------------
// Command table
// ---------------------------------------------------------------------------


/** @type {Record<string, CommandDef>} */
export const COMMANDS = {
  projects: {
    usage: 'projects',
    summary: 'List the projects in the specs directory.',
    run: async (ctx) => {
      const list = await createWorkspace(ctx.specs).listProjects();
      return { result: list.map((p) => ({ name: p.name, title: p.title })) };
    },
  },

  project: {
    usage: 'project add <name> --spec <file> [--product <file or directory>]... [--force] | project remove <name> | project list',
    summary: 'Register a spec file (and product files) as project <name> under specs/, remove such a registration, or list the projects with where their specification is.',
    options: { spec: { type: 'string' }, product: { type: 'string', multiple: true }, force: { type: 'boolean' } },
    run: async (ctx) => runProjectCommand(ctx),
  },

  validate: {
    usage: 'validate',
    summary: 'Validate the project. ok is true only when there are no errors.',
    options: { ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { data, project } = await loadProject(ctx);
      // What needs the file system: a test reference must name a test its file declares (tools/test-names.js).
      const diagnostics = [...project.diagnostics, ...(project.model ? evidenceRefDiagnostics(project.model, ctx.repoRoot) : [])];
      const counts = countSeverities(diagnostics);
      /** @type {Record<string, any>} */
      const result = { ...counts, diagnostics: diagnostics.map(serializeDiagnostic), concordance: data.concordanceDiagnostics };
      // A layered project (product files in project.jsonc): semanticHash stays the platform's alone, the
      // combined model's hash is layeredHash, and each product file is listed with what it declares.
      if (project.layers.length) {
        result.layeredHash = project.layeredHash;
        result.products = project.layerSummary;
      }
      // Imported model libraries (docs/model-libraries.md): each with its file, version and what it declares.
      if (project.librarySummary.length) result.libraries = project.librarySummary;
      if (counts.errors > 0) {
        throw new CliError('validation.failed', `${counts.errors} validation error(s).`, { diagnostics: result.diagnostics, result });
      }
      return { result, semanticHash: project.semanticHash };
    },
  },

  list: {
    usage: 'list [--kind <kind>] [--owner <id>]',
    summary: 'List entities in declaration order (without data).',
    options: { kind: { type: 'string' }, owner: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const { kind, owner } = ctx.values;
      if (kind !== undefined && !model.meta.entities[kind]) throw usage('invalid-argument', `Unknown entity kind "${kind}".`);
      const result = [];
      for (const e of model.entities.values()) {
        if (kind !== undefined && e.kind !== kind) continue;
        if (owner !== undefined && e.owner !== owner) continue;
        result.push(entityJson(e, false));
      }
      return { result, semanticHash: project.semanticHash };
    },
  },

  show: {
    usage: 'show <id>',
    summary: 'One entity with its data, owned entities and inbound references; components add relationships, children and ancestors; components and the system add their members in the logical hierarchy (module elements included) and their knowledge status.',
    options: { ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const e = requireEntity(model, positional(ctx, 0, 'id'));
      /** @type {Record<string, any>} */
      const result = {
        ...entityJson(e, true),
        ownedEntities: [...model.entities.values()].filter((x) => x.owner === e.id).map((x) => x.id),
        referencedBy: inboundRefs(model, e.id).map((r) => ({ from: r.from, via: viaOf(model, r) })),
      };
      if (e.kind === 'component') {
        result.relationships = relationshipsOf(model, e.id).map((r) => ({
          id: r.relationship.id,
          kind: r.relationship.data.kind,
          direction: r.direction,
          other: r.other?.id ?? null,
        }));
        result.children = childrenOf(model, e.id).map((c) => c.id);
        result.ancestors = ancestorsOf(model, e.id);
      }
      if (e.kind === 'component' || e.kind === 'system') {
        // The element's place in the logical hierarchy, module elements included, and what is known of its inside.
        result.members = /** @type {any} */ (hierarchyOf(model, 'logical')).children.get(e.id) ?? [];
        result.knowledge = knowledgeOf(model, e.id);
      }
      return { result, semanticHash: project.semanticHash };
    },
  },

  deps: {
    usage: 'deps <id> [--direction out|in] [--transitive] [--kinds a,b]',
    summary: 'Dependencies of a component. Default: what it depends on, direct only.',
    options: { direction: { type: 'string' }, transitive: { type: 'boolean' }, kinds: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = positional(ctx, 0, 'id');
      requireEntity(model, id, 'component');
      const direction = ctx.values.direction ?? 'out';
      if (direction !== 'out' && direction !== 'in') throw usage('invalid-argument', '--direction must be "out" or "in".');
      const kinds = listValue(ctx.values.kinds);
      const result = dependencies(model, id, {
        direction,
        transitive: ctx.values.transitive === true,
        kinds: kinds.length ? kinds : undefined,
      });
      return { result, semanticHash: project.semanticHash };
    },
  },

  contracts: {
    usage: 'contracts [<componentId>]',
    summary: 'All contracts, or the contracts bound to one component through its ports and relationships.',
    options: { ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = ctx.positionals[0];
      if (id === undefined) {
        return { result: { contracts: (model.byKind.contract ?? []).map((c) => entityJson(c, true)) }, semanticHash: project.semanticHash };
      }
      requireEntity(model, id, 'component');
      const bindings = contractsOf(model, id).map((b) => ({ contract: b.contract.id, via: b.via, role: b.role }));
      const ids = [...new Set(bindings.map((b) => b.contract))];
      const contracts = ids.map((cid) => entityJson(requireEntity(model, cid), true));
      return { result: { component: id, bindings, contracts }, semanticHash: project.semanticHash };
    },
  },

  ...CLAIM_COMMANDS,

  ops: {
    usage: 'ops',
    summary: 'The operation protocol: every operation with its parameters, preconditions, effects and persistence.',
    run: async () => ({
      result: {
        operations: Object.entries(OPERATIONS).map(([type, def]) => ({
          type,
          doc: def.doc,
          params: def.params,
          preconditions: def.preconditions,
          effects: def.effects,
          persistence: def.persistence,
          semantic: def.semantic,
        })),
      },
    }),
  },

  apply: {
    usage: "apply [--file <ops.json> | --ops '<json>'] [--expect-hash <hash>] [--dry-run] [--label <text>]",
    summary: 'Apply one operation or an array atomically through the validated pipeline, then write the changed files.',
    options: {
      file: { type: 'string' },
      ops: { type: 'string' },
      'expect-hash': { type: 'string' },
      'dry-run': { type: 'boolean' },
      label: { type: 'string' },
    },
    run: async (ctx) => applyOperationList(ctx, await readOperations(ctx)),
  },

  ...CHANGE_COMMANDS,
  ...SIM_COMMANDS,
  ...MODEL_COMMANDS,
  ...VERIFY_COMMANDS,

  help: {
    usage: 'help',
    summary: 'List the commands.',
    run: async () => ({
      result: {
        commands: Object.entries(COMMANDS).map(([name, c]) => ({ name, usage: c.usage, summary: c.summary })),
      },
    }),
  },
};

Object.assign(COMMANDS, READ_COMMANDS);
Object.assign(COMMANDS, COMPOSITION_COMMANDS);

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

/**
 * Run one command and return the envelope.
 * @param {string} name command name
 * @param {string[]} [args] tokens after the command name (positionals and --flags)
 * @param {{specs?: string, project?: string, repoRoot?: string, stdin?: string, log?: (message: string) => void}} [options]
 *   Flags given in args take precedence over options; options take precedence over defaults.
 * @returns {Promise<{ok: boolean, command: string, project: string|null, semanticHash?: string, result?: any, error?: {code: string, message: string}, diagnostics?: any[]}>}
 */
export async function runCommand(name, args = [], options = {}) {
  const command = Object.hasOwn(COMMANDS, name) ? COMMANDS[name] : null;
  if (!command) {
    return failure(name, null, 'usage.unknown-command', `Unknown command "${name}". Run "exegra help" for the list.`);
  }

  let parsed;
  try {
    parsed = parseArgs({
      args: [...args],
      options: { ...GLOBAL_OPTIONS, ...(command.options ?? {}) },
      allowPositionals: true,
      strict: true,
    });
  } catch (err) {
    return failure(name, null, 'usage.invalid-argument', /** @type {Error} */ (err).message);
  }

  // A project given inline (--spec) has no name; the project command names the project it works on itself.
  const projectName = name !== 'project' && parsed.values.spec !== undefined ? null : parsed.values.project ?? options.project ?? DEFAULT_PROJECT;
  const ctx = {
    values: parsed.values,
    positionals: parsed.positionals,
    projectName,
    specs: path.resolve(parsed.values.specs ?? options.specs ?? DEFAULT_SPECS),
    repoRoot: options.repoRoot ?? REPO_ROOT,
    stdin: options.stdin,
    log: options.log ?? (() => {}),
  };

  try {
    const out = await command.run(ctx);
    /** @type {any} */
    const envelope = { ok: true, command: name, project: projectName };
    if (out.project !== undefined) envelope.project = out.project;
    if (out.semanticHash !== undefined) envelope.semanticHash = out.semanticHash;
    envelope.result = out.result;
    return envelope;
  } catch (err) {
    if (err instanceof CliError) {
      return failure(name, projectName, err.code, err.message, err.diagnostics, err.result);
    }
    if (err instanceof WorkspaceError) return failure(name, projectName, err.code, err.message);
    return failure(name, projectName, 'internal.error', /** @type {Error} */ (err)?.message ?? String(err));
  }
}

/**
 * @param {string} command @param {string|null} project @param {string} code @param {string} message
 * @param {any[]} [diagnostics] @param {any} [result]
 */
function failure(command, project, code, message, diagnostics = [], result) {
  /** @type {any} */
  const envelope = { ok: false, command, project, error: { code, message }, diagnostics };
  if (result !== undefined) envelope.result = result;
  return envelope;
}

/** Exit code for an envelope: 0 ok, 2 usage error, 1 command failure. @param {{ok: boolean, error?: {code: string}}} envelope */
export function exitCodeOf(envelope) {
  if (envelope.ok) return 0;
  return envelope.error?.code.startsWith('usage.') ? 2 : 1;
}
