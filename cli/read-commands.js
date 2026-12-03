// Targeted reads of a specification: get, find and refs. They answer from the semantic model
// (src/core/query.js, model.refs) with source locations, so an agent never has to open
// the specification text. Registered into the command table by cli/commands.js.

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Ref} Ref */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { locate } from './locations.js';
import { entityLabel } from '../src/core/query.js';
import { realityParameters, uncalibratedParameters } from '../src/core/parameter-sources.js';
import { CliError, INLINE_OPTIONS, usage, listValue, requireEntity, requireModel, loadProject, positiveInt } from './context.js';
import { identityTable, identityReport, resolveElement } from '../src/core/identity.js';
import { memberReferenceEdits, mentionsOf } from '../src/core/rename.js';
import { unliftedBacklog } from '../src/core/unlifted.js';
import { checkLedger, driftOf, contentHash } from '../src/core/ledger.js';
import { replay, schemaOf, diffSchemas } from '../src/core/revisions.js';

export const DEFAULT_FIND_LIMIT = 100;

/**
 * Dotted property path of a reference, relative to the entity that holds it.
 * @param {Model} model @param {Ref} ref
 */
function relativePath(model, ref) {
  const from = model.entities.get(ref.from);
  return ref.path.slice(from ? from.path.length : 0).map(String).join('.');
}

/** @param {any} value @param {string} dotted */
export function valueAt(value, dotted) {
  let cur = value;
  for (const part of dotted.split('.')) {
    if (cur === null || typeof cur !== 'object' || !Object.hasOwn(cur, part)) return undefined;
    cur = cur[part];
  }
  return cur;
}

/**
 * Whether a value, or any element of an array value, prints as `expected`.
 * @param {any} value @param {string} expected
 * @returns {boolean}
 */
function valueMatches(value, expected) {
  if (Array.isArray(value)) return value.some((v) => valueMatches(v, expected));
  if (value === undefined || value === null || typeof value === 'object') return false;
  return String(value) === expected;
}

/**
 * Every string inside a value.
 * @param {any} value @param {string[]} [out]
 * @returns {string[]}
 */
function textsOf(value, out = []) {
  if (typeof value === 'string') out.push(value);
  else if (Array.isArray(value)) for (const v of value) textsOf(v, out);
  else if (value && typeof value === 'object') for (const v of Object.values(value)) textsOf(v, out);
  return out;
}

/**
 * Where an entity is declared.
 * @param {Entity} e @param {string|undefined} specFile
 */
function sourceOf(e, specFile) {
  const at = locate(e.loc, specFile);
  return { ...(at.file !== undefined ? { file: at.file } : {}), line: at.line, column: at.column };
}

/** Where a reference is written: the line, and for a specification kept as parts, the part file. @param {any} loc */
function lineOf(loc) {
  const at = locate(loc);
  return { ...(at.file !== undefined && loc?.file === undefined ? { file: at.file } : {}), line: at.line };
}

/**
 * The entity a JSON path is inside and the dotted path relative to it.
 * @param {Model} model @param {(string|number)[]} path
 */
function entityPath(model, path) {
  /** @type {Entity|null} */
  let best = null;
  for (const e of model.entities.values()) {
    if (e.path.length <= path.length && e.path.every((p, i) => p === path[i]) && (!best || e.path.length > best.path.length)) best = e;
  }
  return { from: best?.id ?? null, path: path.slice(best ? best.path.length : 0).map(String).join('.') };
}

/** @param {Model} model @param {string} id */
export function outboundOf(model, id) {
  return model.refs.filter((r) => r.from === id).map((r) => ({ path: relativePath(model, r), target: r.target, ...lineOf(r.loc) }));
}

/** @param {Model} model @param {string} id */
export function inboundOf(model, id) {
  return model.refs.filter((r) => r.target === id).map((r) => ({ from: r.from, path: relativePath(model, r), ...lineOf(r.loc) }));
}

/** @param {Entity} e @param {Model} model @param {string|undefined} specFile */
const full = (e, model, specFile) => ({
  id: e.id,
  kind: e.kind,
  owner: e.owner ?? null,
  label: entityLabel(e),
  source: sourceOf(e, specFile),
  data: e.data,
  refersTo: outboundOf(model, e.id),
  referencedBy: inboundOf(model, e.id),
});

/** @type {Record<string, any>} */
export const READ_COMMANDS = {
  get: {
    usage: 'get <id> [<id> ...]',
    summary: 'Targeted read: the named entities with their declaration, owner, source file and line, and resolved references both ways.',
    options: { ...INLINE_OPTIONS },
    run: async (/** @type {any} */ ctx) => {
      const { project, data } = await loadProject(ctx);
      const model = requireModel(project);
      if (ctx.positionals.length === 0) throw usage('missing-argument', 'Missing argument <id>.');
      const result = ctx.positionals.map((/** @type {string} */ id) => full(requireEntity(model, id), model, data?.spec?.path));
      return { result, semanticHash: project.semanticHash };
    },
  },

  find: {
    usage: 'find [--kind K] [--where prop=value]... [--refers-to ID] [--referenced-by ID] [--text "..."] [--fields a,b] [--limit N]',
    summary: 'Targeted search: entities matching every filter, with only the requested data fields (default: id, kind, label, source).',
    options: {
      kind: { type: 'string' },
      where: { type: 'string', multiple: true },
      'refers-to': { type: 'string' },
      'referenced-by': { type: 'string' },
      text: { type: 'string' },
      fields: { type: 'string' },
      limit: { type: 'string' },
      ...INLINE_OPTIONS,
    },
    run: async (/** @type {any} */ ctx) => {
      const { project, data } = await loadProject(ctx);
      const model = requireModel(project);
      const v = ctx.values;
      if (v.kind !== undefined && !model.meta.entities[v.kind]) throw usage('invalid-argument', `Unknown entity kind "${v.kind}".`);
      const limit = /** @type {number} */ (positiveInt(v.limit, '--limit', DEFAULT_FIND_LIMIT));
      /** @type {{path: string, value: string}[]} */
      const wheres = (v.where ?? []).map((/** @type {string} */ w) => {
        const i = w.indexOf('=');
        if (i <= 0) throw usage('invalid-argument', `--where needs prop=value, got "${w}".`);
        return { path: w.slice(0, i), value: w.slice(i + 1) };
      });
      const fields = listValue(v.fields);
      if (v['refers-to'] !== undefined) requireEntity(model, v['refers-to']);
      if (v['referenced-by'] !== undefined) requireEntity(model, v['referenced-by']);
      const referrers = v['refers-to'] === undefined ? null : new Set(model.refs.filter((r) => r.target === v['refers-to']).map((r) => r.from));
      const referenced = v['referenced-by'] === undefined ? null : new Set(model.refs.filter((r) => r.from === v['referenced-by']).map((r) => r.target));
      const needle = v.text === undefined ? null : String(v.text).toLowerCase();

      /** @type {Entity[]} */
      const matches = [];
      for (const e of model.entities.values()) {
        if (v.kind !== undefined && e.kind !== v.kind) continue;
        if (referrers && !referrers.has(e.id)) continue;
        if (referenced && !referenced.has(e.id)) continue;
        if (!wheres.every((w) => valueMatches(valueAt(e.data, w.path), w.value))) continue;
        if (needle !== null && !textsOf(e.data).some((t) => t.toLowerCase().includes(needle))) continue;
        matches.push(e);
      }
      const entities = matches.slice(0, limit).map((e) => {
        /** @type {Record<string, any>} */
        const out = { id: e.id, kind: e.kind, label: entityLabel(e), source: sourceOf(e, data?.spec?.path) };
        if (fields.length) {
          /** @type {Record<string, any>} */
          const picked = {};
          for (const f of fields) picked[f] = valueAt(e.data, f) ?? null;
          out.fields = picked;
        }
        return out;
      });
      return {
        result: { total: matches.length, returned: entities.length, truncated: matches.length > entities.length, entities },
        semanticHash: project.semanticHash,
      };
    },
  },

  refs: {
    usage: 'refs <id | uid | entity/member>',
    summary: 'References of one element by identity. For an entity: its uid, and outbound (property path to target) and inbound (source and path) references as model.refs holds them, each with the other side\'s uid. For a member (a uid or a site such as order/fields/total): its uid and the references a rename of it rewrites, with the texts that only mention it.',
    options: { ...INLINE_OPTIONS },
    run: async (/** @type {any} */ ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = ctx.positionals[0];
      if (id === undefined || id === '') throw usage('missing-argument', 'Missing argument <id>.');
      const el = model.entities.has(id) ? identityTable(model).bySite.get(id) : resolveElement(model, id);
      if (!el) { requireEntity(model, id); return { result: { id, outbound: outboundOf(model, id), inbound: inboundOf(model, id) }, semanticHash: project.semanticHash }; }
      const identity = { uid: el.uid, site: el.site, recorded: el.recorded !== null };
      if (el.member === null) {
        const uidOf = (/** @type {string} */ x) => identityTable(model).bySite.get(x)?.uid ?? null;
        const outbound = outboundOf(model, el.entity).map((r) => ({ ...r, targetUid: uidOf(r.target) }));
        const inbound = inboundOf(model, el.entity).map((r) => ({ ...r, fromUid: uidOf(r.from) }));
        return { result: { id: el.entity, identity, outbound, inbound }, semanticHash: project.semanticHash };
      }
      const edits = memberReferenceEdits(model, el, el.name);
      const inbound = edits.map((e) => ({ ...entityPath(model, e.path), ...(e.key !== undefined ? { asKey: true } : {}) }));
      const mentions = mentionsOf(model, el, edits).map((m) => ({ ...entityPath(model, m.path), text: m.text }));
      return { result: { id: el.site, identity, inbound, mentions }, semanticHash: project.semanticHash };
    },
  },

  identities: {
    usage: 'identities [--under <entity or site>] [--recorded]',
    summary: 'Every element with its uid, where it is now, its kind, and its spellings in each form and target: the table a generator or an importer reads. --under keeps an entity (or member) and what it holds; --recorded keeps the elements whose identity is recorded.',
    options: { under: { type: 'string' }, recorded: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (/** @type {any} */ ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const under = ctx.values.under;
      const rows = identityReport(model).filter((r) => (under === undefined || r.site === under || r.site.startsWith(under + '/')) && (ctx.values.recorded !== true || r.recorded));
      return { result: { total: rows.length, elements: rows }, semanticHash: project.semanticHash };
    },
  },

  unlifted: {
    usage: 'unlifted',
    summary: 'The lifting backlog: every unlifted marker (code an importer could not lift, anchored outside the specification) grouped by kind, then reason, with counts, and the raw code texts still held in slots that accept a marker. Changes nothing.',
    options: { ...INLINE_OPTIONS },
    run: async (/** @type {any} */ ctx) => {
      const { project } = await loadProject(ctx);
      return { result: unliftedBacklog(requireModel(project)), semanticHash: project.semanticHash };
    },
  },

  revisions: {
    usage: 'revisions',
    summary: 'Replays the recorded revisions from the empty schema: each step with the element it touches (its site now, when it still exists) and its effect on stored data (additive, destructive, needs-backfill, rename or none), the steps that do not apply, and whether the last revision ends at the current schema. Changes nothing.',
    options: { ...INLINE_OPTIONS },
    run: async (/** @type {any} */ ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const r = replay(model);
      const t = identityTable(model);
      const pending = r.problems.length ? null : diffSchemas(r.schema, schemaOf(model));
      const revisions = (model.byKind.revision ?? []).map((rev) => ({
        id: rev.id,
        steps: r.effects.filter((x) => x.revision === rev.id).map((x) => ({ step: x.step, op: x.op, element: x.element, site: t.byUid.get(x.element)?.[0]?.site ?? null, effect: x.effect })),
      }));
      return {
        result: {
          revisions,
          problems: r.problems.map((p) => ({ revision: p.revision.id, step: p.step, reason: p.reason })),
          current: pending !== null && pending.length === 0,
          ...(pending && pending.length ? { unrecorded: pending } : {}),
        },
        semanticHash: project.semanticHash,
      };
    },
  },

  drift: {
    usage: 'drift [--ledger <file>] [--root <dir>] [--scan <dir,...>]',
    summary: 'Checks the realisation ledger (default specs/<project>/ledger.json) against the specification and a working tree (default the current directory): every path claimed once by a producer that resolves, every hand file listed, and each listed file, hand file and unlifted anchor still present with its recorded hash. --scan lists files under those directories that no entry claims. Fails only on an error; drift is a warning.',
    options: { ledger: { type: 'string' }, root: { type: 'string' }, scan: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (/** @type {any} */ ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const file = ctx.values.ledger ?? path.join(ctx.specs, ctx.projectName, 'ledger.json');
      let doc;
      try { doc = JSON.parse(fs.readFileSync(file, 'utf8')); } catch (err) {
        throw new CliError('drift.ledger', `Cannot read the ledger ${file}: ${/** @type {Error} */ (err).message}`);
      }
      const root = path.resolve(ctx.values.root ?? process.cwd());
      const hashOf = (/** @type {string} */ p) => {
        try { return contentHash(fs.readFileSync(path.join(root, p), 'utf8'), (t) => crypto.createHash('sha256').update(t).digest('hex')); } catch { return null; }
      };
      /** @type {string[]|undefined} */
      let files;
      if (typeof ctx.values.scan === 'string') {
        files = [];
        /** @param {string} dir */
        const walk = (dir) => {
          for (const d of fs.readdirSync(path.join(root, dir), { withFileTypes: true })) {
            const rel = dir ? `${dir}/${d.name}` : d.name;
            if (d.isDirectory()) walk(rel);
            else /** @type {string[]} */ (files).push(rel);
          }
        };
        for (const d of listValue(ctx.values.scan)) walk(d.replace(/\\/g, '/').replace(/\/$/, ''));
      }
      const { entries, findings } = checkLedger(model, doc);
      findings.push(...driftOf(model, entries, { hashOf, list: files }));
      const errors = findings.filter((f) => f.severity === 'error').length;
      const result = { ledger: path.relative(process.cwd(), file).replace(/\\/g, '/'), entries: entries.length, findings, errors, warnings: findings.length - errors };
      if (errors) throw new CliError('drift.ledger-invalid', `The ledger has ${errors} error(s).`, { result });
      return { result, semanticHash: project.semanticHash };
    },
  },

  parameters: {
    usage: 'parameters [--unsourced] [--uncalibrated]',
    summary: 'The reality parameters of the specification (resource capacities, workloads, links, service demands, delays and timers, contract timeouts, failure rates) per entity, each with its source kind (requirement, measurement, assumed, to-be-measured, citation) or none, and the metric-bound claims that read an assumed or to-be-measured one with no calibratedBy. --unsourced keeps only the parameters without a source, --uncalibrated only the uncalibrated ones. The same lists are the validation gaps gap.parameter-unsourced and gap.parameter-uncalibrated. Changes nothing.',
    options: { unsourced: { type: 'boolean' }, uncalibrated: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (/** @type {any} */ ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const params = realityParameters(model);
      const readers = new Map(uncalibratedParameters(model, params).map((u) => [u.parameter, u.claims]));
      const kept = params.filter((p) => (ctx.values.unsourced !== true || !p.source) && (ctx.values.uncalibrated !== true || readers.has(p)));
      /** @type {Map<string, any>} */
      const byEntity = new Map();
      for (const p of kept) {
        if (!byEntity.has(p.entity)) byEntity.set(p.entity, { id: p.entity, kind: p.entityKind, parameters: [] });
        byEntity.get(p.entity).parameters.push({ kind: p.kind, field: p.field, value: p.value, source: p.source, ...(readers.has(p) ? { uncalibratedFor: readers.get(p) } : {}) });
      }
      const count = (/** @type {(p: any) => boolean} */ f) => params.filter(f).length;
      return {
        result: {
          total: params.length,
          unsourced: count((p) => !p.source),
          assumed: count((p) => p.source?.kind === 'assumed' || p.source?.kind === 'to-be-measured'),
          uncalibrated: readers.size,
          entities: [...byEntity.values()],
        },
        semanticHash: project.semanticHash,
      };
    },
  },
};
