// Reading a project's profile directory: spelling schema 1.1 profile documents (docs/spec-ir.md, section 10),
// whose `ext` carries what this plugin reads beyond the schema. The plugin bakes in no project's profile.
//   ext["ts:compressor"]  the sparse-sidecar compressor's tables: {rules, entrySpelling, defaultVia, dead}
//   ext["ts:project"]     {internalPackages, sheets, formatters, sidecar: "full" | "sparse"}
// A mined compressor document on its own ({rules, entrySpelling, defaultVia}) is read as the compressor tables.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

/** The plugin's own default formatter settings (used when a profile names no formatter config). */
export const DEFAULT_BIOME_CONFIG = path.join(path.dirname(fileURLToPath(import.meta.url)), "biome.default.json");

/**
 * @typedef {{
 *   compressor: {rules: any[], entrySpelling: Record<string, any>, defaultVia: Record<string, string>, dead?: string[], formatter?: any},
 *   project: {internalPackages: string[], sheets: Array<{files: string, sheet: string}>, sidecar: 'full'|'sparse'},
 *   formatters: Array<{files?: string, version?: string, config?: string, strip?: string}>,
 *   documents: any[],
 * }} ProfileSet
 */

/** @returns {ProfileSet} */
export function emptyProfile() {
  return {
    compressor: { rules: [], entrySpelling: {}, defaultVia: {} },
    id: 'default@0.0.0',
    project: { internalPackages: [], sheets: [], sidecar: 'full', programRoots: [] },
    formatters: [{ version: '2', config: DEFAULT_BIOME_CONFIG }],
    documents: [],
  };
}

/** The environment variable naming a machine-local settings file, read after the profile directory. */
export const SETTINGS_ENV = 'EXEGRA_TS_PROJECT';

/**
 * Read every JSON document of a profile directory, in name order; later documents add to earlier ones. Then the
 * settings file named by EXEGRA_TS_PROJECT, if set: an object of the `ts:project` form whose fields replace the
 * profile's, for settings a project keeps out of its shared profile (local formatter roots, say).
 */
export function readProfileDir(dir, settingsFile = process.env[SETTINGS_ENV]) {
  const set = emptyProfile();
  let formatters = null;
  if (dir && fs.existsSync(dir)) formatters = readDocuments(dir, set);
  if (settingsFile) {
    const base = path.dirname(path.resolve(settingsFile));
    const proj = JSON.parse(fs.readFileSync(settingsFile, 'utf8'));
    applyProject(set, proj, base, true);
    if (proj.formatters) formatters = proj.formatters.map((s) => ({ ...s, config: resolveIn(base, s.config) ?? DEFAULT_BIOME_CONFIG, ...(s.cwd ? { cwd: path.resolve(base, s.cwd) } : {}) }));
  }
  if (formatters) set.formatters = formatters;
  return set;
}

/** A path relative to `base` when it names a file there; otherwise as given (resolved later against the source root). */
const resolveIn = (base, p) => (p && !path.isAbsolute(p) && fs.existsSync(path.join(base, p)) ? path.join(base, p) : p);

function applyProject(set, proj, base, replace) {
  for (const k of ['internalPackages', 'sheets']) if (proj[k]) set.project[k] = replace ? [...proj[k]] : [...set.project[k], ...proj[k]];
  if (proj.sidecar) set.project.sidecar = proj.sidecar;
  if (proj.typescriptLib !== undefined) set.project.typescriptLib = proj.typescriptLib;
  if (proj.typeRootsFrom !== undefined) set.project.typeRootsFrom = proj.typeRootsFrom;
  if (proj.programRoots) {
    const list = typeof proj.programRoots === 'string'
      ? fs.readFileSync(path.resolve(base, proj.programRoots), 'utf8').split('\n').map((l) => l.trim()).filter((l) => l && !l.startsWith('#'))
      : proj.programRoots;
    set.project.programRoots = replace ? list : [...set.project.programRoots, ...list];
  }
}

function readDocuments(dir, set) {
  let formatters = null;
  for (const f of fs.readdirSync(dir).filter((x) => x.endsWith('.json')).sort()) {
    const doc = JSON.parse(fs.readFileSync(path.join(dir, f), 'utf8'));
    if (doc && typeof doc.profile === 'string') {
      if (!set.documents.length && doc.id) set.id = `${doc.id}@${doc.version ?? '0.0.0'}`;
      set.documents.push(doc);
      const comp = doc.ext?.['ts:compressor'];
      if (comp) mergeCompressor(set.compressor, comp);
      const proj = doc.ext?.['ts:project'] ?? {};
      applyProject(set, proj, dir, false);
      const specs = proj.formatters ?? (doc.formatter?.name === 'biome' ? [{ version: doc.formatter.version, config: doc.formatter.config }] : []);
      if (specs.length) formatters = [...(formatters ?? []), ...specs.map((s) => ({ ...s, config: resolveIn(dir, s.config) ?? DEFAULT_BIOME_CONFIG }))];
    } else if (doc && Array.isArray(doc.rules) && doc.defaultVia) {
      mergeCompressor(set.compressor, doc);
    }
  }
  return formatters;
}

function mergeCompressor(into, c) {
  into.rules.push(...(c.rules ?? []));
  Object.assign(into.entrySpelling, c.entrySpelling ?? {});
  Object.assign(into.defaultVia, c.defaultVia ?? {});
  if (c.dead) into.dead = c.dead;
  if (c.formatter) into.formatter = c.formatter;
}

/** A schema 1.1 profile document holding compressor tables and project settings. */
export function profileDocument({ id, version = '1.0.0', compressor, project, formatter = { name: 'biome', version: '2.4.16' } }) {
  return {
    profile: '1.1.0', id, version, plugin: 'ts', formatter,
    layout: { expanded: 'regenerate' },
    ext: { ...(compressor ? { 'ts:compressor': compressor } : {}), ...(project ? { 'ts:project': project } : {}) },
  };
}
