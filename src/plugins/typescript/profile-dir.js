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
    project: { internalPackages: [], sheets: [], sidecar: 'full' },
    formatters: [{ version: '2', config: DEFAULT_BIOME_CONFIG }],
    documents: [],
  };
}

/** Read every JSON document of a profile directory, in name order; later documents add to earlier ones. */
export function readProfileDir(dir) {
  const set = emptyProfile();
  if (!dir || !fs.existsSync(dir)) return set;
  let formatters = null;
  for (const f of fs.readdirSync(dir).filter((x) => x.endsWith('.json')).sort()) {
    const doc = JSON.parse(fs.readFileSync(path.join(dir, f), 'utf8'));
    const abs = (p) => (p && !path.isAbsolute(p) ? path.join(dir, p) : p);
    if (doc && typeof doc.profile === 'string') {
      set.documents.push(doc);
      const comp = doc.ext?.['ts:compressor'];
      if (comp) mergeCompressor(set.compressor, comp);
      const proj = doc.ext?.['ts:project'] ?? {};
      if (proj.internalPackages) set.project.internalPackages.push(...proj.internalPackages);
      if (proj.sheets) set.project.sheets.push(...proj.sheets);
      if (proj.sidecar) set.project.sidecar = proj.sidecar;
      const specs = proj.formatters ?? (doc.formatter?.name === 'biome' ? [{ version: doc.formatter.version, config: doc.formatter.config }] : []);
      if (specs.length) formatters = [...(formatters ?? []), ...specs.map((s) => ({ ...s, config: abs(s.config) ?? DEFAULT_BIOME_CONFIG }))];
    } else if (doc && Array.isArray(doc.rules) && doc.defaultVia) {
      mergeCompressor(set.compressor, doc);
    }
  }
  if (formatters) set.formatters = formatters;
  return set;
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
