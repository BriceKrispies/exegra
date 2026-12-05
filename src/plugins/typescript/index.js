// The TypeScript target plugin (docs/spec-ir.md, section 12; docs/plugins/typescript.md): lift TypeScript and TSX
// files to stored Spec IR modules with spelling sidecars, lower them back byte for byte through the pinned
// formatter, and score the census. Profile and binding packs are inputs owned by the project.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript5";
import { loadPackDirs } from "./bindings.js";
import { standardRegistry, SPEC_IR_VERSION, validateModule } from "./catalogue.js";
import { configure } from "./config.js";
import { From11 } from "./convert.js";
import { liftLower } from "./driver.js";
import { format } from "./format.js";
import { resetSheets } from "./lift/css.js";
import { codeLineSet } from "./lines.js";
import { Lowerer } from "./lower/lowerer.js";
import { UiLowerer } from "./lower/ui.js";
import { resetGenerated } from "./packs.js";
import { lowerStored, resetRegistries, split } from "./pipeline.js";
import { readProfileDir } from "./profile-dir.js";
import { groups, programFor } from "./project.js";
import { settle } from "./spelling/settle.js";
import { compress, expand } from "./spelling/sidecar.js";

const HERE = path.dirname(fileURLToPath(import.meta.url));

/** The plugin descriptor: what it targets and what it provides (docs/spec-ir.md, 12.1). */
export const plugin = {
  id: "ts",
  irRange: "^1.2.0",
  /** Capability ops this plugin lowers natively; every other op of the catalogue is refused by this target. */
  capabilities: Object.fromEntries(
    ["cap.time", "cap.http.client", "cap.url", "cap.json", "cap.fail", "cap.st", "cap.async", "cap.stream", "cap.observe", "cap.random", "cap.obj", "cap.ui.host"].map((d) => [d, { status: "native", fidelity: "exact" }]),
  ),
  defaultPacks: path.join(HERE, "packs"),
};

/** JSON with keys sorted at every level, 2-space indent, LF line endings and a trailing newline. */
export function canonicalJson(value) {
  const sort = (v) => (Array.isArray(v) ? v.map(sort) : v && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, sort(v[k])])) : v);
  return `${JSON.stringify(sort(value), null, 2)}\n`;
}

/** Start a run: load the packs and profile, configure the project, and forget earlier runs' state. */
export function startRun({ root, profileDir, packsDir }) {
  const profile = readProfileDir(profileDir);
  loadPackDirs(packsDir ? [packsDir] : []);
  configure({ root: root ?? process.cwd(), internalPackages: profile.project.internalPackages, sheets: profile.project.sheets });
  resetGenerated();
  resetRegistries();
  resetSheets();
  return profile;
}

const isUiText = (file, header) => file.endsWith(".tsx") || (header ?? []).some((h) => /from\s*["']react["']/.test(h));

/** The lowerer class for a stored module and its sidecar. */
export function lowererFor(file, sidecar) {
  return isUiText(file, sidecar.header) ? UiLowerer : Lowerer;
}

/** Lower a stored module and its sidecar, then format as `file` (its path relative to the project root). */
export function lowerText(file, stored, sidecar, profile) {
  const full = sidecar.module && sidecar.forms && !sidecar.entrySpelling ? expandSparse(stored, sidecar, profile) : sidecar;
  return format(file, lowerStored(structuredClone(stored), structuredClone(full), lowererFor(file, full)), profile.formatters);
}

/** A sparse sidecar expanded through the profile back to the full one the lowerer reads. */
export function expandSparse(stored, sp, profile) {
  const F11 = new From11(sp.hints);
  const priv = { ...stored, decls: stored.decls.map((d, i) => F11.decl(d, `/decls/${i}`)) };
  const { gaps, hints, eof, ...rest } = sp;
  return { ...expand(priv, rest, profile.compressor), gaps, hints, ...(eof ? { eof } : {}) };
}

function sparseSidecar(file, original, r, profile) {
  const full = r.sidecar;
  const forms = {};
  const priv = { ...r.stored, decls: split(r.lifted.module.decls, "/decls", forms) };
  const fullSc = { names: full.names, exports: full.exports, forms: full.forms, entrySpelling: full.entrySpelling, defaultVia: full.defaultVia, header: full.header, topLevel: full.topLevel };
  const extra = { gaps: full.gaps, hints: full.hints, ...(full.eof ? { eof: full.eof } : {}) };
  const Lower = lowererFor(file, full);
  const lower = (sc) => format(file, lowerStored(structuredClone(r.stored), structuredClone({ ...sc, ...extra }), Lower), profile.formatters);
  const sparse = compress(priv, structuredClone(fullSc), profile.compressor);
  const done = settle({ file, original, whole: { decls: r.lifted.module.decls }, priv, full: fullSc, sparse, profile: profile.compressor, lower, topLevel: full.topLevel });
  // a module that still does not come back exact keeps its full sidecar
  return done.exact ? { ...done.sparse, ...extra } : full;
}

/** Census lines of one lifted file, in the shape of spec-ir.js census(): lines per tier, modelled, total. */
function fileCensus(r) {
  const { neutral, foreign, unrepresented, modelled, total } = r.lines;
  return { lines: { neutral, "library-bound": r.lines["library-bound"], foreign, unrepresented }, modelled, total };
}

/**
 * Lift source files (paths relative to `root`) and write `<path>.ir.json`, `<path>.spelling.json` and census.json
 * under `out`. Returns a summary with per-file results.
 */
export function liftFiles({ root, files, profileDir, packsDir, out, log = () => {} }) {
  const profile = startRun({ root, profileDir, packsDir });
  const programs = new Map();
  for (const [cfg, fs_] of groups(files)) {
    const p = { cfg, files: fs_, program: undefined };
    for (const f of fs_) programs.set(f, p);
  }
  const census = { files: {}, lines: { neutral: 0, "library-bound": 0, foreign: 0, unrepresented: 0 }, modelled: 0, total: 0 };
  const results = [];
  for (const file of files) {
    const g = programs.get(file);
    g.program ??= programFor(g.cfg || null, g.files);
    const sf = g.program.getSourceFile(path.join(root, file));
    if (!sf) throw new Error(`${file} is not in the program`);
    const lr = liftLower(g.program, file, sf, profile.formatters);
    const r = lr.result;
    const sidecar = profile.project.sidecar === "sparse" ? sparseSidecar(file, sf.text, r, profile) : r.sidecar;
    write(out, `${file}.ir.json`, canonicalJson(r.stored));
    write(out, `${file}.spelling.json`, canonicalJson(sidecar));
    const c = fileCensus(r);
    census.files[file] = c;
    for (const k of Object.keys(census.lines)) census.lines[k] += c.lines[k];
    census.modelled += c.modelled;
    census.total += c.total;
    results.push({ file, lossless: r.lossless, findings: r.findings.extended.length, strictFindings: r.findings.strict.length, tiers: c });
    log(`${file}: ${c.total} lines`);
  }
  write(out, "census.json", canonicalJson({ ir: SPEC_IR_VERSION, ...census }));
  return { files: results, census: { lines: census.lines, modelled: census.modelled, total: census.total } };
}

/** Every stored module under a spec directory: paths relative to it, without the `.ir.json` suffix. */
export function specModules(dir) {
  const out = [];
  const walk = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) walk(p);
      else if (e.name.endsWith(".ir.json")) out.push(path.relative(dir, p).replaceAll("\\", "/").slice(0, -".ir.json".length));
    }
  };
  walk(dir);
  return out.sort();
}

/** Lower every module of a spec directory to `out`, at its original relative path. */
export function lowerSpec({ spec, profileDir, packsDir, out, log = () => {} }) {
  const profile = startRun({ root: spec, profileDir, packsDir });
  const files = [];
  for (const rel of specModules(spec)) {
    const stored = JSON.parse(fs.readFileSync(path.join(spec, `${rel}.ir.json`), "utf8"));
    const sidecar = JSON.parse(fs.readFileSync(path.join(spec, `${rel}.spelling.json`), "utf8"));
    const text = lowerText(rel, stored, sidecar, profile);
    write(out, rel, text);
    files.push({ file: rel, bytes: Buffer.byteLength(text) });
    log(`${rel}: lowered`);
  }
  return { files };
}

/** Validate stored modules with Exegra's validator (the standard registry plus the loaded packs). */
export function validateStored(stored, registry) {
  return validateModule(stored, registry ?? standardRegistry());
}

/** The implementation, its commit and the IR version. */
export function version() {
  let commit = "unknown";
  try {
    commit = execFileSync("git", ["rev-parse", "HEAD"], { cwd: HERE, encoding: "utf8" }).trim();
  } catch {}
  return { implementation: "exegra-ts", commit, ir: SPEC_IR_VERSION, typescript: ts.version };
}

/** Code lines of a source text, by the plugin's counting rule. */
export const codeLines = (file, text) => codeLineSet(file, text).size;

function write(out, rel, text) {
  const p = path.join(out, rel);
  fs.mkdirSync(path.dirname(p), { recursive: true });
  fs.writeFileSync(p, text);
}
