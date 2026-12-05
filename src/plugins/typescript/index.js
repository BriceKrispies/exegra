// The TypeScript target plugin (docs/spec-ir.md, section 12; docs/plugins/typescript.md): lift TypeScript and TSX
// files to stored Spec IR modules with spelling sidecars, lower them back byte for byte through the pinned
// formatter, and score the census. Profile and binding packs are inputs owned by the project.
import { execFileSync, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript5";
import { loadPackDirs } from "./bindings.js";
import { exegra, standardRegistry, SPEC_IR_VERSION, validateModule } from "./catalogue.js";
import { encodeIr, readStoredIr, utf8Bytes } from "../../core/ir-compact.js";
import { configure } from "./config.js";
import { From11 } from "./convert.js";
import { liftLower } from "./driver.js";
import { format } from "./format.js";
import { resetSheets } from "./lift/css.js";
import { codeLineSet } from "./lines.js";
import { Lowerer } from "./lower/lowerer.js";
import { UiLowerer } from "./lower/ui.js";
import { resetGenerated } from "./packs.js";
import { lowerStored, registries, resetRegistries, split } from "./pipeline.js";
import { readProfileDir } from "./profile-dir.js";
import { groups, programFor, tsconfigOf } from "./project.js";
import { settle } from "./spelling/settle.js";
import { compress, expand } from "./spelling/sidecar.js";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const CLI = path.join(HERE, "..", "..", "..", "cli", "exegra.js");
const { census } = exegra;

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

/** How stored modules are written: `compact` (docs/ir-compact.md, the default) or `canonical` JSON. */
export const ENCODINGS = ["compact", "canonical"];
/** Modules above this many stored bytes are flagged by lift and census. */
export const MAX_IR_BYTES = 2_000_000;

/** A stored module's text in an encoding. */
export function storedText(stored, encoding = "compact") {
  checkEncoding(encoding);
  return encoding === "compact" ? encodeIr(stored) : canonicalJson(stored);
}

/** Throws a usage error unless `encoding` is one of ENCODINGS. */
export function checkEncoding(encoding) {
  if (!ENCODINGS.includes(encoding)) throw Object.assign(new Error(`--encoding is ${ENCODINGS.join(" or ")}`), { usage: true });
}

/** A stored module from its text, in either encoding. */
export const readStored = (text) => readStoredIr(text);

/** Stored bytes per source code line over `{file, irBytes, lines}` rows, and the modules above `max` bytes. */
export function irSizeReport(rows, max = MAX_IR_BYTES) {
  const bytes = rows.reduce((n, r) => n + r.irBytes, 0);
  const lines = rows.reduce((n, r) => n + r.lines, 0);
  const per = (b, l) => Math.round((10 * b) / Math.max(1, l)) / 10;
  const worst = [...rows].sort((a, b) => b.irBytes - a.irBytes)[0];
  return {
    bytes,
    lines,
    bytesPerLine: per(bytes, lines),
    worst: worst ? { file: worst.file, bytes: worst.irBytes, bytesPerLine: per(worst.irBytes, worst.lines) } : null,
    max,
    oversized: max > 0 ? rows.filter((r) => r.irBytes > max).map((r) => ({ file: r.file, bytes: r.irBytes })) : [],
  };
}

/** Start a run: load the packs and profile, configure the project, and forget earlier runs' state. */
export function startRun({ root, profileDir, packsDir, programRoots }) {
  const profile = readProfileDir(profileDir);
  // a driver lifting a few files of a larger set roots programs at the whole set, so uids match a full lift
  if (programRoots) profile.project.programRoots = [...programRoots];
  loadPackDirs(packsDir ? [packsDir] : []);
  configure({ root: root ?? process.cwd(), internalPackages: profile.project.internalPackages, sheets: profile.project.sheets, typescriptLib: profile.project.typescriptLib ?? null, typeRootsFrom: profile.project.typeRootsFrom ?? null });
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

const TIERS = ["neutral", "library-bound", "foreign", "unrepresented"];

/**
 * One file's census row: Exegra census() over the stored module with the lifter's line spans, plus the import
 * lines the pipeline scores beside it (they are not units of the module).
 */
function fileCensus(r) {
  const L = r.lifted;
  const linesByUid = {};
  for (const [u, n] of L.units) linesByUid[u] = L.shared[u] ? { lines: n, shared: L.shared[u] } : n;
  for (const g of L.gapList) if (L.shared[g.uid]) linesByUid[g.uid] = { lines: g.lines, shared: L.shared[g.uid] };
  for (const i of L.infos) linesByUid[i.uid] = i.lines;
  const c = census([r.stored], registries().ext, linesByUid);
  const imports = { neutral: r.lines.neutral - c.lines.neutral, "library-bound": r.lines["library-bound"] - c.lines["library-bound"] };
  if (r.lines.foreign !== c.lines.foreign || r.lines.unrepresented !== c.lines.unrepresented || r.lines.modelled - c.modelled !== imports.neutral || imports.neutral < 0 || imports["library-bound"] < 0)
    throw new Error(`census disagrees with the pipeline: ${JSON.stringify({ pipeline: r.lines, census: c.lines })}`);
  return { lines: c.lines, modelled: c.modelled, thinWrapper: c.thinWrapper, assumed: c.assumed, total: c.total, imports };
}

/** Totals over census rows. */
export function censusTotals(files) {
  const rows = Object.values(files);
  const sum = (f) => rows.reduce((n, r) => n + f(r), 0);
  return {
    files: rows.length,
    lines: Object.fromEntries(TIERS.map((t) => [t, sum((r) => r.lines[t])])),
    modelled: sum((r) => r.modelled),
    thinWrapper: sum((r) => r.thinWrapper),
    assumed: sum((r) => r.assumed),
    total: sum((r) => r.total),
    imports: { neutral: sum((r) => r.imports.neutral), "library-bound": sum((r) => r.imports["library-bound"]) },
    withImports: sum((r) => r.total + r.imports.neutral + r.imports["library-bound"]),
  };
}

/** The census document over rows keyed by file. */
export function censusDocument(rows) {
  const files = Object.fromEntries(Object.keys(rows).sort().map((k) => [k, rows[k]]));
  return { census: "exegra-spec-ir", ir: SPEC_IR_VERSION, totals: censusTotals(files), files };
}

/** A schema 1.1 spelling sidecar carrying the plugin's own sidecar under `ext["ts:sidecar"]`. */
export const spellingDocument = (stored, sidecar, profile) => ({ spelling: "1.1.0", module: stored.uid, profile: profile.id, ext: { "ts:sidecar": sidecar } });

/** The plugin's sidecar inside a spelling document (or a bare sidecar). */
export const sidecarOf = (doc) => doc?.ext?.["ts:sidecar"] ?? doc;

/**
 * A new program over the same roots and parsed sources. The checker numbers types as it meets them and union
 * order follows those numbers, so a checker shared across files would make a file's IR depend on earlier files.
 */
function freshChecker(base) {
  const host = ts.createCompilerHost(base.getCompilerOptions());
  const cwd = base.getCurrentDirectory();
  host.getCurrentDirectory = () => cwd;
  const parse = host.getSourceFile;
  // a redirect (one package installed at two paths) may not be handed back to a program; it is parsed again
  host.getSourceFile = (name, ...rest) => {
    const sf = base.getSourceFile(name);
    return sf && !sf.redirectInfo ? sf : parse(name, ...rest);
  };
  return ts.createProgram({ rootNames: base.getRootFileNames(), options: base.getCompilerOptions(), host, oldProgram: base });
}

/** A group's program roots: its files and the profile's listed roots under the same tsconfig, sorted. */
function rootsFor(cfg, files, profile) {
  const extra = profile.project.programRoots.filter((f) => (tsconfigOf(f) ?? "") === cfg);
  return [...new Set([...extra, ...files])].sort();
}

/**
 * Lift source files (paths relative to `root`) and write `<path>.ir.json` and `<path>.spelling.json` under `out`.
 * One program per tsconfig group; with `isolate`, each group is lifted in its own process, so checker symbol
 * ids (which some member uids carry) do not depend on the other groups. Returns per-file results and the census.
 */
export function liftFiles({ root, files, profileDir, packsDir, programRoots, out, log = () => {}, isolate = false, encoding = "compact" }) {
  checkEncoding(encoding);
  const rows = {};
  const results = [];
  const failed = [];
  const profile = startRun({ root, profileDir, packsDir, programRoots });
  if (isolate) {
    const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "exegra-ts-lift-"));
    try {
      let n = 0;
      const rootsFile = path.join(tmp, "roots.txt");
      if (programRoots) fs.writeFileSync(rootsFile, `${programRoots.join("\n")}\n`);
      for (const [cfg, group] of groups(files)) {
        const list = path.join(tmp, `files-${n}.txt`);
        const part = path.join(tmp, `part-${n++}.json`);
        fs.writeFileSync(list, `${group.join("\n")}\n`);
        const args = [...process.execArgv, CLI, "ts", "lift-part", "--root", root, "--files", list, "--out", out, "--part", part, "--encoding", encoding];
        if (profileDir) args.push("--profile", profileDir);
        if (packsDir) args.push("--packs", packsDir);
        if (programRoots) args.push("--roots", rootsFile);
        const r = spawnSync(process.execPath, args, { stdio: ["ignore", "ignore", "inherit"] });
        if (r.status !== 0 || !fs.existsSync(part)) throw new Error(`lift of ${group.length} file(s) under ${cfg || "default options"} exited ${r.status}`);
        const p = JSON.parse(fs.readFileSync(part, "utf8"));
        Object.assign(rows, p.rows);
        results.push(...p.files);
        failed.push(...p.failed);
        log(`lifted ${group.length} file(s) under ${cfg ? path.relative(root, cfg).replaceAll("\\", "/") : "default options"}`);
      }
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
    return { files: results, failed, rows, census: censusDocument(rows) };
  }
  const programs = new Map();
  for (const [cfg, group] of groups(files)) {
    const p = { cfg, roots: rootsFor(cfg, group, profile), program: undefined };
    for (const f of group) programs.set(f, p);
  }
  for (const file of files) {
    const g = programs.get(file);
    try {
      g.program ??= programFor(g.cfg || null, g.roots);
      const program = freshChecker(g.program);
      const sf = program.getSourceFile(path.join(root, file));
      if (!sf) throw new Error("not in the program");
      const r = liftLower(program, file, sf, profile.formatters).result;
      const sidecar = profile.project.sidecar === "sparse" ? sparseSidecar(file, sf.text, r, profile) : r.sidecar;
      const stored = JSON.parse(JSON.stringify(r.stored));
      const irText = storedText(stored, encoding);
      write(out, `${file}.ir.json`, irText);
      write(out, `${file}.spelling.json`, canonicalJson(spellingDocument(stored, JSON.parse(JSON.stringify(sidecar)), profile)));
      rows[file] = fileCensus(r);
      results.push({ file, lossless: r.lossless, findings: r.findings.extended.length, strictFindings: r.findings.strict.length, irBytes: utf8Bytes(irText), lines: codeLineSet(file, sf.text).size });
      log(`${file}: ${rows[file].total} lines`);
    } catch (e) {
      failed.push({ file, why: e.message });
      log(`lift failed: ${file}: ${e.message}`);
    }
  }
  return { files: results, failed, rows, census: censusDocument(rows) };
}

/** `exegra ts lift`: every group in its own process, then census.json over the whole list. */
export function liftCommand(opts) {
  const r = liftFiles({ ...opts, isolate: true });
  write(opts.out, "census.json", canonicalJson(r.census));
  return r;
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
    const stored = readStored(fs.readFileSync(path.join(spec, `${rel}.ir.json`), "utf8"));
    const sidecar = sidecarOf(JSON.parse(fs.readFileSync(path.join(spec, `${rel}.spelling.json`), "utf8")));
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
