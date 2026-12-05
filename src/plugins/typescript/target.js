// The TypeScript plugin behind the project drivers' target interface (docs/project-drivers.md): the regen and
// conform drivers call only these functions, never the lifter or lowerer directly.
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript5";
import { standardRegistry, validateModule, registerPack, addOpaqueOp } from "./catalogue.js";
import { OPAQUE } from "./bindings.js";
import { exegra } from "./catalogue.js";
import { packs } from "./packs.js";
import { canonicalJson, censusDocument, liftFiles, lowerText, readStored, sidecarOf, startRun, version } from "./index.js";
import { swapTest } from "./swap.js";

const sha = (s) => createHash("sha256").update(s).digest("hex").slice(0, 32);
const readJson = (p) => JSON.parse(fs.readFileSync(p, "utf8"));
// a stored module in either encoding (compact or canonical JSON)
const readModule = (p) => readStored(fs.readFileSync(p, "utf8"));

export const id = "ts";
export { version, canonicalJson };

const HERE = path.dirname(fileURLToPath(import.meta.url));

/** Hash of the code that decides lift and lower output: this plugin and the Spec IR core. */
export function fingerprint() {
  const files = [];
  const go = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) go(p);
      else files.push(p);
    }
  };
  go(HERE);
  const core = path.join(HERE, "..", "..", "core");
  for (const f of fs.readdirSync(core)) if (f.startsWith("spec-ir") || f === "ir-compact.js") files.push(path.join(core, f));
  return sha(files.sort().map((f) => `${path.relative(HERE, f)}\0${sha(fs.readFileSync(f))}`).join("\n"));
}

/** Spec files that hold one source file, relative to the spec directory. */
export const specFiles = (file) => [`${file}.ir.json`, `${file}.spelling.json`];

/**
 * Open a session over a project: profile, packs and the program roots every lift uses (the whole file set,
 * so lifting a few files gives the same uids as lifting all of them).
 */
export function open({ root, profile, packs: packsDir, files, encoding = "compact" }) {
  const opts = { root, profileDir: profile, packsDir, programRoots: files, encoding };
  let run;
  const started = () => (run ??= startRun(opts));
  return {
    /** Lift files into `out`; per-file outcome and census rows. */
    lift(list, out, log) {
      const r = liftFiles({ ...opts, files: list, out, log, isolate: true });
      run = undefined;
      const failed = new Map(r.failed.map((f) => [f.file, f.why]));
      const byFile = new Map(r.files.map((f) => [f.file, f]));
      return {
        files: list.map((file) => {
          const f = byFile.get(file);
          if (failed.has(file) || !f) return { file, ok: false, why: failed.get(file) ?? "not lifted" };
          return { file, ok: true, lossless: f.lossless, findings: f.strictFindings };
        }),
        rows: r.rows,
      };
    },
    /** The source text a stored module lowers to. */
    lower(specDir, file) {
      const stored = readModule(path.join(specDir, `${file}.ir.json`));
      const sidecar = sidecarOf(readJson(path.join(specDir, `${file}.spelling.json`)));
      return lowerText(file, stored, sidecar, started());
    },
    /** Validation findings per file for stored modules and their sidecars. */
    validate(specDir, list) {
      const profile = started();
      const load = (f) => readModule(path.join(specDir, `${f}.ir.json`));
      // two passes holding one module at a time: a whole project's decoded modules need not fit in memory
      const reg = registryFor((function* () { for (const f of list) yield load(f); })());
      const doc = profile.documents[0];
      const out = {};
      for (const f of list) {
        const mod = load(f);
        const sc = readJson(path.join(specDir, `${f}.spelling.json`));
        out[f] = [...validateModule(mod, reg), ...exegra.validateSpelling(sc, { module: mod, registry: reg, ...(doc ? { profile: doc } : {}) })].map((x) => `${x.code} ${x.path}: ${x.message}`);
      }
      return out;
    },
    markers: (specDir, file) => markersOf(specDir, file),
    /** A stored file's content, independent of how its module is encoded. */
    specContent: (specDir, file) => canonicalJson(readModule(path.join(specDir, `${file}.ir.json`))) + fs.readFileSync(path.join(specDir, `${file}.spelling.json`), "utf8"),
    dependents: (changed, all) => importers(root, changed, all),
    /** Run a test command with lowered files swapped in; restores the sources. */
    differential(list, { cwd, command }) {
      const profile = started();
      const r = swapTest(list, { cwd, command, formatters: profile.formatters });
      return { ok: r.changed.length === 0 && r.compared > 0, ...r };
    },
    censusDocument,
  };
}

/** The standard registry with the loaded packs, plus an unbacked entry for each stored library op no pack names. */
function registryFor(modules) {
  const reg = standardRegistry();
  for (const [d, sig] of OPAQUE) addOpaqueOp(reg, d, sig);
  const docs = new Map(packs().map((p) => [p.pack, p]));
  for (const m of modules)
    walkOps(m.decls, (o) => {
      if (!o.op.startsWith("lib.")) return;
      const pack = o.op.slice(0, o.op.lastIndexOf("."));
      const name = o.op.slice(pack.length + 1);
      const doc = docs.get(pack) ?? { pack, version: "1.1.0", plugin: "ts", package: { name: pack.slice(7), range: "*" }, entries: [] };
      docs.set(pack, doc);
      if (!doc.entries.some((e) => e.sig.startsWith(`${name}/`))) doc.entries.push({ sig: `${name}/0+ {*} @*`, symbol: `(stored)|${name}` });
    });
  for (const p of docs.values()) {
    const f = registerPack(reg, p);
    if (f.length) throw new Error(`pack ${p.pack} does not validate: ${JSON.stringify(f.slice(0, 2))}`);
  }
  return reg;
}

function walkOps(x, fn) {
  if (Array.isArray(x)) for (const v of x) walkOps(v, fn);
  else if (x && typeof x === "object") {
    if (typeof x.op === "string") fn(x);
    for (const [k, v] of Object.entries(x)) if (k !== "ty" && v && typeof v === "object") walkOps(v, fn);
  }
}

/**
 * Code the module points at instead of holding as meaning: gap ops (their text kept in the sidecar), foreign
 * items and recorded unrepresented regions. The anchor is the op uid or the item's own anchor.
 */
export function markersOf(specDir, file) {
  const mod = readModule(path.join(specDir, `${file}.ir.json`));
  const sc = sidecarOf(readJson(path.join(specDir, `${file}.spelling.json`)));
  const gaps = sc.gaps ?? {};
  const out = [];
  const add = (kind, reason, anchor, text, lines) =>
    out.push({ id: `u-${sha(`${file}|${anchor}|${kind}`).slice(0, 12)}`, kind, reason, ref: { path: file, syntax: anchor, hash: sha(text), bytes: Buffer.byteLength(text) }, ...(lines ? { lines } : {}) });
  const seen = new Set();
  walkOps(mod.decls, (o) => {
    if (!o.op.startsWith("gap.") || !o.uid) return;
    seen.add(o.uid);
    add(o.op, o.attrs?.construct ?? o.op, o.uid, gaps[o.uid]?.text ?? "", o.attrs?.lines);
  });
  for (const [uid, g] of Object.entries(gaps)) if (!seen.has(uid)) add("gap.top-level", "top-level source the lifter keeps as text", uid, g.text ?? "");
  for (const d of mod.decls ?? []) if (d.kind === "foreign") add("foreign", d.because ?? "foreign", d.anchor?.locator ?? d.uid, d.anchor?.hash ?? "");
  for (const g of mod.unrepresented ?? []) add("unrepresented", g.construct, g.anchor?.locator ?? g.uid, g.anchor?.hash ?? "", g.lines);
  return out;
}

const cfgCache = new Map();
function optionsFor(root, file) {
  let d = path.dirname(path.join(root, file));
  for (;;) {
    const cfg = path.join(d, "tsconfig.json");
    if (fs.existsSync(cfg)) {
      if (!cfgCache.has(cfg)) cfgCache.set(cfg, ts.parseJsonConfigFileContent(ts.readConfigFile(cfg, ts.sys.readFile).config, ts.sys, d).options);
      return cfgCache.get(cfg);
    }
    const up = path.dirname(d);
    if (up === d || !path.relative(root, up) || path.relative(root, up).startsWith("..")) return { moduleResolution: ts.ModuleResolutionKind.Bundler };
    d = up;
  }
}

/** Files of `all` that import a changed file, directly or through other files of `all`. */
function importers(root, changed, all) {
  const set = new Set(all);
  const rev = new Map();
  for (const f of all) {
    const text = fs.readFileSync(path.join(root, f), "utf8");
    const opts = optionsFor(root, f);
    for (const im of ts.preProcessFile(text, true, true).importedFiles) {
      const r = ts.resolveModuleName(im.fileName, path.join(root, f), opts, ts.sys).resolvedModule;
      if (!r) continue;
      const rel = path.relative(root, r.resolvedFileName).replaceAll("\\", "/");
      if (!set.has(rel)) continue;
      rev.set(rel, [...(rev.get(rel) ?? []), f]);
    }
  }
  const out = new Set();
  const queue = [...changed];
  while (queue.length) for (const g of rev.get(queue.pop()) ?? []) if (!out.has(g) && !changed.includes(g)) out.add(g), queue.push(g);
  return [...out].sort();
}
