// The project config the regen and conform drivers read (docs/project-drivers.md): where the sources, the spec,
// the profile and the packs are, which files are lifted, which are hand-written, and which tests to run.
// Everything project-specific lives in this file; the drivers hold none of it.
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";

export const CONFIG_VERSION = "1.0.0";
const KEYS = ["exegraProject", "plugin", "root", "spec", "profile", "packs", "state", "files", "areas", "foreign", "derived", "ignore", "differential", "conform", "encoding"];
const ENCODINGS = ["compact", "canonical"];
const SKIP = new Set(["node_modules", ".git"]);

export const sha = (data) => createHash("sha256").update(data).digest("hex").slice(0, 32);
const posix = (p) => p.replaceAll("\\", "/");

/** A glob (`**`, `*`, `?`, `{a,b}`) as a regular expression over posix paths relative to the root. */
export function globRe(glob) {
  let re = "";
  for (let i = 0; i < glob.length; i++) {
    const c = glob[i];
    if (c === "*" && glob[i + 1] === "*") {
      const slash = glob[i + 2] === "/";
      re += slash ? "(?:.*/)?" : ".*";
      i += slash ? 2 : 1;
    } else if (c === "*") re += "[^/]*";
    else if (c === "?") re += "[^/]";
    else if (c === "{") {
      const end = glob.indexOf("}", i);
      re += `(?:${glob.slice(i + 1, end).split(",").map((s) => s.replace(/[.+^$()|[\]\\]/g, "\\$&")).join("|")})`;
      i = end;
    } else re += c.replace(/[.+^$()|[\]\\]/g, "\\$&");
  }
  return new RegExp(`^${re}$`);
}
const matcher = (globs = []) => {
  const res = globs.map(globRe);
  return (p) => res.some((r) => r.test(p));
};

function fail(file, msg) {
  throw Object.assign(new Error(`${file}: ${msg}`), { usage: true });
}

/** Read and check a project config; paths in it are relative to the file. */
export function readConfig(file) {
  const at = path.resolve(file);
  if (!fs.existsSync(at)) fail(at, "no such project config");
  const raw = JSON.parse(fs.readFileSync(at, "utf8"));
  if (!raw || typeof raw !== "object") fail(at, "a project config is a JSON object");
  if (raw.exegraProject?.split(".")[0] !== CONFIG_VERSION.split(".")[0]) fail(at, `exegraProject is the config schema version, ${CONFIG_VERSION}`);
  for (const k of Object.keys(raw)) if (!KEYS.includes(k)) fail(at, `unknown key ${k}`);
  if (typeof raw.plugin !== "string") fail(at, "plugin names the target plugin (ts)");
  if (!raw.areas && !raw.files) fail(at, "give areas, files or both");
  for (const a of raw.areas ?? []) if (typeof a.name !== "string" || !Array.isArray(a.include)) fail(at, "an area is {name, include: [glob], exclude?: [glob]}");
  for (const d of raw.differential ?? []) if (typeof d.name !== "string" || !Array.isArray(d.command) || !d.command.length) fail(at, "a differential entry is {name, command: [argv], cwd?, areas?}");
  if (raw.encoding !== undefined && !ENCODINGS.includes(raw.encoding)) fail(at, `encoding is ${ENCODINGS.join(" or ")}`);
  const base = path.dirname(at);
  const rel = (p, dflt) => (p ?? dflt) === undefined ? undefined : path.resolve(base, p ?? dflt);
  const root = rel(raw.root, ".");
  const state = rel(raw.state, ".exegra");
  return {
    file: at,
    raw,
    plugin: raw.plugin,
    root,
    spec: rel(raw.spec, "spec"),
    profile: rel(raw.profile),
    packs: rel(raw.packs),
    state,
    reports: path.join(state, "reports"),
    filesList: rel(raw.files),
    areas: raw.areas ?? [],
    foreign: raw.foreign ?? [],
    derived: raw.derived ?? [],
    ignore: raw.ignore ?? [],
    differential: (raw.differential ?? []).map((d) => ({ ...d, cwd: path.resolve(root, d.cwd ?? ".") })),
    encoding: raw.encoding ?? "compact",
    conform: { checks: raw.conform?.checks, strict: raw.conform?.strict === true },
  };
}

/** Every file under the root, posix and relative, skipping node_modules, .git and the spec and state dirs. */
function walk(cfg) {
  const out = [];
  const skipDirs = new Set([cfg.spec, cfg.state].map((p) => path.resolve(p)));
  const ignore = matcher(cfg.ignore);
  const go = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) {
        if (!SKIP.has(e.name) && !skipDirs.has(p)) go(p);
      } else if (e.isFile()) {
        const r = posix(path.relative(cfg.root, p));
        if (!ignore(r)) out.push(r);
      }
    }
  };
  go(cfg.root);
  return out.sort();
}

const readList = (file) => fs.readFileSync(file, "utf8").split(/\r?\n/).map((l) => posix(l.trim())).filter((l) => l && !l.startsWith("#"));

/**
 * The file sets of a project: `generated` (lifted, owned by the spec) with each file's area, `hand` (foreign files
 * held by hash, never lifted) and `derived` (written by a named tool, held by hash). `known` are paths the manifest
 * already lists as generated.
 */
export function fileSets(cfg, known = []) {
  const areas = cfg.areas.map((a) => ({ name: a.name, inc: matcher(a.include), exc: matcher(a.exclude) }));
  const areaOf = (p) => areas.find((a) => a.inc(p) && !a.exc(p))?.name;
  const isForeign = matcher(cfg.foreign);
  const derivedOf = (p) => cfg.derived.find((d) => globRe(d.files).test(p))?.tool;
  const needWalk = !cfg.filesList || cfg.foreign.length || cfg.derived.length;
  const all = needWalk ? walk(cfg) : [];
  // files the spec already holds stay in the set while their source is missing, so regen writes them back
  const candidates = cfg.filesList ? readList(cfg.filesList) : [...all, ...known].filter((p) => areaOf(p));
  const generated = [];
  const area = {};
  for (const p of candidates) {
    if (isForeign(p) || derivedOf(p)) continue;
    generated.push(p);
    area[p] = areaOf(p) ?? "(listed)";
  }
  const hand = all.filter((p) => isForeign(p));
  const derived = all.filter((p) => !isForeign(p) && derivedOf(p)).map((p) => ({ path: p, tool: derivedOf(p) }));
  return { generated: [...new Set(generated)].sort(), area, hand, derived };
}

/** Content hash of every file under a directory (or a missing one), for the regen context. */
export function dirHash(dir) {
  if (!dir || !fs.existsSync(dir)) return "-";
  const parts = [];
  const go = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true }).sort((a, b) => (a.name < b.name ? -1 : 1))) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) go(p);
      else parts.push(`${posix(path.relative(dir, p))}\0${sha(fs.readFileSync(p))}`);
    }
  };
  go(dir);
  return sha(parts.join("\n"));
}
