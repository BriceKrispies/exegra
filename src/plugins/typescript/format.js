// The pinned formatter: biome, the version and settings the project's profile names, per source path.
// Formatting is a pure function of the formatter, its settings, the path and the text, so results are cached.
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import os from "node:os";
import path from "node:path";
import { project } from "./config.js";

const require = createRequire(import.meta.url);

/** The biome packages the plugin pins, by major version. */
const BIOME = { 2: "@biomejs/biome", 1: "biome1" };

/**
 * @typedef {{files?: string, version?: string, config?: string, strip?: string}} FormatterSpec
 * `files`: a pattern over source paths; `config`: an absolute path to a biome.json; `strip`: a path prefix
 * removed before the path is given to biome (the directory the project runs biome from).
 */

/** The biome binary of a pinned version. */
export function biomeBinary(version = "2") {
  const major = String(version).split(".")[0];
  const pkg = BIOME[major];
  if (!pkg) throw new Error(`no pinned biome for version ${version}`);
  const dir = path.dirname(require.resolve(`${pkg}/package.json`));
  return { node: path.join(dir, "bin", "biome"), version: JSON.parse(readFileSync(path.join(dir, "package.json"), "utf8")).version };
}

/** The formatter that applies to a source path: the first spec whose pattern matches, else the default. */
export function formatterFor(file, specs = []) {
  return specs.find((s) => !s.files || new RegExp(s.files).test(file)) ?? {};
}

const cache = new Map();

/** Format TypeScript text as the source file at `file` (a path relative to the project root). */
export function format(file, text, specs = []) {
  const spec = formatterFor(file, specs);
  const rel = spec.strip && file.startsWith(spec.strip) ? file.slice(spec.strip.length) : file;
  const bin = biomeBinary(spec.version);
  if (spec.cwd) return formatIn(path.resolve(project.root, spec.cwd), bin, rel, text);
  const config = spec.config ? readFileSync(path.resolve(project.root, spec.config), "utf8") : "{}";
  const key = createHash("sha256").update(`${bin.version}\0${config}\0${rel}\0${text}`).digest("hex");
  const hit = cache.get(key);
  if (hit !== undefined) return hit;
  // a scratch directory holding only the config, so no other biome.json is found; the text goes through a
  // file there because biome's stdin path can mangle non-ASCII text on some platforms
  const dir = mkdtempSync(path.join(os.tmpdir(), "exegra-ts-fmt-"));
  let out;
  try {
    writeFileSync(path.join(dir, "biome.json"), config);
    const tmp = path.join(dir, rel);
    const sub = path.dirname(tmp);
    if (sub !== dir) mkdirSync(sub, { recursive: true });
    writeFileSync(tmp, text);
    const r = spawnSync(process.execPath, [bin.node, "format", "--write", tmp], { cwd: dir, encoding: "utf8" });
    out = r.status === 0 ? readFileSync(tmp, "utf8") : `/* biome failed: ${(r.stderr + r.stdout).slice(0, 300)} */\n${text}`;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
  cache.set(key, out);
  return out;
}

/**
 * Format in the project's own directory, so its biome.json and whatever that references (plugins, nested
 * configs) apply. Text goes through stdin; non-ASCII text goes through a short-lived sibling file instead,
 * because biome's stdin path can mangle it on some platforms.
 */
function formatIn(cwd, bin, rel, text) {
  const viaFile = /[^\x00-\x7f]/.test(text);
  const key = createHash("sha256").update(`${bin.version}\0${cwd}\0${rel}\0${text}`).digest("hex");
  const hit = cache.get(key);
  if (hit !== undefined) return hit;
  let out;
  let err = "";
  for (let i = 0; i < 4 && out === undefined; i++) {
    if (viaFile) {
      const tmp = path.join(cwd, path.dirname(rel), `.exegra-fmt-${key.slice(0, 12)}${path.extname(rel)}`);
      writeFileSync(tmp, text);
      try {
        const r = spawnSync(process.execPath, [bin.node, "format", "--write", tmp], { cwd, encoding: "utf8" });
        if (r.status === 0) out = readFileSync(tmp, "utf8");
        else err = r.stderr + r.stdout;
      } finally {
        rmSync(tmp, { force: true });
      }
    } else {
      const r = spawnSync(process.execPath, [bin.node, "format", `--stdin-file-path=${rel}`], { cwd, input: text, encoding: "utf8", maxBuffer: 1 << 28 });
      if (r.status === 0) out = r.stdout;
      else err = r.stderr;
    }
    // a failure with no message is the spawn, not the text: retry; a real one stops
    if (out === undefined && err.trim()) break;
  }
  if (out === undefined) out = `/* biome failed: ${err.slice(0, 300)} */\n${text}`;
  cache.set(key, out);
  return out;
}
