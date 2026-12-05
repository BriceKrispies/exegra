// The pinned formatter: biome, the version and settings the project's profile names, per source path.
// Formatting is a pure function of the formatter, its settings, the path and the text, so results are cached.
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import os from "node:os";
import path from "node:path";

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
  const config = spec.config ? readFileSync(spec.config, "utf8") : "{}";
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
