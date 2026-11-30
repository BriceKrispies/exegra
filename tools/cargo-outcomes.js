// Cargo test evidence: a nextest JUnit report recorded with the stamp of the tree it ran on, read back by
// `exegra verify` for test evidence whose reference names a Rust test, `<path>.rs::<test>` (or `<path>.rs`
// for every test of the file). See docs/claims-and-evidence.md, "Cargo tests".
//
//   node tools/cargo-outcomes.js [--root <dir>] [--junit <report>] [--out <file>] [--partial] -- cargo nextest run --profile ci
//
// The recorder stamps the root, runs the command there (no shell), stamps it again and keys each case of the
// report by file: nextest names a test binary `<package>::<binary>`, and an integration test binary is
// `<crate dir>/tests/<binary>.rs`. The same freshness rule as the node outcomes applies (cli/outcomes.js
// staleReason): only a complete run during which the root did not change, whose stamp equals the root's stamp
// now, is read. Node-only.

import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseJUnit } from './junit.js';
import { leanPackageHash } from './tree-stamp.js';
import { staleReason, testsVerdict } from '../cli/outcomes.js';
import { isCargoRef } from '../src/core/evidence-ref.js';

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
/** Where verify and the recorder put the outcome file when project.jsonc says nothing (repo-relative). */
export const DEFAULT_CARGO_OUTCOMES = '.outcomes/cargo.json';
/** The report nextest writes with a profile whose junit.path is junit.xml. */
export const DEFAULT_NEXTEST_JUNIT = 'target/nextest/default/junit.xml';
const RUN_TIMEOUT_MS = 60 * 60 * 1000;
const DETAIL_TAIL_LINES = 20;

/** @param {string} p */
const slash = (p) => p.replace(/\\/g, '/');

export { isCargoRef };

/** Split a cargo reference into its file and test name ('' for the whole file). @param {string} ref */
export function splitCargoRef(ref) {
  const text = String(ref).trim();
  const at = text.indexOf('.rs::');
  return at < 0 ? { file: text, test: '' } : { file: text.slice(0, at + 3), test: text.slice(at + 5) };
}

/** The stamp of a cargo root: the files git lists under it, by content (tools/tree-stamp.js). @param {string} root */
export function cargoStamp(root) {
  return leanPackageHash(root);
}

/**
 * The cargo outcome source of a project (project.jsonc `cargo: {root, outcomes}`, both relative to the project
 * directory). Without one: this repository and .outcomes/cargo.json.
 * @param {{dir: string, value: Record<string, any>}|null} config @param {string} repoRoot
 * @returns {{root: string, outcomes: string}}
 */
export function resolveCargo(config, repoRoot) {
  const raw = config?.value?.cargo;
  if (raw === undefined) return { root: repoRoot, outcomes: path.join(repoRoot, DEFAULT_CARGO_OUTCOMES) };
  if (raw === null || typeof raw !== 'object' || Array.isArray(raw)) throw new Error('"cargo" must be an object {root, outcomes}.');
  for (const k of ['root', 'outcomes']) if (raw[k] !== undefined && (typeof raw[k] !== 'string' || raw[k] === '')) throw new Error(`cargo.${k} must be a non-empty path.`);
  const dir = /** @type {any} */ (config).dir;
  return {
    root: raw.root ? path.resolve(dir, raw.root) : repoRoot,
    outcomes: raw.outcomes ? path.resolve(dir, raw.outcomes) : path.join(repoRoot, DEFAULT_CARGO_OUTCOMES),
  };
}

/**
 * @typedef {{dir: string, tests: Record<string, string>}} CargoCrate
 *   dir: root-relative ('' for the root); tests: the [[test]] targets it declares, name -> crate-relative path
 */

/**
 * The packages of a cargo workspace by name, read from every Cargo.toml under the root outside target/ and dot
 * directories.
 * @param {string} root
 * @returns {Map<string, CargoCrate>}
 */
export function cargoCrates(root) {
  /** @type {Map<string, CargoCrate>} */
  const out = new Map();
  /** @param {string} rel */
  const visit = (rel) => {
    let entries;
    try { entries = fs.readdirSync(path.join(root, rel), { withFileTypes: true }); } catch { return; }
    for (const e of entries) {
      const child = rel ? `${rel}/${e.name}` : e.name;
      if (e.isDirectory()) {
        if (e.name !== 'target' && e.name !== 'node_modules' && !e.name.startsWith('.')) visit(child);
      } else if (e.name === 'Cargo.toml') {
        const manifest = readManifest(fs.readFileSync(path.join(root, child), 'utf8'));
        if (manifest.name) out.set(manifest.name, { dir: rel, tests: manifest.tests });
      }
    }
  };
  visit('');
  return out;
}

/** The [package] name and the [[test]] targets of a Cargo.toml. @param {string} text */
function readManifest(text) {
  /** @type {string|null} */
  let name = null;
  /** @type {Record<string, string>} */
  const tests = {};
  let section = '';
  /** @type {{name?: string, path?: string}} */
  let target = {};
  const flush = () => { if (section === '[[test]]' && target.name && target.path) tests[target.name] = slash(target.path); target = {}; };
  for (const line of text.split(/\r?\n/)) {
    const header = /^\s*(\[\[?[^\]]+\]\]?)\s*$/.exec(line);
    if (header) { flush(); section = header[1].replace(/\s+/g, ''); continue; }
    const kv = /^\s*(name|path)\s*=\s*"([^"]+)"/.exec(line);
    if (!kv) continue;
    if (section === '[package]' && kv[1] === 'name' && name === null) name = kv[2];
    else if (section === '[[test]]') target[/** @type {'name'|'path'} */ (kv[1])] = kv[2];
  }
  flush();
  return { name, tests };
}

/**
 * The file each module of a test binary is read from: `#[path = "f.rs"] mod m;` or `mod m;` (tests/m.rs), so a
 * binary that gathers test files (one binary, many files) keys each test by the file that declares it.
 * @param {string} binaryFile root-relative @param {string} text
 * @returns {Map<string, string>}
 */
function moduleFiles(binaryFile, text) {
  const dir = path.posix.dirname(binaryFile);
  /** @type {Map<string, string>} */
  const out = new Map();
  for (const m of text.matchAll(/(?:#\[\s*path\s*=\s*"([^"]+)"\s*\]\s*)?(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;/g)) {
    out.set(m[2], path.posix.normalize(`${dir}/${m[1] ?? `${m[2]}.rs`}`));
  }
  return out;
}

/**
 * The key of each case of a nextest JUnit report: `<crate dir>/tests/<binary>.rs::<test>` for an integration test
 * (its [[test]] path when the crate declares one; the module's own file when the binary gathers test files with
 * `mod`), `<crate dir>/src/lib.rs::<module path>::<test>` for a library's unit tests, the binary id otherwise.
 * @param {import('./junit.js').JUnitCase[]} cases @param {Map<string, CargoCrate>} crates
 * @param {(rel: string) => string|null} read a root-relative file's text, null when absent
 * @returns {{key: string, outcome: 'pass'|'fail'|'skipped', message: string}[]}
 */
export function keyCargoCases(cases, crates, read) {
  /** @type {Map<string, Map<string, string>>} */
  const modulesOf = new Map();
  return cases.map((c) => {
    const binaryId = c.suites[c.suites.length - 1] ?? '';
    const sep = binaryId.indexOf('::');
    const pkg = sep < 0 ? binaryId : binaryId.slice(0, sep);
    const binary = sep < 0 ? '' : binaryId.slice(sep + 2);
    const crate = crates.get(pkg);
    const prefix = crate?.dir ? `${crate.dir}/` : '';
    let file = binaryId;
    let name = c.name;
    if (crate && binary === '') file = `${prefix}src/lib.rs`;
    else if (crate && /^[^/]+$/.test(binary)) {
      const declared = crate.tests[binary];
      const flat = `${prefix}tests/${binary}.rs`;
      const nested = `${prefix}tests/${binary}/main.rs`;
      file = declared ? path.posix.normalize(`${prefix}${declared}`) : read(flat) === null && read(nested) !== null ? nested : flat;
      if (!modulesOf.has(file)) modulesOf.set(file, moduleFiles(file, read(file) ?? ''));
      const head = name.split('::')[0];
      const own = /** @type {Map<string, string>} */ (modulesOf.get(file)).get(head);
      if (own && name.includes('::') && read(own) !== null) { file = own; name = name.slice(head.length + 2); }
    }
    // An error (a timeout, a crash) is a failure of the test, not of its environment.
    const outcome = c.status === 'pass' ? 'pass' : c.status === 'skipped' ? 'skipped' : 'fail';
    return { key: `${file}::${name}`, outcome, message: c.message };
  });
}

/**
 * Run a cargo test command in a root and record its keyed outcomes with the root's stamp before and after.
 * A report the command did not rewrite makes the record incomplete, so it is never read.
 * @param {{root: string, junit?: string, out?: string, command: string[], partial?: boolean, log?: (m: string) => void}} opts
 * @returns {{out: string, doc: any, status: number|null}}
 */
export function recordCargoRun(opts) {
  const root = path.resolve(opts.root);
  const report = path.resolve(root, opts.junit ?? DEFAULT_NEXTEST_JUNIT);
  const out = path.resolve(opts.out ?? path.join(REPO_ROOT, DEFAULT_CARGO_OUTCOMES));
  if (!opts.command.length) throw new Error('give the test command after "--", e.g. -- cargo nextest run');
  const mtime = () => { try { return fs.statSync(report).mtimeMs; } catch { return null; } };
  const before = mtime();
  const treeBefore = cargoStamp(root);
  const proc = spawnSync(opts.command[0], opts.command.slice(1), { cwd: root, shell: false, stdio: 'inherit', timeout: RUN_TIMEOUT_MS, windowsHide: true });
  const treeAfter = cargoStamp(root);
  const after = mtime();
  const rewritten = after !== null && after !== before;
  /** @type {Record<string, {outcome: string, message?: string}>} */
  const tests = {};
  if (rewritten) {
    const crates = cargoCrates(root);
    for (const c of keyCargoCases(parseJUnit(fs.readFileSync(report, 'utf8')), crates, (rel) => readOrNull(path.join(root, rel)))) {
      // The worst outcome of a key wins: a test reported twice (two profiles, a retry) passes only if every report passed.
      const prior = tests[c.key];
      if (prior && (prior.outcome === 'fail' || (prior.outcome === 'skipped' && c.outcome === 'pass'))) continue;
      tests[c.key] = { outcome: c.outcome, ...(c.outcome === 'fail' && c.message ? { message: c.message } : {}) };
    }
  } else opts.log?.(`cargo-outcomes: ${opts.command.join(' ')} exited ${proc.status} and did not rewrite ${slash(path.relative(root, report))}; the record is incomplete`);
  const doc = {
    kind: 'cargo', root: slash(root), report: slash(path.relative(root, report)), finishedAt: new Date().toISOString(),
    treeBefore, treeAfter, complete: rewritten && !opts.partial && !proc.error, tests,
  };
  fs.mkdirSync(path.dirname(out), { recursive: true });
  fs.writeFileSync(out, `${JSON.stringify(doc, null, 1)}\n`);
  if (cargoStamp(root) !== treeAfter) opts.log?.(`cargo-outcomes: writing ${out} changed the stamp of ${root}; put the outcome file where git ignores it, or it is never fresh`);
  return { out, doc, status: proc.status };
}

/**
 * What a recorded cargo run says about one reference: the tests whose key is the reference, or, for a name,
 * a test of that file whose module path ends with it; for a file, every test of the file. testsVerdict decides.
 * @param {any} doc @param {string} ref
 * @returns {{outcome: 'pass'|'fail'|'skipped'|'none', detail?: string}}
 */
export function cargoOutcome(doc, ref) {
  const { file, test } = splitCargoRef(ref);
  const entries = Object.entries(doc?.tests ?? {}).filter(([key]) => (test
    ? key === `${file}::${test}` || (key.startsWith(`${file}::`) && key.endsWith(`::${test}`))
    : key.startsWith(`${file}::`)));
  const verdict = testsVerdict(entries.map(([, t]) => ({ outcome: /** @type {any} */ (t).outcome })));
  if (verdict.outcome === 'fail') {
    const failed = entries.filter(([, t]) => /** @type {any} */ (t).outcome === 'fail');
    const text = failed.map(([key, t]) => `${key}: ${/** @type {any} */ (t).message ?? 'failed'}`).join('\n').split(/\r?\n/);
    return { outcome: 'fail', detail: text.slice(-DETAIL_TAIL_LINES).join('\n') };
  }
  return verdict.detail ? { outcome: verdict.outcome, detail: verdict.detail } : { outcome: verdict.outcome };
}

/**
 * The result of each cargo test evidence entry from the recorded run, for verify. A missing or stale record leaves
 * every entry not run; a reference the fresh record has no test for fails, as a node reference that matches nothing.
 * @param {{id: string, ref: string}[]} evidence @param {{root: string, outcomes: string}} source
 * @returns {{results: Map<string, {outcome: 'pass'|'fail'|'not-run', detail?: string, ranAt?: string, source: 'cargo', report: string}>, note: string|null}}
 */
export function collectCargoResults(evidence, source) {
  /** @type {Map<string, any>} */
  const results = new Map();
  if (!evidence.length) return { results, note: null };
  /** @type {any} */
  let doc = null;
  try { doc = JSON.parse(fs.readFileSync(source.outcomes, 'utf8')); } catch { /* no record */ }
  /** @type {string|null} */
  let current = null;
  try { current = fs.existsSync(source.root) ? cargoStamp(source.root) : null; } catch { /* not computable */ }
  const reason = current === null ? `the cargo root ${slash(source.root)} cannot be stamped` : staleReason(doc, current);
  const report = slash(source.outcomes);
  /** The files the recorded run has tests of. */
  const covered = new Set(Object.keys(doc?.tests ?? {}).map((k) => splitCargoRef(k).file));
  for (const ev of evidence) {
    if (reason) {
      results.set(ev.id, { outcome: 'not-run', detail: `no fresh cargo test record (${report}): ${reason}; record one with node tools/cargo-outcomes.js`, source: 'cargo', report });
      continue;
    }
    const o = cargoOutcome(doc, ev.ref);
    const ranAt = String(doc.finishedAt);
    if (o.outcome === 'none' && !covered.has(splitCargoRef(ev.ref).file)) {
      // A run narrowed to some binaries (-p, --test) says nothing about the files it did not build.
      results.set(ev.id, { outcome: 'not-run', detail: `the recorded cargo run covered no test of ${splitCargoRef(ev.ref).file}`, ranAt, source: 'cargo', report });
    } else if (o.outcome === 'none') results.set(ev.id, { outcome: 'fail', detail: 'the reference matched no test of the cargo run', ranAt, source: 'cargo', report });
    else if (o.outcome === 'skipped') results.set(ev.id, { outcome: 'not-run', detail: o.detail, ranAt, source: 'cargo', report });
    else results.set(ev.id, { outcome: o.outcome, ...(o.detail ? { detail: o.detail } : {}), ranAt, source: 'cargo', report });
  }
  return { results, note: reason };
}

/** @param {string} abs @returns {string|null} */
function readOrNull(abs) {
  try { return fs.readFileSync(abs, 'utf8'); } catch { return null; }
}

function main() {
  const argv = process.argv.slice(2);
  const dash = argv.indexOf('--');
  const own = dash < 0 ? argv : argv.slice(0, dash);
  const command = dash < 0 ? [] : argv.slice(dash + 1);
  /** @type {Record<string, string|boolean>} */
  const o = {};
  for (let i = 0; i < own.length; i++) {
    const a = own[i];
    if (a === '--partial') o.partial = true;
    else if (['--root', '--junit', '--out'].includes(a)) o[a.slice(2)] = own[++i];
    else throw new Error(`unknown option ${a}`);
  }
  const r = recordCargoRun({
    root: String(o.root ?? process.cwd()), ...(o.junit ? { junit: String(o.junit) } : {}), ...(o.out ? { out: String(o.out) } : {}),
    command, partial: o.partial === true, log: (m) => console.error(m),
  });
  const counts = Object.values(r.doc.tests).reduce((/** @type {Record<string, number>} */ acc, /** @type {any} */ t) => ({ ...acc, [t.outcome]: (acc[t.outcome] ?? 0) + 1 }), {});
  console.log(`cargo-outcomes: ${r.out}: complete=${r.doc.complete} ${JSON.stringify(counts)}`);
  process.exitCode = r.doc.complete ? 0 : 1;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
