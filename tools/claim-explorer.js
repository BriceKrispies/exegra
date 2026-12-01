// Runs the explorations claim evaluation asks for (src/core/claims/exploration.js, EX-22): each trace claim on each
// of its scenarios that has other runs than the scripted one, with the explorer `exegra prove` uses, under a state
// budget and a wall-clock limit per call. Calls run in worker threads (tools/claim-explorer-worker.js), so a call
// over its time limit is stopped by terminating its worker. Results are cached on disk by the call's digest and
// the build of the Lean core, so a second evaluation of an unchanged model explores nothing.

import { createHash } from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Worker } from 'node:worker_threads';
import { fileURLToPath } from 'node:url';
import { explorationJobs, EXPLORE_MAX_STATES } from '../src/core/claims/exploration.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/claims/exploration.js').ExploreJob} ExploreJob */
/** @typedef {import('../src/core/claims/exploration.js').ExploreResult} ExploreResult */

const HERE = path.dirname(fileURLToPath(import.meta.url));
const WASM = path.join(HERE, '..', 'src', 'engine', 'lean', 'exegra-lean.wasm');
const WORKER = new URL('./claim-explorer-worker.js', import.meta.url);

/** The wall-clock limit of one explorer call, in milliseconds. */
export const EXPLORE_TIMEOUT_MS = 10000;

/** Where results are cached: EXEGRA_CACHE_DIR, else the user's cache directory. */
function cacheDir() {
  const root = process.env.EXEGRA_CACHE_DIR ? path.resolve(process.env.EXEGRA_CACHE_DIR)
    : process.platform === 'win32' && process.env.LOCALAPPDATA ? path.join(process.env.LOCALAPPDATA, 'exegra', 'cache')
      : path.join(process.env.XDG_CACHE_HOME || path.join(os.homedir(), '.cache'), 'exegra');
  return path.join(root, 'claim-explore');
}

/** The build of the Lean core: a result made by another build is never reused. */
function engineBuild() {
  try {
    const st = fs.statSync(WASM);
    return createHash('sha256').update(`${st.size}:${st.mtimeMs}:`).update(fs.readFileSync(WASM)).digest('hex').slice(0, 32);
  } catch {
    return null;
  }
}

/** @param {string} file */
function readJson(file) {
  try { return JSON.parse(fs.readFileSync(file, 'utf8')); } catch { return null; }
}

/** @param {string} file @param {any} value */
function writeAtomic(file, value) {
  const tmp = `${file}.${process.pid}.tmp`;
  fs.writeFileSync(tmp, JSON.stringify(value));
  fs.renameSync(tmp, file);
}

/**
 * Run explorer calls in a pool of worker threads, each under the time limit.
 * @param {ExploreJob[]} jobs @param {{timeoutMs: number, workers: number, log?: (m: string) => void}} opts
 * @returns {Promise<Map<string, ExploreResult>>}
 */
async function runJobs(jobs, opts) {
  /** @type {Map<string, ExploreResult>} */
  const out = new Map();
  let next = 0;
  let done = 0;
  const lane = async () => {
    /** @type {Worker|null} */
    let w = null;
    while (next < jobs.length) {
      const job = jobs[next++];
      if (!w) w = new Worker(WORKER);
      const worker = w;
      const t0 = Date.now();
      /** @type {ExploreResult} */
      const r = await new Promise((resolve) => {
        const timer = setTimeout(() => { cleanup(); resolve({ verdict: 'incomplete', reason: 'time', states: null, timeoutMs: opts.timeoutMs }); }, opts.timeoutMs);
        const onMsg = (/** @type {any} */ m) => {
          cleanup();
          if (!m.ok) return resolve({ verdict: 'error', error: String(m.error) });
          const first = m.value?.results?.[0];
          resolve(first ? { ...first, maxStates: job.args.maxStates } : { verdict: 'error', error: 'the explorer returned no result' });
        };
        const onErr = (/** @type {any} */ e) => { cleanup(); resolve({ verdict: 'error', error: String(e?.message ?? e) }); };
        const cleanup = () => { clearTimeout(timer); worker.off('message', onMsg); worker.off('error', onErr); };
        worker.on('message', onMsg);
        worker.on('error', onErr);
        worker.postMessage({ fn: job.fn, args: job.args });
      });
      if (r.reason === 'time' || r.verdict === 'error') { await worker.terminate(); w = null; }
      r.ms = Date.now() - t0;
      out.set(job.key, r);
      done++;
      if (opts.log && done % 25 === 0) opts.log(`explore: ${done} of ${jobs.length} calls`);
    }
    if (w) await w.terminate();
  };
  await Promise.all(Array.from({ length: Math.max(1, Math.min(opts.workers, jobs.length)) }, lane));
  return out;
}

/**
 * The explorations a model's trace claims need, from the cache or run now.
 * @param {Model} model
 * @param {{maxStates?: number, timeoutMs?: number, workers?: number, claims?: string[]|null, log?: (m: string) => void}} [opts]
 * @returns {Promise<import('../src/core/claims/qualify.js').ExplorationInput>}
 */
export async function exploreClaims(model, opts = {}) {
  const maxStates = opts.maxStates ?? EXPLORE_MAX_STATES;
  const timeoutMs = opts.timeoutMs ?? EXPLORE_TIMEOUT_MS;
  const jobs = explorationJobs(model, { maxStates, claims: opts.claims ?? null });
  /** @type {Record<string, ExploreResult>} */
  const results = {};
  if (!jobs.length) return { results, maxStates, timeoutMs };
  const build = engineBuild();
  const dir = cacheDir();
  if (build) fs.mkdirSync(dir, { recursive: true });
  const fileOf = (/** @type {ExploreJob} */ j) => path.join(dir, `${createHash('sha256').update(`${build}\n${j.key}`).digest('hex')}.json`);
  /** @type {ExploreJob[]} */
  const missing = [];
  for (const j of jobs) {
    const hit = build ? readJson(fileOf(j)) : null;
    // A call stopped by a shorter time limit than this one is run again.
    if (hit && !(hit.reason === 'time' && (hit.timeoutMs ?? 0) < timeoutMs)) results[j.key] = hit;
    else missing.push(j);
  }
  if (missing.length) {
    opts.log?.(`explore: ${missing.length} explorer call(s) for claims whose scenarios have other runs (${jobs.length - missing.length} cached; budget ${maxStates} states, ${timeoutMs} ms each)`);
    const ran = await runJobs(missing, { timeoutMs, workers: opts.workers ?? Math.max(1, Math.min(4, Math.floor(os.availableParallelism() / 2))), log: opts.log });
    for (const j of missing) {
      const r = /** @type {ExploreResult} */ (ran.get(j.key));
      results[j.key] = r;
      if (build) writeAtomic(fileOf(j), r);
    }
  }
  return { results, maxStates, timeoutMs };
}

/** The command-line options that set the budget. */
export const EXPLORE_OPTIONS = {
  'explore-max-states': { type: /** @type {const} */ ('string') },
  'explore-timeout': { type: /** @type {const} */ ('string') },
  'no-explore': { type: /** @type {const} */ ('boolean') },
};

/**
 * The explorations for a command: none with --no-explore (the claims with other runs then read as not explored).
 * @param {Model} model @param {any} ctx @param {string[]|null} [claims] only these claims (and what they model)
 * @returns {Promise<import('../src/core/claims/qualify.js').ExplorationInput|null>}
 */
export async function explorationsFor(model, ctx, claims = null) {
  const v = ctx.values ?? {};
  if (v['no-explore'] === true) return null;
  const num = (/** @type {any} */ x, /** @type {string} */ name) => {
    if (x === undefined) return undefined;
    const n = Number(x);
    if (!Number.isInteger(n) || n < 1) throw new Error(`--${name} must be a whole number of at least 1.`);
    return n;
  };
  const maxStates = num(v['explore-max-states'], 'explore-max-states');
  const secs = num(v['explore-timeout'], 'explore-timeout');
  return exploreClaims(model, { maxStates, timeoutMs: secs === undefined ? undefined : secs * 1000, claims, log: ctx.log });
}
