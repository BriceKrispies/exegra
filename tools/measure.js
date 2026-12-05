// exegra measure (docs/fidelity.md, "Recording"): run the engine call of each scenario alone on a fresh instance of
// the Lean core and record what it read and wrote and what the probes read, as rows of the recorded-trace format
// (src/core/recorded-trace.js) with a `measures` member.
//
// Per run (one scenario, optionally with faults), repeated `repeat` times:
//   1. the engine input is derived (in Lean, on whatever instance is loaded: derivation is not measured);
//   2. the instance is dropped (resetLean) and a fresh one started, so its allocator starts from the runtime's
//      initialisation;
//   3. one engine.run call is made with exactly that input text; the probes are read after it returns.
// A probe the registry marks deterministic must read the same value on every repeat; a run where it does not is
// reported (measure.nondeterministic) and not recorded.
//
// Rows of one run, in order (times are row numbers within the run: the recording has no meaningful clock):
//   engine-call-started  {inputBytes}            the UTF-8 bytes of the request the core received
//   engine-call-replied  {outputBytes, steps, hiddenSteps, values, stringBytes}
//                                                the UTF-8 bytes of its reply, the trace's step count, the steps the
//                                                reply does not list (all of them when the output is metrics only, else
//                                                0), the number of JSON values in the reply and the UTF-8 bytes of its
//                                                strings and keys (the Lean core holds the trace as one object per value)
//   engine-call-finished measures: {<probe>: <reading>}
//
// Impure: it runs the Lean core and reads the process's memory. The command is in cli/measure-commands.js.

import { initLean, resetLean, leanReadings, callText } from '../src/core/lean.js';
import { scenarioInputText } from '../src/core/engine.js';
import { PROBE_READINGS } from '../src/core/probes.js';
import fs from 'node:fs';

export const MEASURE_TOOL = 'exegra-measure';

/**
 * The build of the Lean core now: the link key of src/engine/lean/build-info.json (it changes with any source,
 * flag or toolchain change of the core), or null when it is not built. A recording names it, and a fidelity claim
 * compares it with the current one.
 * @returns {string|null}
 */
export function leanBuild() {
  try {
    const info = JSON.parse(fs.readFileSync(new URL('../src/engine/lean/build-info.json', import.meta.url), 'utf8'));
    return typeof info.linkKey === 'string' ? info.linkKey : typeof info.key === 'string' ? info.key : null;
  } catch {
    return null;
  }
}
export const MEASURE_VERSION = 1;

const utf8 = new TextEncoder();

/**
 * The shape of a JSON value: how many values it holds (itself included) and the UTF-8 bytes of its strings and
 * object keys. Read from the reply after the call, so it does not touch the measured heap.
 * @param {any} v @returns {{values: number, stringBytes: number}}
 */
export function jsonShape(v) {
  let values = 0;
  let stringBytes = 0;
  const stack = [v];
  while (stack.length) {
    const x = stack.pop();
    values++;
    if (Array.isArray(x)) stack.push(...x);
    else if (x && typeof x === 'object') for (const [k, y] of Object.entries(x)) { stringBytes += utf8.encode(k).length; stack.push(y); }
    else if (typeof x === 'string') stringBytes += utf8.encode(x).length;
  }
  return { values, stringBytes };
}

/**
 * The readings of the registry after one call, by reading id (null for one this build cannot take).
 * @param {{heapUsed: number, rss: number}} mem
 * @returns {Record<string, number|null>}
 */
function readingsNow(mem) {
  const lean = leanReadings();
  return {
    'lean-heap-peak': lean?.heapPeak ?? null,
    'lean-heap-in-use': lean?.heapInUse ?? null,
    'lean-linear-memory': lean?.linearMemory ?? null,
    'js-heap-used': mem.heapUsed,
    'process-rss': mem.rss,
  };
}

/**
 * Measure one run: `repeat` fresh-instance engine calls of one input text.
 * @param {string} inputText
 * @param {number} repeat
 * @param {() => {heapUsed: number, rss: number}} memoryUsage
 * @returns {{ok: true, inputBytes: number, outputBytes: number, steps: number|null, hiddenSteps: number, outcome: string|null, values: number, stringBytes: number, readings: Record<string, number|null>, repeats: Record<string, (number|null)[]>}
 *   | {ok: false, reason: 'refused'|'nondeterministic', explanation: string, repeats?: Record<string, (number|null)[]>}}
 */
export function measureInput(inputText, repeat, memoryUsage) {
  const request = `{"fn":"engine.run","args":${inputText}}`;
  /** @type {Record<string, (number|null)[]>} */
  const repeats = Object.fromEntries(Object.keys(PROBE_READINGS).map((k) => [k, []]));
  let outputBytes = 0;
  /** @type {number|null} */
  let steps = null;
  let hiddenSteps = 0;
  /** @type {string|null} */
  let outcome = null;
  let shape = { values: 0, stringBytes: 0 };
  for (let i = 0; i < repeat; i++) {
    resetLean();
    initLean();
    const r = callText('engine.run', inputText);
    if (!r.ok) return { ok: false, reason: 'refused', explanation: r.error };
    const now = readingsNow(memoryUsage());
    for (const k of Object.keys(repeats)) repeats[k].push(now[k]);
    outputBytes = utf8.encode(`{"ok":${r.text}}`).length;
    if (i === 0) {
      try {
        const t = JSON.parse(r.text);
        shape = jsonShape(t);
        steps = Array.isArray(t.steps) ? t.steps.length : typeof t.stepsTaken === 'number' ? t.stepsTaken : null;
        // A reply that does not list its steps (output metrics only) still took them: the core folded each one.
        hiddenSteps = Array.isArray(t.steps) ? 0 : (steps ?? 0);
        outcome = typeof t.outcome === 'string' ? t.outcome : null;
      } catch { /* a reply that is not JSON has no step count */ }
    }
  }
  for (const [k, vs] of Object.entries(repeats)) {
    if (PROBE_READINGS[k].deterministic && new Set(vs).size > 1)
      return { ok: false, reason: 'nondeterministic', explanation: `The deterministic reading ${k} differed between repeats: ${vs.join(', ')}.`, repeats };
  }
  /** @type {Record<string, number|null>} */
  const readings = {};
  // A nondeterministic reading is recorded as the median of its repeats; a deterministic one is the same on all.
  for (const [k, vs] of Object.entries(repeats)) {
    const xs = vs.filter((v) => typeof v === 'number').sort((a, b) => a - b);
    readings[k] = xs.length ? xs[Math.floor((xs.length - 1) / 2)] : null;
  }
  return { ok: true, inputBytes: utf8.encode(request).length, outputBytes, steps, hiddenSteps, outcome, values: shape.values, stringBytes: shape.stringBytes, readings, repeats };
}

/**
 * Measure scenarios of a model. `runs` lists {id, scenario, faults}; `probes` the readings to record (default all).
 * Returns the rows to write and what was not recorded.
 * @param {import('../src/core/types.js').Model} model
 * @param {{id: string, scenario: string, faults?: string[]}[]} runs
 * @param {{repeat?: number, probes?: string[], memoryUsage?: () => {heapUsed: number, rss: number}}} [opts]
 */
export function measureRuns(model, runs, opts = {}) {
  initLean();
  const repeat = opts.repeat ?? 3;
  const probes = opts.probes ?? Object.keys(PROBE_READINGS);
  const memoryUsage = opts.memoryUsage ?? (() => process.memoryUsage());
  /** @type {any[]} */
  const rows = [];
  /** @type {{run: string, reason: string, explanation: string}[]} */
  const skipped = [];
  /** @type {Record<string, any>} */
  const repeatsByRun = {};
  for (const run of runs) {
    const input = scenarioInputText(model, run.scenario, run.faults);
    if (!input.ok) { skipped.push({ run: run.id, reason: 'not-lowered', explanation: input.error }); continue; }
    const m = measureInput(input.text, repeat, memoryUsage);
    if (!m.ok) { skipped.push({ run: run.id, reason: m.reason, explanation: m.explanation }); continue; }
    /** @type {Record<string, number>} */
    const measures = {};
    for (const p of probes) { const v = m.readings[p]; if (typeof v === 'number') measures[p] = v; }
    rows.push({ run: run.id, time: 0, event: 'engine-call-started', payload: { inputBytes: m.inputBytes } });
    rows.push({ run: run.id, time: 1, event: 'engine-call-replied', payload: { outputBytes: m.outputBytes, steps: m.steps ?? 0, hiddenSteps: m.hiddenSteps, values: m.values, stringBytes: m.stringBytes } });
    rows.push({ run: run.id, time: 2, event: 'engine-call-finished', measures });
    repeatsByRun[run.id] = Object.fromEntries(probes.map((p) => [p, m.repeats[p]]));
  }
  resetLean();
  return { rows, skipped, repeats: repeatsByRun, repeat };
}

/**
 * The header row of a recording.
 * @param {{build: string|null, date: string, repeat: number, projects: string[], node: string}} h
 */
export function measureHeader(h) {
  return { header: { tool: MEASURE_TOOL, version: MEASURE_VERSION, build: h.build, node: h.node, date: h.date, repeat: h.repeat, projects: h.projects } };
}
