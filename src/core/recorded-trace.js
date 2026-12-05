// Recorded traces from outside Exegra: a file of observed events with times, read as data.
//
// Two uses (docs/simulation.md, "Replaying a recorded trace" and "Trace workloads"):
//   - a `replays` claim and `exegra replay` deliver the rows one at a time through the behaviours
//     (src/core/replay.js) and report the first divergence;
//   - a workload of kind `trace` turns the rows into the scenario's explicit input steps, so the engine
//     runs recorded arrivals instead of a generated arrival process.
//
// A file is named with the sha-256 of its text (`digest`), like other recorded evidence: a missing file, or one
// whose digest is not the declared one, is never read as the recording the specification names.
//
// Pure apart from the reader the shell registers (setTraceReader): no reader (the browser bundle) means no
// recorded trace can be read, which every caller reports as undecided, never as a pass.

import { sha256Hex } from './sha256.js';
import { durationIn } from './time-units.js';

/**
 * @typedef {{index:number, time:number, event:string, payload:Record<string, any>, states?:Record<string, string>, untimed?:boolean, run?:string, measures?:Record<string, number>}} TraceRow
 * @typedef {{file:string, digest?:string}} TraceRef
 * @typedef {{ok:true, file:string, digest:string, rows:TraceRow[], header?:Record<string, any>} | {ok:false, file:string, reason:'no-reader'|'missing'|'unreadable'|'unstamped'|'changed'|'malformed', digest?:string, explanation:string}} LoadedTrace
 */

/** @type {((file: string) => string|null)|null} */
let reader = null;

/**
 * Register how recorded trace files are read: `read(file)` returns the text, or null when there is no such file.
 * The command line registers a reader relative to the specification's directory; tests register their own.
 * @param {((file: string) => string|null)|null} read
 */
export function setTraceReader(read) { reader = read; }

/** The digest a trace file is named with: `sha256:<hex>` of its text, line endings normalised. @param {string} text */
export const traceDigest = (text) => `sha256:${sha256Hex(text.replace(/\r\n/g, '\n'))}`;

const isObj = (/** @type {unknown} */ v) => !!v && typeof v === 'object' && !Array.isArray(v);

/**
 * The rows of a recorded trace: JSON Lines (one object per line, blank lines skipped) or one JSON array. Each row
 * has `event` (or `id`), a time `time` (or `t`, or `seq`; its position when none), an optional `payload` object and
 * an optional `states` object (behaviour id -> the state it is in after the event). A row ordered only by `seq` or
 * its position is marked `untimed`: its number orders it but is not a time, so a replay does not check its timing.
 * A row may name the recorded `run` it belongs to (a file of exegra measure holds many) and carry `measures`, probe
 * id -> a reading taken after the event (docs/fidelity.md, "Recording"). A row `{header: {...}}` describes the
 * recording (tool, build, date) and is returned as `header`, not as a row.
 * @param {string} text
 * @returns {{rows: TraceRow[], problems: string[], header?: Record<string, any>}}
 */
export function parseRecordedTrace(text) {
  /** @type {string[]} */
  const problems = [];
  /** @type {{value: any, where: string}[]} */
  let items = [];
  const trimmed = text.trim();
  if (trimmed.startsWith('[')) {
    try {
      const arr = JSON.parse(trimmed);
      items = arr.map((/** @type {any} */ value, /** @type {number} */ i) => ({ value, where: `row ${i}` }));
    } catch (e) { problems.push(`the file is not a JSON array: ${/** @type {Error} */ (e).message}`); }
  } else {
    text.split(/\r?\n/).forEach((line, i) => {
      if (!line.trim()) return;
      try { items.push({ value: JSON.parse(line), where: `line ${i + 1}` }); } catch { problems.push(`line ${i + 1} is not JSON`); }
    });
  }
  /** @type {TraceRow[]} */
  const rows = [];
  /** @type {Record<string, any>|undefined} */
  let header;
  for (const { value: r, where } of items) {
    if (!isObj(r)) { problems.push(`${where} is not an object`); continue; }
    if (isObj(r.header) && r.event === undefined && r.id === undefined) {
      if (header) problems.push(`${where} is a second header`);
      else header = r.header;
      continue;
    }
    const event = typeof r.event === 'string' ? r.event : typeof r.id === 'string' ? r.id : null;
    if (!event) { problems.push(`${where} names no event`); continue; }
    const t = r.time ?? r.t ?? r.seq ?? rows.length;
    if (typeof t !== 'number' || !Number.isFinite(t) || t < 0) { problems.push(`${where} has no time that is a number of at least 0`); continue; }
    if (r.payload !== undefined && !isObj(r.payload)) { problems.push(`${where}: payload is not an object`); continue; }
    if (r.states !== undefined && !(isObj(r.states) && Object.values(r.states).every((s) => typeof s === 'string'))) { problems.push(`${where}: states is not an object of state names`); continue; }
    if (r.measures !== undefined && !(isObj(r.measures) && Object.values(r.measures).every((v) => typeof v === 'number' && Number.isFinite(v)))) { problems.push(`${where}: measures is not an object of numbers`); continue; }
    if (r.run !== undefined && typeof r.run !== 'string') { problems.push(`${where}: run is not a string`); continue; }
    /** @type {TraceRow} */
    const row = { index: rows.length, time: t, event, payload: r.payload ?? {} };
    if (r.states) row.states = r.states;
    if (r.measures) row.measures = r.measures;
    if (typeof r.run === 'string') row.run = r.run;
    if (r.time === undefined && r.t === undefined) row.untimed = true;
    rows.push(row);
  }
  return header ? { rows, problems, header } : { rows, problems };
}

/**
 * Read and check the recorded trace a specification names.
 * @param {TraceRef|any} ref
 * @returns {LoadedTrace}
 */
export function loadRecordedTrace(ref) {
  const file = isObj(ref) && typeof ref.file === 'string' ? ref.file : '';
  if (!file) return { ok: false, file, reason: 'malformed', explanation: 'The trace is named as {"file": path, "digest": "sha256:<hex>"}.' };
  if (!reader) return { ok: false, file, reason: 'no-reader', explanation: `The recorded trace ${file} cannot be read here (no file access); run it from the command line.` };
  /** @type {string|null} */
  let text;
  try { text = reader(file); } catch (e) { return { ok: false, file, reason: 'unreadable', explanation: `The recorded trace ${file} could not be read: ${/** @type {Error} */ (e).message}` }; }
  if (text === null) return { ok: false, file, reason: 'missing', explanation: `The recorded trace ${file} does not exist.` };
  const digest = traceDigest(text);
  if (typeof ref.digest !== 'string') return { ok: false, file, reason: 'unstamped', digest, explanation: `The recorded trace ${file} is named without its digest; state "digest": "${digest}" if this is the recording meant.` };
  if (ref.digest !== digest) return { ok: false, file, reason: 'changed', digest, explanation: `The recorded trace ${file} has changed: its digest is ${digest}, but the specification names ${ref.digest}.` };
  const { rows, problems, header } = parseRecordedTrace(text);
  if (problems.length) return { ok: false, file, reason: 'malformed', digest, explanation: `The recorded trace ${file} is malformed: ${problems.slice(0, 5).join('; ')}${problems.length > 5 ? `; ${problems.length - 5} more` : ''}.` };
  return header ? { ok: true, file, digest, rows, header } : { ok: true, file, digest, rows };
}

/**
 * The rows as events of the specification. Without `eventMap` a row's event is an event id. With it, only the rows
 * whose recorded event it maps are kept (the others are counted in `skipped`): a value is an event id, or
 * `{event, fields?: {<field>: <recorded payload field>}, payload?: {<field>: literal}}`, where `fields` keeps and
 * renames only the fields it names (the whole recorded payload otherwise) and `payload` adds constants.
 * @param {TraceRow[]} rows @param {any} [eventMap]
 * @returns {{rows: TraceRow[], skipped: number, problems: string[]}}
 */
export function mapTraceRows(rows, eventMap) {
  if (eventMap === undefined || eventMap === null) return { rows, skipped: 0, problems: [] };
  if (!isObj(eventMap)) return { rows: [], skipped: 0, problems: ['eventMap is not an object'] };
  /** @type {string[]} */
  const problems = [];
  for (const [k, v] of Object.entries(eventMap)) {
    if (typeof v === 'string') continue;
    if (!isObj(v) || typeof v.event !== 'string') problems.push(`eventMap "${k}" names no event`);
    else if (v.fields !== undefined && !(isObj(v.fields) && Object.values(v.fields).every((f) => typeof f === 'string'))) problems.push(`eventMap "${k}": fields is not an object of field names`);
    else if (v.payload !== undefined && !isObj(v.payload)) problems.push(`eventMap "${k}": payload is not an object`);
  }
  if (problems.length) return { rows: [], skipped: 0, problems };
  /** @type {TraceRow[]} */
  const out = [];
  let skipped = 0;
  for (const r of rows) {
    if (!Object.hasOwn(eventMap, r.event)) { skipped++; continue; }
    const m = eventMap[r.event];
    /** @type {Record<string, any>} */
    let payload;
    if (typeof m === 'string') payload = { ...r.payload };
    else {
      payload = {};
      if (m.fields) { for (const [to, from] of Object.entries(m.fields)) if (Object.hasOwn(r.payload, from)) payload[to] = r.payload[from]; }
      else Object.assign(payload, r.payload);
      if (m.payload) Object.assign(payload, m.payload);
    }
    out.push({ ...r, event: typeof m === 'string' ? m : m.event, payload });
  }
  return { rows: out, skipped, problems: [] };
}

/**
 * A recorded trace changed on purpose, for a negative: `{drop: i}`, `{swap: [i, j]}`, `{replace: {index, event?,
 * payload?}}` (payload fields merged over the row's), `{insert: {index, event, payload?, time?}}` (before row
 * `index`, at its time unless `time` is given) or `{shift: {index, by}}` (the row's time moved by `by`, order kept).
 * Indices are of the mapped rows, from 0.
 * @param {TraceRow[]} rows @param {any} m
 * @returns {{ok: true, rows: TraceRow[], text: string} | {ok: false, explanation: string}}
 */
export function mutateTrace(rows, m) {
  const n = rows.length;
  const at = (/** @type {any} */ i) => Number.isInteger(i) && i >= 0 && i < n;
  const out = rows.map((r) => ({ ...r, payload: { ...r.payload } }));
  if (!isObj(m)) return { ok: false, explanation: 'a mutation is an object' };
  if (m.drop !== undefined) {
    if (!at(m.drop)) return { ok: false, explanation: `drop ${JSON.stringify(m.drop)} is not a row index below ${n}` };
    out.splice(m.drop, 1);
    return { ok: true, rows: renumber(out), text: `row ${m.drop} (${rows[m.drop].event}) dropped` };
  }
  if (m.swap !== undefined) {
    if (!Array.isArray(m.swap) || m.swap.length !== 2 || !at(m.swap[0]) || !at(m.swap[1]) || m.swap[0] === m.swap[1]) return { ok: false, explanation: `swap ${JSON.stringify(m.swap)} is not two different row indices below ${n}` };
    const [i, j] = m.swap;
    const a = out[i], b = out[j];
    out[i] = { ...b, time: a.time };
    out[j] = { ...a, time: b.time };
    return { ok: true, rows: renumber(out), text: `rows ${i} (${a.event}) and ${j} (${b.event}) swapped` };
  }
  if (m.replace !== undefined) {
    const r = m.replace;
    if (!isObj(r) || !at(r.index)) return { ok: false, explanation: `replace needs an index below ${n}` };
    if (r.event !== undefined && typeof r.event !== 'string') return { ok: false, explanation: 'replace: event is not an event id' };
    if (r.payload !== undefined && !isObj(r.payload)) return { ok: false, explanation: 'replace: payload is not an object' };
    const row = out[r.index];
    out[r.index] = { ...row, event: r.event ?? row.event, payload: { ...row.payload, ...(r.payload ?? {}) } };
    return { ok: true, rows: out, text: `row ${r.index} replaced${r.event ? ` by ${r.event}` : ''}${r.payload ? ` with ${JSON.stringify(r.payload)}` : ''}` };
  }
  if (m.insert !== undefined) {
    const r = m.insert;
    if (!isObj(r) || !(Number.isInteger(r.index) && r.index >= 0 && r.index <= n) || typeof r.event !== 'string') return { ok: false, explanation: `insert needs an index up to ${n} and an event` };
    if (r.payload !== undefined && !isObj(r.payload)) return { ok: false, explanation: 'insert: payload is not an object' };
    const time = typeof r.time === 'number' ? r.time : r.index < n ? rows[r.index].time : n ? rows[n - 1].time : 0;
    out.splice(r.index, 0, { index: r.index, time, event: r.event, payload: { ...(r.payload ?? {}) } });
    return { ok: true, rows: renumber(out), text: `${r.event} inserted before row ${r.index}` };
  }
  if (m.shift !== undefined) {
    const r = m.shift;
    if (!isObj(r) || !at(r.index) || typeof r.by !== 'number' || !Number.isFinite(r.by) || r.by === 0) return { ok: false, explanation: `shift needs an index below ${n} and a non-zero number by` };
    const time = out[r.index].time + r.by;
    if (time < 0) return { ok: false, explanation: `shift moves row ${r.index} before time 0` };
    out[r.index] = { ...out[r.index], time };
    return { ok: true, rows: out, text: `row ${r.index} (${rows[r.index].event}) shifted by ${r.by} to ${time}` };
  }
  return { ok: false, explanation: 'a mutation is one of drop, swap, replace, insert or shift' };
}

/** @param {TraceRow[]} rows */
const renumber = (rows) => rows.map((r, i) => ({ ...r, index: i }));

/**
 * The model with each workload of kind `trace` its scenario names lowered into explicit input steps of the scenario:
 * one step per mapped row before the horizon, at the row's time (`unit` gives the unit of the recorded times; the
 * scenario's base unit when absent; `origin` is subtracted first), with the row's payload and, as an open
 * workload's arrivals have, `request` (or `requestField`) = "<workload>#<n>" unless the row carries one. The engine
 * already takes explicit inputs, so nothing below the lowering changes. Throws when a recorded trace cannot be read.
 * @param {import('./types.js').Model} model @param {string} scenarioId
 * @returns {import('./types.js').Model}
 */
export function lowerTraceWorkloads(model, scenarioId) {
  const sc = model.entities.get(scenarioId);
  if (!sc || sc.kind !== 'scenario' || !Array.isArray(sc.data.workloads)) return model;
  const traced = sc.data.workloads.filter((/** @type {any} */ w) => typeof w === 'string' && model.entities.get(w)?.kind === 'workload' && model.entities.get(w)?.data.kind === 'trace');
  if (!traced.length) return model;
  const sdata0 = /** @type {any} */ (sc.data);
  const baseUnit = typeof sdata0.timeUnit === 'string' ? sdata0.timeUnit : 'us';
  const horizon = sdata0.horizon === undefined ? null : durationIn(sdata0.horizon, baseUnit, `${scenarioId}.horizon`);
  /** @type {{at: number, event: string, payload: Record<string, any>}[]} */
  const added = [];
  for (const wid of traced) {
    const w = /** @type {any} */ (model.entities.get(wid)).data;
    const loaded = loadRecordedTrace({ file: w.file, digest: w.digest });
    if (!loaded.ok) throw new Error(`Workload "${wid}": ${loaded.explanation}`);
    const mapped = mapTraceRows(loaded.rows, w.eventMap);
    if (mapped.problems.length) throw new Error(`Workload "${wid}": ${mapped.problems.join('; ')}.`);
    const origin = typeof w.origin === 'number' ? w.origin : 0;
    const field = typeof w.requestField === 'string' ? w.requestField : 'request';
    let n = 0;
    for (const r of mapped.rows) {
      const t = r.time - origin;
      if (t < 0) throw new Error(`Workload "${wid}": row ${r.index} is before the origin ${origin}.`);
      const at = typeof w.unit === 'string' ? durationIn(`${t} ${w.unit}`, baseUnit, `${wid} row ${r.index}`) : t;
      if (!Number.isInteger(at)) throw new Error(`Workload "${wid}": row ${r.index} is at ${t}, not a whole number of ${baseUnit}; give the recorded unit.`);
      if (horizon !== null && at >= horizon) continue;
      const payload = { ...r.payload };
      if (!Object.hasOwn(payload, field)) payload[field] = `${wid}#${n}`;
      n++;
      added.push({ at, event: r.event, payload });
    }
  }
  const sdata = { ...sdata0, workloads: sdata0.workloads.filter((/** @type {any} */ w) => !traced.includes(w)), steps: [...(Array.isArray(sdata0.steps) ? sdata0.steps : []), ...added] };
  const entities = new Map(model.entities);
  entities.set(scenarioId, { ...sc, data: sdata });
  return { ...model, entities };
}

/**
 * The rows of a recording grouped by `run`, in the order each run first appears, each run's rows re-indexed from 0.
 * Rows without a run form one run named "" (a file of one recording).
 * @param {TraceRow[]} rows
 * @returns {{run: string, rows: TraceRow[]}[]}
 */
export function splitRuns(rows) {
  /** @type {Map<string, TraceRow[]>} */
  const by = new Map();
  for (const r of rows) {
    const k = r.run ?? '';
    if (!by.has(k)) by.set(k, []);
    /** @type {TraceRow[]} */ (by.get(k)).push(r);
  }
  return [...by].map(([run, rs]) => ({ run, rows: rs.map((r, i) => ({ ...r, index: i })) }));
}
