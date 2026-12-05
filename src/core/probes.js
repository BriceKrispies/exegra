// Probes (docs/fidelity.md, "Probes"): a probe binds a modelled quantity, a reading of a resource, to a reading
// taken from the running system. This module is the registry of readings Exegra knows how to take, with whether each
// is deterministic for a fixed build and input, and the validation rules of `probe` entities. Pure and
// deterministic: taking a reading is tools/measure.js's.

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */

/**
 * The readings of the registry. `deterministic`: two runs of one build on one input give the same value.
 * `component`: where the reading is taken in Exegra itself (a probe of another system names its own component).
 * @type {Readonly<Record<string, {unit: string, deterministic: boolean, doc: string}>>}
 */
export const PROBE_READINGS = Object.freeze({
  'lean-heap-peak': {
    unit: 'B',
    deterministic: true,
    doc: "The most bytes the Lean core's allocator has obtained from the system since the instance started (dlmalloc max_footprint, exegra_heap_peak in formal/wasm/glue.c).",
  },
  'lean-heap-in-use': {
    unit: 'B',
    deterministic: true,
    doc: "The bytes the Lean core's allocator has handed out and not taken back (dlmalloc uordblks, exegra_heap_in_use).",
  },
  'lean-linear-memory': {
    unit: 'B',
    deterministic: true,
    doc: "The size of the Lean core's WebAssembly memory. It grows in emscripten's geometric steps and never shrinks, so it over-states the peak by up to the last step.",
  },
  'js-heap-used': {
    unit: 'B',
    deterministic: false,
    doc: "V8's heapUsed for the measuring process: it depends on when the garbage collector last ran.",
  },
  'process-rss': {
    unit: 'B',
    deterministic: false,
    doc: 'The resident set of the measuring process: it depends on the allocator, the page size and shared libraries.',
  },
});

/** The readings of a modelled resource a probe can compare with. */
export const MODEL_READINGS = Object.freeze(['held', 'max-held']);

const DECIMAL_RE = /^(0|[1-9][0-9]*)(\.[0-9]+)?$/;

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);

/**
 * A probe's comparison as data: `{exact: true}` or `{tolerance: [num, den]}` (an exact decimal as a fraction), or
 * null when it is malformed.
 * @param {any} c
 * @returns {{exact: true} | {exact: false, tolerance: [bigint, bigint], text: string} | null}
 */
export function probeComparison(c) {
  if (c === 'exact') return { exact: true };
  if (!isObj(c) || typeof c.tolerance !== 'string' || !DECIMAL_RE.test(c.tolerance)) return null;
  const [whole, frac = ''] = c.tolerance.split('.');
  const digits = frac.replace(/^\./, '');
  return { exact: false, tolerance: [BigInt(whole + digits), 10n ** BigInt(digits.length)], text: c.tolerance };
}

/**
 * Whether a measured value agrees with a prediction under a comparison, in exact arithmetic: equal for `exact`;
 * `|m − p| ≤ tol · m` otherwise. Values are integers (bytes, units); a non-integer never agrees.
 * @param {{exact: true} | {exact: false, tolerance: [bigint, bigint]}} cmp @param {number} measured @param {number} predicted
 */
export function agrees(cmp, measured, predicted) {
  if (!Number.isInteger(measured) || !Number.isInteger(predicted)) return false;
  if (cmp.exact) return measured === predicted;
  const m = BigInt(measured);
  const p = BigInt(predicted);
  const diff = m > p ? m - p : p - m;
  const [num, den] = cmp.tolerance;
  return diff * den <= num * (m < 0n ? -m : m);
}

/**
 * The relative error |m − p| / m as a decimal text with six places, or null when m is 0.
 * @param {number} measured @param {number} predicted
 */
export function relativeError(measured, predicted) {
  if (!measured) return null;
  return (Math.abs(measured - predicted) / Math.abs(measured)).toFixed(6);
}

/**
 * The validation diagnostics of the specification's probes.
 * @param {Model} model
 * @returns {Diagnostic[]}
 */
export function checkProbes(model) {
  /** @type {Diagnostic[]} */
  const out = [];
  const add = (/** @type {Entity} */ p, /** @type {string} */ code, /** @type {string} */ message) =>
    out.push(/** @type {Diagnostic} */ ({ severity: 'error', code, message, entityId: p.id }));
  const resources = new Set((model.byKind.resource ?? []).map((r) => r.id));
  for (const p of model.byKind.probe ?? []) {
    const d = /** @type {any} */ (p.data);
    const reading = PROBE_READINGS[d.reads];
    if (!reading) add(p, 'probe.reads-unknown', `Probe "${p.id}" reads "${d.reads}", which is not a reading of the registry (${Object.keys(PROBE_READINGS).join(', ')}).`);
    if (d.component !== undefined && !(model.entities.get(d.component)?.kind === 'component'))
      add(p, 'probe.component-unknown', `Probe "${p.id}" is taken at "${d.component}", which is not a component.`);
    if (!isObj(d.models)) add(p, 'probe.resource-unknown', `Probe "${p.id}" states no modelled quantity ("models": {resource, reading}).`);
    else {
      if (!resources.has(d.models.resource)) add(p, 'probe.resource-unknown', `Probe "${p.id}" models resource "${d.models.resource}", which the specification does not declare.`);
      if (!MODEL_READINGS.includes(d.models.reading)) add(p, 'probe.reading-unknown', `Probe "${p.id}" models the reading "${d.models.reading}" of its resource; it must be one of ${MODEL_READINGS.join(', ')}.`);
    }
    if (d.deterministic === true && reading && !reading.deterministic)
      add(p, 'probe.deterministic', `Probe "${p.id}" is declared deterministic, but the reading "${d.reads}" is not: ${reading.doc}`);
    if (d.comparison !== undefined && !probeComparison(d.comparison))
      add(p, 'probe.comparison', `Probe "${p.id}" has the comparison ${JSON.stringify(d.comparison)}; it must be "exact" or {"tolerance": "<exact decimal>"}.`);
  }
  return out;
}
