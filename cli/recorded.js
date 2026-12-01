// The recorded facts claims are evaluated with: the Lean theorem checks of the lean-theorem claims, the tree
// stamps, and the measurement files metric claims are calibrated by.

import { createHash } from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { createWorkspace } from '../tools/workspace.js';
import { theoremRequests } from '../src/core/claims.js';
import { checkTheorems, resolveLeanPackages, LeanPackagesError } from '../tools/lean-theorems.js';
import { currentStamps } from '../tools/tree-stamp.js';
import { CliError } from './context.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Diagnostic} Diagnostic */

/**
 * The Lean packages the project's project.jsonc declares (leanPackages), read once per command.
 * @param {any} ctx
 * @returns {Record<string, import('../tools/lean-theorems.js').LeanPackage>}
 */
export function leanPackagesFor(ctx) {
  if (ctx.leanPackages) return ctx.leanPackages;
  try {
    ctx.leanPackages = resolveLeanPackages(createWorkspace(ctx.specs).projectConfig(ctx.projectName));
  } catch (err) {
    if (err instanceof LeanPackagesError) throw new CliError(err.code, `${ctx.projectName}/project.jsonc: ${err.message}`);
    throw err;
  }
  return ctx.leanPackages;
}

/** The current stamps (tools/tree-stamp.js), with the source hash of each Lean package the project declares. @param {any} ctx */
export function stampsFor(ctx) {
  return currentStamps(ctx.repoRoot, leanPackagesFor(ctx));
}

/**
 * The theorem checks of the model's lean-theorem claims: checked now by Lean when it is installed
 * (tools/lean-theorems.js), merged over the recorded ones; the recorded ones alone otherwise, or
 * when EXEGRA_NO_LEAN=1. A claim that names a Lean package of the project is checked in that package
 * (project.jsonc leanPackages) and recorded under "<package>:<theorem>". Returns the merged map and
 * whether Lean ran. Recorded checks carry the hash of the sources they ran on (formal/, or the package's);
 * claim evaluation compares it with the current sources and reads a check of other sources as stale,
 * so a kept record never proves a claim about changed sources.
 * @param {Model} model @param {any} recorded @param {any} ctx
 * @returns {{theorems: Record<string, any>, checked: boolean}}
 */
export function leanTheoremChecks(model, recorded, ctx) {
  const log = ctx.log;
  const prior = recorded && typeof recorded === 'object' && recorded.theorems && typeof recorded.theorems === 'object' ? recorded.theorems : {};
  const requests = theoremRequests(model);
  if (!requests.length) return { theorems: prior, checked: false };
  if (process.env.EXEGRA_NO_LEAN === '1') {
    log?.('lean: not checked (EXEGRA_NO_LEAN=1); the recorded checks are kept and are stale wherever their sources changed since');
    return { theorems: prior, checked: false };
  }
  /** @type {Map<string, typeof requests>} */
  const groups = new Map();
  for (const q of requests) {
    const k = q.package ?? '';
    groups.set(k, [...(groups.get(k) ?? []), q]);
  }
  const packages = groups.size > 1 || !groups.has('') ? leanPackagesFor(ctx) : {};
  /** @type {Record<string, any>} */
  const fresh = {};
  let checked = false;
  for (const [name, group] of [...groups].sort(([a], [b]) => a.localeCompare(b))) {
    const where = name ? `Lean package "${name}"` : 'formal/';
    if (name && !Object.hasOwn(packages, name)) {
      log?.(`lean: ${group.length} theorem(s) of package "${name}" not checked: ${ctx.projectName}/project.jsonc declares no such Lean package (leanPackages)`);
      continue;
    }
    log?.(`lean: checking ${group.length} theorem(s) in ${where}`);
    const r = checkTheorems(group.map(({ package: _p, ...q }) => q), name ? { package: packages[name] } : {});
    if (!r.available) {
      log?.(`lean: ${where} not checked, the recorded checks are kept and are stale wherever its sources changed since (${r.reason.split(/\r?\n/)[0]})`);
      continue;
    }
    checked = true;
    for (const [thm, rec] of Object.entries(r.results)) fresh[name ? `${name}:${thm}` : thm] = rec;
  }
  return { theorems: { ...prior, ...fresh }, checked };
}

/** The recorded results with fresh Lean theorem checks applied. @param {Model} model @param {any} recorded @param {any} ctx */
export function withLean(model, recorded, ctx) {
  const { theorems, checked } = leanTheoremChecks(model, recorded, ctx);
  if (!checked) return withMeasurements(model, recorded ?? undefined, ctx);
  return withMeasurements(model, { ...(recorded && typeof recorded === 'object' ? recorded : {}), theorems }, ctx);
}

/**
 * The recorded results with the measurement files that metric claims' calibrations name (calibratedBy), read now
 * relative to the specification's directory: the content digest (sha256 of the text with LF line ends) and the
 * parsed JSON, or why the file cannot be read. Never written back to results.json.
 * @param {Model} model @param {any} recorded @param {any} ctx
 */
export function withMeasurements(model, recorded, ctx) {
  /** @type {Set<string>} */
  const files = new Set();
  for (const c of model.byKind.claim ?? []) {
    const cals = c.data.evaluate?.calibratedBy;
    if (Array.isArray(cals)) for (const cal of cals) if (typeof cal?.measurement === 'string') files.add(cal.measurement);
  }
  if (!files.size) return recorded;
  /** @type {string|null} */
  let dir = null;
  try {
    dir = path.dirname(ctx.projectName === null ? path.resolve(String(ctx.values.spec)) : createWorkspace(ctx.specs).specFile(ctx.projectName));
  } catch { /* every measurement then reads as missing */ }
  /** @type {Record<string, any>} */
  const measurements = {};
  for (const file of [...files].sort()) {
    try {
      if (dir === null) throw new Error('the specification has no directory');
      const text = fs.readFileSync(path.resolve(dir, file), 'utf8').replace(/\r\n/g, '\n');
      measurements[file] = { digest: `sha256:${createHash('sha256').update(text).digest('hex')}`, value: JSON.parse(text) };
    } catch (err) {
      const e = /** @type {any} */ (err);
      measurements[file] = { missing: e?.code === 'ENOENT' ? 'no such file' : String(e?.message ?? e) };
    }
  }
  return { ...(recorded && typeof recorded === 'object' ? recorded : {}), measurements };
}
