// `exegra conform`: does a project's spec account for its code? (docs/project-drivers.md)
//   roundtrip     lift every file afresh and lower it: the source comes back byte for byte
//   spec          the stored spec lowers to the sources, the manifest covers every file, hand files match their hash
//   validate      every module and sidecar passes Exegra's validator (the fresh lift, and the stored spec)
//   census        tier lines per file and area, and the share of code the spec models
//   unlifted      the marker set of the fresh lift, and drift against the stored spec's markers
//   differential  each configured test command, run with the lowered files swapped in, has the same outcomes
// The report is JSON (machine-readable) with an optional markdown view. Nothing here knows a project.
import fs from "node:fs";
import path from "node:path";
import { fileSets, readConfig, sha } from "./config.js";
import { readManifest } from "./manifest.js";
import { isDrift, markerDrift, summarise, unliftedMarkdown } from "./markers.js";
import { loadTarget } from "./targets.js";

export const CHECKS = ["roundtrip", "spec", "validate", "census", "unlifted", "differential"];
export const REPORT_VERSION = "1.0.0";

const firstDiff = (a, b) => {
  const A = a.split("\n");
  const B = b.split("\n");
  let i = 0;
  while (i < A.length && i < B.length && A[i] === B[i]) i++;
  return `line ${i + 1}: ${JSON.stringify((A[i] ?? "").slice(0, 100))} -> ${JSON.stringify((B[i] ?? "").slice(0, 100))}`;
};

const hasSpec = (target, dir, f) => target.specFiles(f).every((x) => fs.existsSync(path.join(dir, x)));

/** Run the conformance checks; returns the report object. */
export async function conform({ project, checks, files: only, strict, log = () => {} }) {
  const cfg = readConfig(project);
  const target = await loadTarget(cfg.plugin);
  const sets = fileSets(cfg);
  const want = new Set(checks ?? cfg.conform.checks ?? CHECKS);
  for (const c of want) if (!CHECKS.includes(c)) throw Object.assign(new Error(`unknown check ${c}; checks are ${CHECKS.join(", ")}`), { usage: true });
  const isStrict = strict ?? cfg.conform.strict;
  const files = only ? sets.generated.filter((f) => only.includes(f)) : sets.generated;
  const session = target.open({ root: cfg.root, profile: cfg.profile, packs: cfg.packs, files: sets.generated, encoding: cfg.encoding });
  const t0 = Date.now();
  const out = { report: "exegra-conform", version: REPORT_VERSION, plugin: target.version(), project: path.basename(cfg.file), files: files.length, checks: {} };
  const timed = (name, fn) => {
    if (!want.has(name)) return;
    const t = Date.now();
    log(`conform: ${name}`);
    try {
      out.checks[name] = { ran: true, ...fn() };
    } catch (e) {
      out.checks[name] = { ran: false, ok: false, summary: `error: ${e.message}` };
    }
    out.checks[name].seconds = Math.round((Date.now() - t) / 1000);
    log(`conform: ${name}: ${out.checks[name].ok ? "ok" : "FAILED"}: ${out.checks[name].summary}`);
  };

  const work = path.join(cfg.state, "conform");
  const fresh = path.join(work, "spec");
  let lifted;
  const needLift = ["roundtrip", "validate", "census", "unlifted"].some((c) => want.has(c));
  if (needLift) {
    fs.rmSync(work, { recursive: true, force: true });
    log(`conform: lifting ${files.length} file(s)`);
    const t = Date.now();
    lifted = session.lift(files, fresh, log);
    out.liftSeconds = Math.round((Date.now() - t) / 1000);
  }
  const liftedOk = lifted ? lifted.files.filter((x) => x.ok).map((x) => x.file) : [];

  timed("roundtrip", () => {
    const pass = [];
    const fail = lifted.files.filter((x) => !x.ok).map((x) => ({ file: x.file, why: `lift: ${x.why}` }));
    for (const f of liftedOk) {
      const src = fs.readFileSync(path.join(cfg.root, f), "utf8");
      let low;
      try {
        low = session.lower(fresh, f);
      } catch (e) {
        fail.push({ file: f, why: `lower: ${e.message}` });
        continue;
      }
      if (low === src) pass.push(f);
      else fail.push({ file: f, why: firstDiff(src, low) });
    }
    return { ok: !fail.length, summary: `${pass.length} of ${files.length} files round-trip`, pass, fail };
  });

  timed("spec", () => {
    const { rows } = readManifest(cfg.spec);
    if (!rows.size) return { ok: false, summary: `no manifest under ${cfg.spec}; run exegra regen` };
    const pass = [];
    const fail = [];
    for (const f of files) {
      const m = rows.get(f);
      if (!m || m.producer !== cfg.plugin) fail.push({ file: f, why: m ? `producer ${m.producer}` : "not in the manifest" });
      else if (!hasSpec(target, cfg.spec, f)) fail.push({ file: f, why: "spec files missing" });
      else {
        const low = session.lower(cfg.spec, f);
        const src = fs.readFileSync(path.join(cfg.root, f), "utf8");
        if (low === src) pass.push(f);
        else fail.push({ file: f, why: `stored spec lowers differently: ${firstDiff(src, low)}` });
      }
    }
    const drift = [];
    for (const h of [...sets.hand, ...sets.derived.map((d) => d.path)]) {
      const m = rows.get(h);
      const now = sha(fs.readFileSync(path.join(cfg.root, h)));
      if (!m) drift.push({ file: h, why: "not in the manifest" });
      else if (m.source !== now) drift.push({ file: h, why: "hash differs from the manifest" });
    }
    const stray = [...rows.values()].filter((r) => r.producer === cfg.plugin && !sets.generated.includes(r.path)).map((r) => r.path);
    const ok = !fail.length && !stray.length && (!isStrict || !drift.length);
    return { ok, summary: `${pass.length} of ${files.length} stored modules lower to their source; ${sets.hand.length + sets.derived.length} hand/derived, ${drift.length} drifted${stray.length ? `; ${stray.length} manifest rows for files no longer in the set` : ""}`, pass, fail, drift, stray };
  });

  timed("validate", () => {
    const fail = [];
    const v = session.validate(fresh, liftedOk);
    for (const [f, findings] of Object.entries(v)) if (findings.length) fail.push({ file: f, spec: "lifted", why: findings.slice(0, 3).join("; "), findings: findings.length });
    const stored = files.filter((f) => hasSpec(target, cfg.spec, f));
    const vs = stored.length ? session.validate(cfg.spec, stored) : {};
    for (const [f, findings] of Object.entries(vs)) if (findings.length) fail.push({ file: f, spec: "stored", why: findings.slice(0, 3).join("; "), findings: findings.length });
    return { ok: !fail.length, summary: `${liftedOk.length} lifted and ${stored.length} stored modules validated; ${fail.length} with findings`, fail };
  });

  timed("census", () => {
    const doc = session.censusDocument(lifted.rows);
    const byArea = {};
    for (const [f, r] of Object.entries(doc.files)) {
      const a = (byArea[sets.area[f]] ??= { files: 0, lines: {}, modelled: 0, total: 0 });
      a.files++;
      a.modelled += r.modelled;
      a.total += r.total;
      for (const [t, n] of Object.entries(r.lines)) a.lines[t] = (a.lines[t] ?? 0) + n;
    }
    const t = doc.totals;
    const share = t.total ? Math.round((1000 * t.modelled) / t.total) / 10 : 0;
    fs.writeFileSync(path.join(work, "census.json"), `${JSON.stringify(doc, null, 2)}\n`);
    return { ok: true, summary: `${t.files} files, ${t.total} lines: ${Object.entries(t.lines).map(([k, n]) => `${k} ${n}`).join(", ")}; modelled ${share}%`, totals: t, byArea, perFile: Object.fromEntries(Object.entries(doc.files).map(([f, r]) => [f, r.lines])) };
  });

  timed("unlifted", () => {
    const byFile = {};
    const drift = [];
    for (const f of liftedOk) {
      byFile[f] = session.markers(fresh, f);
      if (hasSpec(target, cfg.spec, f)) {
        const d = markerDrift(session.markers(cfg.spec, f), byFile[f]);
        if (isDrift(d)) drift.push({ file: f, edited: d.edited.length, removed: d.removed.length, added: d.added.length });
      }
    }
    const s = summarise(byFile, (f) => sets.area[f]);
    fs.writeFileSync(path.join(work, "UNLIFTED.md"), unliftedMarkdown(s));
    const ok = !isStrict || !drift.length;
    return { ok, summary: `${s.totals.markers} markers in ${s.totals.files} files (${s.totals.bytes} bytes); ${drift.length} files drift from the stored spec`, ...s, drift, markers: Object.fromEntries(Object.entries(byFile).filter(([, m]) => m.length).map(([f, ms]) => [f, ms.map((m) => ({ id: m.id, kind: m.kind, syntax: m.ref.syntax, hash: m.ref.hash, bytes: m.ref.bytes }))])) };
  });

  timed("differential", () => {
    if (!cfg.differential.length) return { ok: true, ran: false, summary: "no differential commands configured" };
    const runs = [];
    for (const d of cfg.differential) {
      const list = files.filter((f) => !d.areas || d.areas.includes(sets.area[f]));
      log(`conform: differential ${d.name}: ${list.length} file(s)`);
      const r = session.differential(list, { cwd: d.cwd, command: d.command });
      runs.push({ name: d.name, ok: r.ok, swapped: r.swapped, skipped: r.skipped, compared: r.compared, original: r.original, lowered: r.lowered, changed: r.changed, ...(r.tail ? { tail: r.tail } : {}) });
    }
    return { ok: runs.every((r) => r.ok), summary: runs.map((r) => `${r.name}: ${r.swapped} swapped, ${r.compared} tests compared, ${r.changed.length} changed`).join("; "), runs };
  });

  out.ok = Object.values(out.checks).every((c) => c.ok);
  out.seconds = Math.round((Date.now() - t0) / 1000);
  return out;
}

/** The report as markdown: one row per check, then every failing file. */
export function conformMarkdown(r) {
  const L = ["# Conform report", "", `${r.files} files; plugin ${r.plugin.implementation ?? r.plugin.id ?? "?"} at ${String(r.plugin.commit ?? "").slice(0, 10)}; ${r.seconds}s.`, "", "| check | result | summary |", "|---|---|---|"];
  for (const [k, c] of Object.entries(r.checks)) L.push(`| ${k} | ${c.ran === false ? "not run" : c.ok ? "ok" : "failed"} | ${String(c.summary).replaceAll("|", "/")} |`);
  for (const [k, c] of Object.entries(r.checks)) {
    const bad = [...(c.fail ?? []), ...(c.drift ?? []).filter((d) => d.why)];
    if (bad.length) L.push("", `## ${k}`, "", ...bad.slice(0, 200).map((f) => `- ${f.file}: ${f.why}`));
  }
  return `${L.join("\n")}\n`;
}
