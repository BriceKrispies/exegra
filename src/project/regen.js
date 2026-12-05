// `exegra regen`: keep a project's sources and its stored spec in step, one file at a time, touching only files
// whose source or spec changed since the manifest was written (docs/project-drivers.md).
//   source changed, spec not  -> lift: the edit is taken back into the spec (a generation-gap edit); the files
//                                that import it are lifted again too
//   spec changed, source not  -> lower: the spec is written out as source
//   both changed              -> conflict, unless the spec already lowers to the new source
//   source missing            -> lower (a checkout that holds only the spec)
// Hand and derived files are held by hash; a changed hash is listed as drift and the manifest takes the new one.
import fs from "node:fs";
import path from "node:path";
import { dirHash, fileSets, readConfig, sha } from "./config.js";
import { readManifest, writeManifest } from "./manifest.js";
import { bytesOf, isDrift, markerDrift, summarise, unliftedMarkdown } from "./markers.js";
import { loadTarget } from "./targets.js";

const read = (p) => (fs.existsSync(p) ? fs.readFileSync(p) : null);

function specHash(target, specDir, file) {
  const parts = target.specFiles(file).map((f) => read(path.join(specDir, f)));
  return parts.some((p) => p === null) ? null : sha(Buffer.concat(parts.flatMap((p) => [p, Buffer.from("\0")])));
}

function copySpec(target, from, to, file) {
  for (const f of target.specFiles(file)) {
    fs.mkdirSync(path.dirname(path.join(to, f)), { recursive: true });
    fs.copyFileSync(path.join(from, f), path.join(to, f));
  }
}

const markerCell = (ms) => `${ms.length}/${bytesOf(ms)}`;

/**
 * One regen pass. With `check`, nothing is written and the result says what would change.
 * Returns {ok, lifted, lowered, conflicts, failed, removed, hand, unchanged, drift, ...}.
 */
export async function regen({ project, check = false, log = () => {} }) {
  const cfg = readConfig(project);
  const target = await loadTarget(cfg.plugin);
  const { context: was, rows: old } = readManifest(cfg.spec);
  const known = [...old.values()].filter((r) => r.producer === cfg.plugin && fs.existsSync(path.join(cfg.spec, target.specFiles(r.path)[0])));
  const sets = fileSets(cfg, known.map((r) => r.path));
  const context = sha([cfg.plugin, cfg.encoding, target.fingerprint(), dirHash(cfg.profile), dirHash(cfg.packs), sha(sets.generated.join("\n"))].join("|"));
  const contextChanged = was !== null && was !== context;
  const session = target.open({ root: cfg.root, profile: cfg.profile, packs: cfg.packs, files: sets.generated, encoding: cfg.encoding });

  const lift = new Set();
  const lower = new Set();
  const conflicts = [];
  const reasons = {};
  const cur = {};
  for (const f of sets.generated) {
    const src = read(path.join(cfg.root, f));
    const source = src && sha(src);
    const spec = specHash(target, cfg.spec, f);
    cur[f] = { source, spec };
    const m = old.get(f);
    const why = (set, r) => (set.add(f), (reasons[f] = r));
    if (!source && !spec) conflicts.push({ file: f, why: "neither source nor spec exists" });
    else if (!source) why(lower, "source missing");
    else if (!m || m.producer !== cfg.plugin) why(lift, m ? `producer was ${m.producer}` : "new");
    else if (!spec) why(lift, "spec missing");
    else {
      const srcChanged = source !== m.source;
      const specChanged = spec !== m.spec;
      if (srcChanged && specChanged) conflicts.push({ file: f, why: "source and spec both changed" });
      else if (srcChanged) why(lift, "source edited");
      else if (specChanged) why(lower, "spec edited");
      else if (contextChanged) why(lift, "plugin, profile, packs or file set changed");
    }
  }
  // a conflict whose spec already lowers to the new source is no conflict
  for (const c of [...conflicts]) {
    if (!cur[c.file].spec || !cur[c.file].source) continue;
    if (sha(session.lower(cfg.spec, c.file)) === cur[c.file].source) {
      conflicts.splice(conflicts.indexOf(c), 1);
      reasons[c.file] = "source and spec changed together";
      lift.add(c.file);
    }
  }
  const conflicted = new Set(conflicts.map((c) => c.file));
  // importers of a changed file are lifted again: their lift reads its types
  const dependentsOf = () => {
    const touched = [...lift, ...lower];
    const live = sets.generated.filter((f) => fs.existsSync(path.join(cfg.root, f)));
    return touched.length ? session.dependents(touched, live).filter((f) => !lift.has(f) && !lower.has(f) && cur[f].source && !conflicted.has(f)) : [];
  };

  const rows = new Map();
  for (const f of sets.generated) if (old.has(f)) rows.set(f, old.get(f));
  const result = { ok: true, lifted: [], lowered: [], conflicts, failed: [], removed: [], hand: [], drift: [], specChanged: [], canonicalised: [], unchanged: 0, check, context: contextChanged ? "changed" : was ? "same" : "new" };

  if (check) {
    const dependents = dependentsOf();
    for (const f of dependents) reasons[f] = "imports a changed file";
    result.unchanged = sets.generated.length - lift.size - lower.size - conflicts.length - dependents.length;
    // plan only: nothing is lifted, lowered or written
    result.lifted = [...lift, ...dependents].sort().map((f) => ({ file: f, why: reasons[f] }));
    result.lowered = [...lower].sort().map((f) => ({ file: f, why: reasons[f] }));
    for (const [p, m] of old) if (m.producer === cfg.plugin && !sets.generated.includes(p)) result.removed.push(p);
    for (const h of [...sets.hand, ...sets.derived.map((d) => d.path)]) {
      const m = old.get(h);
      if (!m || m.source !== sha(fs.readFileSync(path.join(cfg.root, h)))) result.hand.push({ file: h, change: m ? "drift" : "new" });
    }
    result.ok = !conflicts.length;
    result.changes = result.lifted.length + result.lowered.length + result.removed.length + result.hand.length;
    return result;
  }

  // lower first, so lifts of importers see the new sources; a lowered file is lifted back to check the spec edit
  // survives the trip (a spec the source cannot spell is replaced by its canonical form, and listed)
  const census = readCensus(cfg.spec);
  for (const f of [...lower].sort()) {
    const text = session.lower(cfg.spec, f);
    const p = path.join(cfg.root, f);
    fs.mkdirSync(path.dirname(p), { recursive: true });
    fs.writeFileSync(p, text);
    result.lowered.push({ file: f, why: reasons[f], markers: markerCell(session.markers(cfg.spec, f)) });
    cur[f].source = sha(text);
  }
  const dependents = dependentsOf();
  for (const f of dependents) reasons[f] = "imports a changed file";
  result.unchanged = sets.generated.length - lift.size - lower.size - conflicts.length - dependents.length;
  for (const f of [...dependents, ...lower]) lift.add(f);
  if (lift.size) {
    const tmp = path.join(cfg.state, "regen-lift");
    fs.rmSync(tmp, { recursive: true, force: true });
    log(`regen: lifting ${lift.size} file(s)`);
    const r = session.lift([...lift].sort(), tmp, log);
    for (const x of r.files) {
      const f = x.file;
      if (!x.ok) {
        result.failed.push({ file: f, why: x.why });
        continue;
      }
      const before = cur[f].spec ? session.markers(cfg.spec, f) : [];
      const after = session.markers(tmp, f);
      const d = markerDrift(before, after);
      const newSpec = specHash(target, tmp, f);
      const changed = newSpec !== cur[f].spec;
      if (lower.has(f)) {
        // compared by content: an encoding's table keys need not survive a hand edit of the stored text
        if (changed && (!session.specContent || session.specContent(tmp, f) !== session.specContent(cfg.spec, f))) result.canonicalised.push(f);
      } else {
        const entry = { file: f, why: reasons[f], specChanged: changed, markers: markerCell(after) };
        if (cur[f].spec && (isDrift(d) || d.moved.length)) {
          entry.growth = bytesOf(after) - bytesOf(before);
          result.drift.push({ file: f, ...d, growth: entry.growth });
        }
        result.lifted.push(entry);
        if (changed) result.specChanged.push(f);
      }
      copySpec(target, tmp, cfg.spec, f);
      census[f] = r.rows[f];
      rows.set(f, { path: f, producer: cfg.plugin, source: cur[f].source, spec: newSpec, markers: markerCell(after) });
    }
    fs.rmSync(tmp, { recursive: true, force: true });
  }

  // paths that left the generated set: their spec files go
  for (const [p, m] of old) {
    if (m.producer !== cfg.plugin || sets.generated.includes(p)) continue;
    result.removed.push(p);
    delete census[p];
    for (const f of target.specFiles(p)) fs.rmSync(path.join(cfg.spec, f), { force: true });
  }
  for (const h of [...sets.hand.map((p) => ({ path: p, producer: "hand" })), ...sets.derived.map((d) => ({ path: d.path, producer: `derived:${d.tool}` }))]) {
    const source = sha(fs.readFileSync(path.join(cfg.root, h.path)));
    const m = old.get(h.path);
    if (!m) result.hand.push({ file: h.path, producer: h.producer, change: "new" });
    else if (m.source !== source || m.producer !== h.producer) result.hand.push({ file: h.path, producer: h.producer, change: "drift" });
    rows.set(h.path, { path: h.path, producer: h.producer, source, spec: "-", markers: "-" });
  }

  result.ok = !conflicts.length && !result.failed.length;
  result.changes = result.lifted.length + result.lowered.length + result.removed.length + result.hand.length;
  // a failed lift keeps the file's old row, so the next pass tries again; a lowered file records what was written
  for (const f of [...conflicts.map((c) => c.file), ...result.failed.map((x) => x.file)]) {
    if (lower.has(f)) rows.set(f, { path: f, producer: cfg.plugin, source: cur[f].source, spec: cur[f].spec, markers: "-" });
    else if (old.has(f)) rows.set(f, old.get(f));
    else rows.delete(f);
  }
  writeManifest(cfg.spec, result.ok ? context : (was ?? "-"), rows);
  writeCensus(cfg.spec, session, census);
  writeUnlifted(cfg, target, session, sets);
  return result;
}

function readCensus(specDir) {
  const f = path.join(specDir, "census.json");
  return fs.existsSync(f) ? JSON.parse(fs.readFileSync(f, "utf8")).files ?? {} : {};
}
function writeCensus(specDir, session, rows) {
  const clean = Object.fromEntries(Object.entries(rows).filter(([, v]) => v));
  fs.writeFileSync(path.join(specDir, "census.json"), JSON.stringify(sortKeys(session.censusDocument(clean)), null, 2) + "\n");
}
const sortKeys = (v) => (Array.isArray(v) ? v.map(sortKeys) : v && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, sortKeys(v[k])])) : v);

/** The unlifted report over the stored spec: reports/unlifted.json and UNLIFTED.md. */
export function writeUnlifted(cfg, target, session, sets) {
  const byFile = {};
  for (const f of sets.generated) if (specHash(target, cfg.spec, f)) byFile[f] = session.markers(cfg.spec, f);
  const s = summarise(byFile, (f) => sets.area[f]);
  fs.mkdirSync(cfg.reports, { recursive: true });
  fs.writeFileSync(path.join(cfg.reports, "unlifted.json"), JSON.stringify(sortKeys({ ...s, markers: byFile }), null, 1) + "\n");
  fs.writeFileSync(path.join(cfg.reports, "UNLIFTED.md"), unliftedMarkdown(s));
  return s;
}

/** Run regen, then again whenever a source or spec file changes. Resolves never; stop the process to end it. */
export async function watch({ project, log, onPass }) {
  const cfg = readConfig(project);
  let timer;
  let running = false;
  let again = false;
  const pass = async () => {
    if (running) return void (again = true);
    running = true;
    try {
      onPass(await regen({ project, log }));
    } catch (e) {
      log(`regen: ${e.message}`);
    }
    running = false;
    if (again) (again = false), pass();
  };
  const state = path.resolve(cfg.state);
  const kick = (dir) => (_e, name) => {
    const p = name ? path.resolve(dir, String(name)) : dir;
    if (p.startsWith(state) || /[\\/](node_modules|\.git)[\\/]/.test(p) || p.endsWith("manifest.tsv") || p.endsWith("census.json")) return;
    clearTimeout(timer);
    timer = setTimeout(pass, 300);
  };
  await pass();
  for (const dir of [...new Set([cfg.root, cfg.spec])].filter((d) => fs.existsSync(d))) fs.watch(dir, { recursive: true }, kick(dir));
  log(`regen: watching ${cfg.root}`);
  return new Promise(() => {});
}
