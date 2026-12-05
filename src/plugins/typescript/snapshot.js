// Schema snapshots, route tables and migration intent from a spec directory the plugin wrote, read from
// the working tree or from a git revision of it. The derivation itself is IR-generic (core/relational-snapshot.js);
// this module only gathers the stored modules and the names their sidecars spell.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { readStoredIr } from "../../core/ir-compact.js";
import { diffSnapshots, queryShapes, routeTable, schemaSnapshot } from "../../core/relational-snapshot.js";

const git = (cwd, args) => execFileSync("git", args, { cwd, encoding: "utf8", maxBuffer: 1 << 30 });

/** Stored modules and sidecars of a spec directory: `{rel: {module, sidecar}}`, at `rev` when given. */
export function readSpec(spec, rev) {
  const out = {};
  if (rev) {
    const top = git(spec, ["rev-parse", "--show-toplevel"]).trim();
    const prefix = path.relative(top, path.resolve(spec)).replaceAll("\\", "/");
    const files = git(top, ["ls-tree", "-r", "--name-only", rev, "--", prefix || "."]).split("\n").filter((f) => f.endsWith(".ir.json"));
    for (const f of files) {
      const rel = (prefix ? f.slice(prefix.length + 1) : f).slice(0, -".ir.json".length);
      const sc = f.replace(/\.ir\.json$/, ".spelling.json");
      let sidecar;
      try {
        sidecar = JSON.parse(git(top, ["show", `${rev}:${sc}`]));
      } catch {}
      out[rel] = { module: readStoredIr(git(top, ["show", `${rev}:${f}`])), sidecar };
    }
    return out;
  }
  const walk = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) walk(p);
      else if (e.name.endsWith(".ir.json")) {
        const rel = path.relative(spec, p).replaceAll("\\", "/").slice(0, -".ir.json".length);
        const sp = p.replace(/\.ir\.json$/, ".spelling.json");
        out[rel] = { module: readStoredIr(fs.readFileSync(p, "utf8")), sidecar: fs.existsSync(sp) ? JSON.parse(fs.readFileSync(sp, "utf8")) : undefined };
      }
    }
  };
  walk(spec);
  return out;
}

/** The spelled names of every sidecar: uid -> name (identifiers and member names). */
export function namesOf(entries) {
  const names = {};
  for (const { sidecar } of Object.values(entries)) Object.assign(names, (sidecar?.ext?.["ts:sidecar"] ?? sidecar)?.names ?? {});
  return names;
}

/** The schema snapshot and route table of a spec directory, at `rev` or in the working tree. */
export function snapshotSpec(spec, rev) {
  const entries = readSpec(spec, rev);
  const modules = Object.keys(entries).sort().map((k) => entries[k].module);
  const names = namesOf(entries);
  return { schema: schemaSnapshot(modules, { names }), routes: routeTable(modules, { names }), queries: queryShapes(modules, { names }) };
}

/** The migration intent between two revisions of a spec directory (`to` absent: the working tree). */
export function migrateSpec(spec, from, to) {
  return diffSnapshots(snapshotSpec(spec, from).schema, snapshotSpec(spec, to).schema);
}
