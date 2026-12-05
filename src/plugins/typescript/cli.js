// `exegra ts <command>`: the TypeScript plugin's command line (the compiler contract in docs/plugins/typescript.md).
//   ts lift   --root <dir> --files <list> [--profile <dir>] [--packs <dir>] --out <spec-dir> [--encoding compact|canonical] [--max-ir-bytes <n>]
//   ts lower  --spec <spec-dir> [--profile <dir>] [--packs <dir>] --out <dir>
//   ts census --root <dir> --files <list> [--profile <dir>] [--packs <dir>] [--out <file.json>] [--max-ir-bytes <n>]
//   ts swap   --root <dir> --files <list> [--profile <dir>] [--packs <dir>] [--cwd <dir>] -- <test command...>
//   ts mine   --root <dir> --files <list> [--packs <dir>] --out <profile.json>
//   ts snapshot --spec <spec-dir> [--rev <rev>] [--out <file.json>]
//   ts migrate  --spec <spec-dir> --from <rev> [--to <rev>] [--out <file.json>]
//   ts version
// Each command prints one JSON line on stdout; progress goes to stderr. Exit 0 ok, 1 failed, 2 usage.
import fs from "node:fs";
import path from "node:path";

const USAGE = "exegra ts lift|lower|census|swap|mine|snapshot|migrate|version [options]; see docs/plugins/typescript.md";

function parse(args) {
  const opts = {};
  const rest = [];
  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (a === "--") {
      rest.push(...args.slice(i + 1));
      break;
    }
    if (a.startsWith("--")) {
      const next = args[i + 1];
      if (next === undefined || next.startsWith("--")) opts[a.slice(2)] = true;
      else (opts[a.slice(2)] = next), i++;
    } else rest.push(a);
  }
  return { opts, rest };
}

const abs = (p) => (p ? path.resolve(p) : undefined);
const readList = (file) =>
  fs
    .readFileSync(file, "utf8")
    .split(/\r?\n/)
    .map((l) => l.trim().replaceAll("\\", "/"))
    .filter(Boolean);

/** The size guard's threshold: --max-ir-bytes, 0 to turn it off. */
function maxBytes(opts, dflt) {
  if (opts["max-ir-bytes"] === undefined) return dflt;
  const n = Number(opts["max-ir-bytes"]);
  if (!Number.isInteger(n) || n < 0) throw Object.assign(new Error("--max-ir-bytes is a whole number of bytes"), { usage: true });
  return n;
}

function need(opts, ...keys) {
  const missing = keys.filter((k) => !opts[k]);
  if (missing.length) throw Object.assign(new Error(`missing --${missing.join(", --")}`), { usage: true });
}

/** Run one `ts` command; returns the exit code. */
export async function runTs(args, { out = (s) => process.stdout.write(s), log = (s) => process.stderr.write(`${s}\n`) } = {}) {
  const [cmd, ...more] = args;
  const { opts, rest } = parse(more);
  const print = (v) => out(`${JSON.stringify(v)}\n`);
  try {
    const ts = await import("./index.js");
    switch (cmd) {
      case "version":
        print(ts.version());
        return 0;
      case "lift": {
        need(opts, "root", "files", "out");
        const encoding = opts.encoding ?? "compact";
        ts.checkEncoding(encoding);
        const max = maxBytes(opts, ts.MAX_IR_BYTES);
        const r = ts.liftCommand({ root: abs(opts.root), files: readList(opts.files), profileDir: abs(opts.profile), packsDir: abs(opts.packs), out: abs(opts.out), encoding, log });
        const ir = { encoding, ...ts.irSizeReport(r.files, max) };
        const ok = !r.failed.length && !ir.oversized.length;
        print({ ok, command: "lift", files: r.files.length, failed: r.failed, totals: r.census.totals, ir, notLossless: r.files.filter((f) => !f.lossless).map((f) => f.file) });
        return ok ? 0 : 1;
      }
      case "lift-part": {
        // one tsconfig group of `ts lift`, in its own process; writes its census rows to --part
        need(opts, "root", "files", "out", "part");
        const r = ts.liftFiles({ root: abs(opts.root), files: readList(opts.files), profileDir: abs(opts.profile), packsDir: abs(opts.packs), programRoots: opts.roots ? readList(opts.roots) : undefined, out: abs(opts.out), encoding: opts.encoding ?? "compact", log });
        fs.writeFileSync(abs(opts.part), JSON.stringify({ rows: r.rows, files: r.files, failed: r.failed }));
        return 0;
      }
      case "lower": {
        need(opts, "spec", "out");
        const r = ts.lowerSpec({ spec: abs(opts.spec), profileDir: abs(opts.profile), packsDir: abs(opts.packs), out: abs(opts.out), log });
        print({ ok: true, command: "lower", files: r.files.length });
        return 0;
      }
      case "census": {
        need(opts, "root", "files");
        const { runCensus, summarise } = await import("./census.js");
        const profile = ts.startRun({ root: abs(opts.root), profileDir: abs(opts.profile), packsDir: abs(opts.packs) });
        const max = maxBytes(opts, ts.MAX_IR_BYTES);
        const rows = runCensus(readList(opts.files), { formatters: profile.formatters, log });
        if (opts.out) fs.writeFileSync(abs(opts.out), ts.canonicalJson(rows));
        log(summarise(rows, max));
        const lines = rows.reduce((n, r) => n + r.lines, 0);
        const ir = ts.irSizeReport(rows.filter((r) => r.irBytes !== undefined), max);
        print({ ok: !ir.oversized.length, command: "census", files: rows.length, lines, exactFiles: rows.filter((r) => r.exact).length, exactLines: rows.reduce((n, r) => n + r.exactLines, 0), ir });
        return ir.oversized.length ? 1 : 0;
      }
      case "swap": {
        need(opts, "root", "files");
        if (!rest.length) throw Object.assign(new Error("give the test command after --"), { usage: true });
        const { swapTest } = await import("./swap.js");
        const profile = ts.startRun({ root: abs(opts.root), profileDir: abs(opts.profile), packsDir: abs(opts.packs) });
        const r = swapTest(readList(opts.files), { cwd: abs(opts.cwd) ?? abs(opts.root), command: rest, formatters: profile.formatters });
        print({ ok: r.changed.length === 0, command: "swap", ...r });
        return r.changed.length ? 1 : 0;
      }
      case "mine": {
        need(opts, "root", "files", "out");
        const { mineFiles } = await import("./mine-files.js");
        const doc = mineFiles({ root: abs(opts.root), files: readList(opts.files), packsDir: abs(opts.packs), id: opts.id ?? "project" });
        fs.writeFileSync(abs(opts.out), ts.canonicalJson(doc));
        print({ ok: true, command: "mine", rules: doc.ext["ts:compressor"].rules.length });
        return 0;
      }
      case "snapshot": {
        need(opts, "spec");
        const { snapshotSpec } = await import("./snapshot.js");
        const snap = snapshotSpec(abs(opts.spec), typeof opts.rev === "string" ? opts.rev : undefined);
        if (opts.out) fs.writeFileSync(abs(opts.out), ts.canonicalJson(snap));
        print({ ok: true, command: "snapshot", tables: Object.keys(snap.schema.tables).length, enums: Object.keys(snap.schema.enums).length, routes: snap.routes.items.length, queries: snap.queries.items.length, unresolved: snap.schema.unresolved.length });
        return 0;
      }
      case "migrate": {
        need(opts, "spec", "from");
        const { migrateSpec } = await import("./snapshot.js");
        const m = migrateSpec(abs(opts.spec), opts.from, typeof opts.to === "string" ? opts.to : undefined);
        if (opts.out) fs.writeFileSync(abs(opts.out), ts.canonicalJson(m));
        print({ ok: true, command: "migrate", from: m.attrs.from, to: m.attrs.to, steps: m.attrs.steps.length });
        return 0;
      }
      default:
        throw Object.assign(new Error(cmd ? `unknown ts command ${cmd}` : "give a ts command"), { usage: true });
    }
  } catch (e) {
    print({ ok: false, command: cmd ?? null, error: e.message, ...(e.usage ? { usage: USAGE } : {}) });
    if (!e.usage) log(String(e.stack));
    return e.usage ? 2 : 1;
  }
}
