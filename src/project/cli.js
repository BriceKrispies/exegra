// `exegra regen` and `exegra conform` (docs/project-drivers.md). Each prints one JSON line on stdout; progress
// goes to stderr. Exit 0 ok, 1 failed, 2 usage.
//   regen   --project <config> [--check] [--watch]
//   conform --project <config> [--checks a,b] [--files <list>] [--strict] [--report <file.json>] [--markdown <file.md>]
import fs from "node:fs";
import path from "node:path";

const USAGE = "exegra regen --project <config> [--check] [--watch] | exegra conform --project <config> [--checks a,b] [--files <list>] [--strict] [--report <json>] [--markdown <md>]";

function parse(args) {
  const opts = {};
  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (!a.startsWith("--")) throw Object.assign(new Error(`unexpected argument ${a}`), { usage: true });
    const next = args[i + 1];
    if (next === undefined || next.startsWith("--")) opts[a.slice(2)] = true;
    else (opts[a.slice(2)] = next), i++;
  }
  return opts;
}

const short = (r) => ({
  ok: r.ok,
  command: "regen",
  check: r.check,
  context: r.context,
  lifted: r.lifted.length,
  lowered: r.lowered.length,
  unchanged: r.unchanged,
  specChanged: r.specChanged,
  canonicalised: r.canonicalised,
  removed: r.removed,
  conflicts: r.conflicts,
  failed: r.failed,
  hand: r.hand,
  drift: r.drift,
  files: { lifted: r.lifted.map((x) => `${x.file} (${x.why})`), lowered: r.lowered.map((x) => `${x.file} (${x.why})`) },
});

/** Run `regen` or `conform`; returns the exit code. */
export async function runProject(cmd, args, { out = (s) => process.stdout.write(s), log = (s) => process.stderr.write(`${s}\n`) } = {}) {
  const print = (v) => out(`${JSON.stringify(v)}\n`);
  try {
    const opts = parse(args);
    if (!opts.project || opts.project === true) throw Object.assign(new Error("give --project <config>"), { usage: true });
    if (cmd === "regen") {
      const { regen, watch } = await import("./regen.js");
      if (opts.watch) {
        await watch({ project: opts.project, log, onPass: (r) => print(short(r)) });
        return 0;
      }
      const r = await regen({ project: opts.project, check: !!opts.check, log });
      print(short(r));
      return !r.ok || (opts.check && r.changes) ? 1 : 0;
    }
    if (cmd === "conform") {
      const { conform, conformMarkdown } = await import("./conform.js");
      const files = typeof opts.files === "string" ? fs.readFileSync(opts.files, "utf8").split(/\r?\n/).map((l) => l.trim().replaceAll("\\", "/")).filter(Boolean) : undefined;
      const checks = typeof opts.checks === "string" ? opts.checks.split(",") : undefined;
      const r = await conform({ project: opts.project, checks, files, strict: opts.strict ? true : undefined, log });
      const report = typeof opts.report === "string" ? path.resolve(opts.report) : null;
      if (report) {
        fs.mkdirSync(path.dirname(report), { recursive: true });
        fs.writeFileSync(report, `${JSON.stringify(r, null, 1)}\n`);
      }
      if (typeof opts.markdown === "string") fs.writeFileSync(path.resolve(opts.markdown), conformMarkdown(r));
      print({ ok: r.ok, command: "conform", files: r.files, report, checks: Object.fromEntries(Object.entries(r.checks).map(([k, c]) => [k, { ok: c.ok, summary: c.summary }])) });
      return r.ok ? 0 : 1;
    }
    throw Object.assign(new Error(`unknown command ${cmd}`), { usage: true });
  } catch (e) {
    print({ ok: false, command: cmd, error: e.message, ...(e.usage ? { usage: USAGE } : {}) });
    if (!e.usage) log(String(e.stack));
    return e.usage ? 2 : 1;
  }
}
