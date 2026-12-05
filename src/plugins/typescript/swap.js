// The test-swap hook (a differential check through the project's own tests): lift and lower every file, write
// the unformatted lowered text of the byte-exact ones over the sources, run the tests, compare per-test
// outcomes with an unswapped run in both directions, and restore the sources.
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { project } from "./config.js";
import { liftLower } from "./driver.js";
import { format } from "./format.js";
import { groups, programFor } from "./project.js";

/** Per-test outcomes from a runner's output: bun test `(pass) name`, or TAP `ok 1 - name` (node --test). */
export function outcomesOf(out) {
  const bun = [...out.matchAll(/^\((pass|fail|skip)\) (.+?)(?: \[[\d.]+m?s\])?$/gm)].map((m) => `${m[1]} ${m[2]}`);
  const tap = [...out.matchAll(/^\s*(not ok|ok) \d+ - (.+?)(\s+# SKIP.*)?$/gm)].map((m) => `${m[3] ? "skip" : m[1] === "ok" ? "pass" : "fail"} ${m[2]}`);
  return (bun.length ? bun : tap).sort();
}

function vitest(cwd) {
  const dir = mkdtempSync(path.join(os.tmpdir(), "exegra-swap-"));
  const json = path.join(dir, "r.json");
  try {
    const p = spawnSync("npx", ["vitest", "run", "--reporter=json", `--outputFile=${json}`], { cwd, encoding: "utf8", shell: process.platform === "win32", env: { ...process.env, CI: "1" } });
    let r;
    try {
      r = JSON.parse(readFileSync(json, "utf8"));
    } catch {
      return { outcomes: [], tail: `${p.stdout}${p.stderr}`.slice(-600) };
    }
    const outcomes = [];
    for (const f of r.testResults) {
      const rel = path.relative(cwd, f.name).replaceAll("\\", "/");
      // a file that fails to load has no assertions: one failed entry
      if (!f.assertionResults.length) outcomes.push(`fail ${rel} > (load)`);
      for (const a of f.assertionResults) outcomes.push(`${a.status === "passed" ? "pass" : a.status === "failed" ? "fail" : "skip"} ${rel} > ${a.fullName}`);
    }
    return { outcomes: outcomes.sort(), tail: "" };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** Run a test command (an argv array, or ["--vitest"]) in `cwd` and read its per-test outcomes. */
export function runTests(cwd, command) {
  if (command[0] === "--vitest") return vitest(cwd);
  const p = spawnSync(command[0], command.slice(1), { cwd, encoding: "utf8", shell: process.platform === "win32", env: { ...process.env, CI: "1" } });
  const out = `${p.stdout}${p.stderr}`;
  return { outcomes: outcomesOf(out), tail: out.slice(-600) };
}

const count = (r, k) => r.outcomes.filter((o) => o.startsWith(`${k} `)).length;

/** Swap the lowered files in, run the tests both ways, restore. Paths are relative to the project root. */
export function swapTest(files, { cwd = project.root, command, formatters = [] }) {
  const swaps = [];
  let skipped = 0;
  for (const [cfg, fs] of groups(files)) {
    const program = programFor(cfg || null, fs);
    for (const f of fs) {
      const abs = path.join(project.root, f);
      const source = readFileSync(abs, "utf8");
      const r = liftLower(program, f, program.getSourceFile(abs), formatters);
      if (format(f, r.text, formatters) !== source) {
        skipped++;
        continue;
      }
      swaps.push({ file: abs, source, lowered: r.text, gapLines: r.extra.tiers.unrepresented });
    }
  }
  const before = runTests(cwd, command);
  let after;
  try {
    for (const s of swaps) writeFileSync(s.file, s.lowered);
    after = runTests(cwd, command);
  } finally {
    for (const s of swaps) writeFileSync(s.file, s.source);
  }
  // both directions: a test that only the original fails is a change too
  const changed = [...after.outcomes.filter((o) => !before.outcomes.includes(o)).map((o) => `+ ${o}`), ...before.outcomes.filter((o) => !after.outcomes.includes(o)).map((o) => `- ${o}`)];
  const tally = (r) => ({ pass: count(r, "pass"), fail: count(r, "fail"), skip: count(r, "skip") });
  return { swapped: swaps.length, skipped, gapLines: swaps.reduce((a, s) => a + s.gapLines, 0), original: tally(before), lowered: tally(after), compared: before.outcomes.length, changed, tail: before.outcomes.length ? "" : before.tail };
}
