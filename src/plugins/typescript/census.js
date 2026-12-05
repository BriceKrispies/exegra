// The corpus census: lift every file, lower it from the stored IR and its sidecar alone, print it through the
// pinned formatter, and compare byte for byte. Per file: whether it round-trips, and if not the first failure;
// per top-level statement: exact or not, with its reason; tiers, gaps and library use for the summary.
import path from "node:path";
import ts from "typescript5";
import { project } from "./config.js";
import { codeLineSet } from "./lines.js";
import { liftLower } from "./driver.js";
import { groups, programFor } from "./project.js";
import { format } from "./format.js";
import { encodeIr, utf8Bytes } from "../../core/ir-compact.js";
/** The category of the first difference between an original statement and its lowered form. */
export function diffReason(a, b) {
    const A = a.split("\n");
    const B = b.split("\n");
    let i = 0;
    while (i < A.length && i < B.length && A[i] === B[i])
        i++;
    const x = A[i] ?? "";
    const y = B[i] ?? "";
    const sample = [x.slice(0, 160), y.slice(0, 160)];
    if (/__unlowered_|unrepresented/.test(y))
        return { reason: `mismatch:unlowered ${/__unlowered_([\w.-]+)/.exec(y)?.[1] ?? "decl"}`, sample };
    const cm = (s) => /\/\/|\/\*/.test(s);
    if (cm(x) && !cm(y))
        return { reason: "mismatch:comment lost", sample };
    if (!cm(x) && cm(y))
        return { reason: "mismatch:comment misplaced", sample };
    if (!x.trim() !== !y.trim())
        return { reason: "mismatch:blank line", sample };
    if (x.replace(/\s+/g, "") === y.replace(/\s+/g, ""))
        return { reason: "mismatch:layout", sample };
    return { reason: "mismatch:other", sample };
}
function compare(file, original, lowered, gaps) {
    const kind = file.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS;
    const a = ts.createSourceFile("a.tsx", original, ts.ScriptTarget.ESNext, true, kind);
    const b = ts.createSourceFile("b.tsx", lowered, ts.ScriptTarget.ESNext, true, kind);
    const codes = codeLineSet(file, original);
    const lead = (x, sf) => x.getFullText(sf).slice(0, x.getStart(sf) - x.getFullStart()).replace(/[ \t]+$/gm, "");
    return a.statements.map((st, i) => {
        const s = a.getLineAndCharacterOfPosition(st.getStart(a)).line;
        const e = a.getLineAndCharacterOfPosition(st.getEnd()).line;
        let n = 0;
        for (let l = s; l <= e; l++)
            if (codes.has(l))
                n++;
        const o = b.statements[i];
        const ta = lead(st, a) + st.getText(a);
        const tb = o ? lead(o, b) + o.getText(b) : "";
        const exact = ta === tb;
        if (exact)
            return { start: s + 1, end: e + 1, lines: n, exact };
        const g = gaps.find((x) => x.line >= s + 1 && x.line <= e + 1);
        if (g)
            return { start: s + 1, end: e + 1, lines: n, exact, reason: `gap:${g.construct}` };
        return { start: s + 1, end: e + 1, lines: n, exact, ...diffReason(ta, tb) };
    });
}
/**
 * Census over source files (paths relative to the project root). `areaOf` names a file's area for the summary;
 * `formatters` are the profile's formatter specs.
 */
export function runCensus(paths, { areaOf = () => "all", formatters = [], log = () => { } } = {}) {
    const files = paths.map((p) => ({ path: p, area: areaOf(p), lines: codeLineSet(p, ts.sys.readFile(path.join(project.root, p)) ?? "").size }));
    const byPath = new Map(files.map((f) => [f.path, f]));
    const rows = [];
    for (const [cfg, ps] of groups(paths)) {
        const fs = ps.map((p) => byPath.get(p));
        const t0 = Date.now();
        let program = programFor(cfg || null, fs.map((f) => f.path));
        for (const f of fs) {
            const original = ts.sys.readFile(path.join(project.root, f.path));
            const fixpoint = format(f.path, original, formatters) === original;
            const sf = program.getSourceFile(path.join(project.root, f.path));
            let row;
            try {
                if (!sf)
                    throw new Error("not in program");
                const r = liftLower(program, f.path, sf, formatters);
                const lowered = format(f.path, r.text, formatters);
                const stmts = compare(f.path, original, lowered, r.gaps);
                const exact = lowered === original;
                const bad = stmts.find((s) => !s.exact);
                const exactLines = exact ? f.lines : stmts.filter((s) => s.exact).reduce((n, s) => n + s.lines, 0);
                const irBytes = utf8Bytes(encodeIr(r.result.stored));
                row = { file: f.path, area: f.area, lines: f.lines, fixpoint, exact, exactLines, stmts, extra: r.extra, irBytes, irBytesPerLine: Math.round((10 * irBytes) / Math.max(1, f.lines)) / 10 };
                if (!exact) {
                    if (bad) {
                        row.reason = bad.reason;
                        row.sample = bad.sample;
                    }
                    else
                        row.reason = "mismatch:file trivia";
                }
            }
            catch (e) {
                row = { file: f.path, area: f.area, lines: f.lines, fixpoint, exact: false, exactLines: 0, reason: `lift-crash:${e.message.slice(0, 80)}`, sample: [String(e.stack).slice(0, 400), ""], stmts: [] };
            }
            rows.push(row);
        }
        program = undefined;
        log(`${cfg ? path.relative(project.root, cfg).replaceAll("\\", "/") : "(no tsconfig)"}: ${fs.length} files, ${((Date.now() - t0) / 1000).toFixed(0)}s`);
    }
    return rows;
}
export function summarise(rows, maxIrBytes = 0) {
    const by = (key) => {
        const m = new Map();
        for (const r of rows)
            m.set(key(r), [...(m.get(key(r)) ?? []), r]);
        return m;
    };
    const sum = (xs) => xs.reduce((n, x) => n + x.lines, 0);
    const pct = (a, b) => `${((100 * a) / Math.max(1, b)).toFixed(1)}%`;
    const out = [];
    const line = (name, rs) => {
        const t = sum(rs);
        const ex = sum(rs.filter((r) => r.exact));
        const st = rs.reduce((n, r) => n + r.exactLines, 0);
        const fp = sum(rs.filter((r) => r.fixpoint));
        out.push(`${name.padEnd(16)} files ${String(rs.length).padStart(4)}  lines ${String(t).padStart(7)}  file-exact ${pct(ex, t).padStart(6)} (${ex})  stmt-exact ${pct(st, t).padStart(6)} (${st})  fmt-fixpoint ${pct(fp, t)}`);
    };
    for (const [a, rs] of [...by((r) => r.area)].sort())
        line(a, rs);
    line("all", rows);
    const reasons = new Map();
    const get = (k) => {
        const v = reasons.get(k) ?? { files: 0, fileLines: 0, stmtLines: 0 };
        reasons.set(k, v);
        return v;
    };
    for (const r of rows) {
        if (!r.exact && r.reason) {
            const v = get(r.reason);
            v.files++;
            v.fileLines += r.lines;
        }
        for (const s of r.stmts)
            if (!s.exact && s.reason)
                get(s.reason).stmtLines += s.lines;
    }
    out.push("", "reason: files whose first failure it is, their lines, and lines of all statements failing for it:");
    for (const [k, v] of [...reasons].sort((x, y) => y[1].stmtLines - x[1].stmtLines).slice(0, 70))
        out.push(`  ${String(v.files).padStart(4)} ${String(v.fileLines).padStart(7)} ${String(v.stmtLines).padStart(7)}  ${k}`);
    const tiersOf = (rs) => {
        const t = { neutral: 0, "library-bound": 0, foreign: 0, unrepresented: 0, modelled: 0, strict: 0, total: 0 };
        for (const r of rs) {
            const x = r.extra?.tiers;
            if (x)
                for (const k of Object.keys(t))
                    t[k] += x[k];
        }
        return t;
    };
    out.push("", "tiers among round-tripped files: neutral (modelled) | library-bound | foreign | unrepresented || all files: reached = not unrepresented; strict = raised units using no proposed op");
    const tierLine = (name, rs) => {
        const t = tiersOf(rs.filter((r) => r.exact));
        const all = tiersOf(rs);
        out.push(`${name.padEnd(16)} rt ${String(t.total).padStart(7)}  neutral ${pct(t.neutral, t.total).padStart(6)} (${pct(t.modelled, t.total)})  lib ${pct(t["library-bound"], t.total).padStart(6)}  foreign ${pct(t.foreign, t.total).padStart(5)}  unrep ${pct(t.unrepresented, t.total).padStart(6)}  | reached ${pct(all.total - all.unrepresented, all.total).padStart(6)}  strict-1.2 ${pct(all.strict, all.total).padStart(6)}  (total ${all.total})`);
    };
    for (const [a, rs] of [...by((r) => r.area)].sort())
        tierLine(a, rs);
    tierLine("all", rows);
    const agg = (key) => {
        const m = new Map();
        for (const r of rows)
            for (const [k, n] of Object.entries(r.extra?.[key] ?? {}))
                m.set(k, (m.get(k) ?? 0) + n);
        return [...m].sort((x, y) => y[1] - x[1]);
    };
    out.push("", "unrepresented constructs (lines):");
    for (const [k, n] of agg("gaps").slice(0, 60))
        out.push(`  ${String(n).padStart(7)}  ${k}`);
    out.push("", "proposed ops and attributes (own lines of units using them):");
    for (const [k, n] of agg("proposed").slice(0, 40))
        out.push(`  ${String(n).padStart(7)}  ${k}`);
    out.push("", "extended-registry findings:", ...agg("invalid").slice(0, 20).map(([k, n]) => `  ${String(n).padStart(7)}  ${k}`));
    out.push("", "library-bound lines by pack (all files):");
    for (const [k, n] of agg("libByPack").slice(0, 30))
        out.push(`  ${String(Math.round(n)).padStart(7)}  ${k}`);
    out.push("", "library-bound lines by lib op (all files):");
    for (const [k, n] of agg("libOps").slice(0, 40))
        out.push(`  ${String(Math.round(n)).padStart(7)}  ${k}`);
    const uiRows = rows.filter((r) => r.extra?.ui);
    if (uiRows.length) {
        const u = (k) => uiRows.reduce((n, r) => n + Number(r.extra.ui[k] ?? 0), 0);
        out.push("", `UI: ${uiRows.length} files; components ${u("components")}, hooks ${u("hooks")} (${u("componentLines")} lines); round-trip fallback: ${u("fallbackStmts")} statements, ${u("fallbackLines")} lines, ${uiRows.filter((r) => r.extra.ui.fileFallback).length} whole files; imperative DOM sites kept library-bound ${u("imperativeDom")}`);
        const reasons = new Map();
        const cases = new Map();
        for (const r of uiRows)
            for (const [k, n] of Object.entries(r.extra.ui.reasons))
                reasons.set(k, (reasons.get(k) ?? 0) + n);
        for (const r of uiRows)
            for (const [k, n] of Object.entries(r.extra.ui.cases ?? {}))
                cases.set(k, (cases.get(k) ?? 0) + n);
        out.push("  UI gaps: cases, lines, reason");
        for (const k of new Set([...cases.keys(), ...reasons.keys()]))
            out.push(`  ${String(cases.get(k) ?? 0).padStart(5)} ${String(reasons.get(k) ?? 0).padStart(7)}  ${k}`);
    }
    const sized = rows.filter((r) => r.irBytes !== undefined);
    if (sized.length) {
        const b = sized.reduce((n, r) => n + r.irBytes, 0);
        const worst = [...sized].sort((x, y) => y.irBytes - x.irBytes).slice(0, 5);
        out.push("", `stored IR (compact): ${b} bytes, ${(b / Math.max(1, sum(sized))).toFixed(1)} bytes per code line; largest: ${worst.map((r) => `${r.file} ${r.irBytes} (${r.irBytesPerLine}/line)`).join(", ")}`);
        const over = maxIrBytes > 0 ? sized.filter((r) => r.irBytes > maxIrBytes) : [];
        if (over.length)
            out.push(`  over ${maxIrBytes} bytes: ${over.map((r) => `${r.file} ${r.irBytes}`).join(" ")}`);
    }
    out.push("", `not lossless: ${rows.filter((r) => r.extra && r.extra.lossless === false).map((r) => r.file).slice(0, 20).join(" ")}`);
    return out.join("\n");
}
