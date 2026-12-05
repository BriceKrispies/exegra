// Lift one file through the 1.2 pipeline and lower it again (unformatted) from the stored module and sidecar.
// TSX and React files go through the UI lifter; a top-level statement whose UI lift does not round-trip is
// lifted again with the UI layer off (its JSX a gap), and counted.
import ts from "typescript5";
import { liftModule, lowerStored } from "./pipeline.js";
import { UiLifter } from "./lift/ui.js";
import { UiLowerer } from "./lower/ui.js";
import { format } from "./format.js";
const isUi = (file, sf) => file.endsWith(".tsx") || sf.statements.some((s) => ts.isImportDeclaration(s) && ts.isStringLiteral(s.moduleSpecifier) && s.moduleSpecifier.text === "react");
/** Start offsets of the original's top-level statements that the lowered text does not reproduce. */
function failing(file, original, lowered) {
    const kind = file.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS;
    const a = ts.createSourceFile("a.tsx", original, ts.ScriptTarget.ESNext, true, kind);
    const b = ts.createSourceFile("b.tsx", lowered, ts.ScriptTarget.ESNext, true, kind);
    const text = (x, sf) => x.getFullText(sf).slice(0, x.getStart(sf) - x.getFullStart()).replace(/[ \t]+$/gm, "") + x.getText(sf);
    return a.statements.flatMap((st, i) => (b.statements[i] && text(st, a) === text(b.statements[i], b) ? [] : [st.getStart(a)]));
}
export function liftLower(program, file, sf, formatters = []) {
    const original = sf.text;
    let r;
    let text;
    let ui;
    if (isUi(file, sf)) {
        const off = new Set();
        let lifter;
        const run = () => {
            r = liftModule(program, file, sf, UiLifter, (l) => {
                lifter = l;
                lifter.off = off;
            });
            text = lowerStored(JSON.parse(JSON.stringify(r.stored)), JSON.parse(JSON.stringify(r.sidecar)), UiLowerer);
        };
        run();
        let bad = failing(file, original, format(file, text, formatters));
        // statements whose UI lift does not round-trip: again with the UI layer off, at most twice
        for (let pass = 0; pass < 2 && bad.length && bad.length < sf.statements.length; pass++) {
            const before = off.size;
            for (const p of bad)
                off.add(p);
            if (off.size === before)
                break;
            run();
            bad = failing(file, original, format(file, text, formatters));
        }
        let fileFallback = false;
        if (bad.length && off.size < sf.statements.length) {
            // the whole file with the UI layer off: the 1.1 lift
            for (const s of sf.statements)
                off.add(s.getStart(sf));
            run();
            fileFallback = true;
        }
        const offLines = sf.statements.filter((s) => off.has(s.getStart(sf))).reduce((n, s) => n + lifter.linesOf(s), 0);
        const UI_GAP = /ref read during render|effect-ordering|state setter|JSX|useState|use(Memo|Callback)|effect setup|async effect|state updater|component from|style/;
        const reasons = {};
        for (const [k, n] of Object.entries(r.gapsByConstruct))
            if (UI_GAP.test(k))
                reasons[k] = n;
        const cases = {};
        for (const g of [...r.lifted.gapList, ...r.lifted.topGaps])
            if (UI_GAP.test(g.construct))
                cases[g.construct] = (cases[g.construct] ?? 0) + 1;
        ui = {
            components: lifter.components.filter((c) => c.kind === "component").length,
            hooks: lifter.components.filter((c) => c.kind === "hook").length,
            componentLines: lifter.components.reduce((n, c) => n + c.lines, 0),
            fallbackStmts: off.size,
            fallbackLines: offLines,
            fileFallback,
            imperativeDom: lifter.imperativeDom.length,
            reasons,
            cases,
        };
    }
    else {
        r = liftModule(program, file, sf);
        text = lowerStored(JSON.parse(JSON.stringify(r.stored)), JSON.parse(JSON.stringify(r.sidecar)));
    }
    const res = r;
    const codes = (f) => {
        const m = {};
        for (const x of f) {
            const k = `${x.code}${/ ((?:core|eff|cap|struct)\.[\w.-]+)/.exec(x.message)?.[1] ? ` ${/ ((?:core|eff|cap|struct)\.[\w.-]+)/.exec(x.message)[1]}` : ""}`;
            m[k] = (m[k] ?? 0) + 1;
        }
        return m;
    };
    // library-bound lines by the pack of the lib ops in each unit
    const libByPack = {};
    const libOps = {};
    for (const u of res.units) {
        if (u.tier !== "library-bound")
            continue;
        const ps = unitLibOps(res, u.uid);
        const packs = [...new Set(ps.map((o) => o.slice(0, o.lastIndexOf("."))))];
        for (const p of packs.length ? packs : ["(type)"])
            libByPack[p] = (libByPack[p] ?? 0) + u.ownLines / Math.max(1, packs.length);
        for (const o of new Set(ps))
            libOps[o] = (libOps[o] ?? 0) + u.ownLines / Math.max(1, new Set(ps).size);
    }
    const extra = {
        tiers: res.lines,
        gaps: res.gapsByConstruct,
        lossless: res.lossless,
        invalid: codes(res.findings.extended),
        strict: codes(res.findings.strict),
        proposed: Object.fromEntries(Object.entries(res.units.reduce((m, u) => {
            for (const p of u.proposed)
                m[p] = (m[p] ?? 0) + u.ownLines;
            return m;
        }, {}))),
        libByPack,
        libOps,
        ...(ui ? { ui } : {}),
    };
    return { text: text, gaps: [], extra, result: res };
}
/** The lib ops a unit uses itself (not inside a nested unit). */
function unitLibOps(r, uid) {
    const unitUids = new Set(r.units.map((u) => u.uid));
    const out = [];
    const walk = (o, inside) => {
        if (!o || typeof o !== "object")
            return;
        const x = o;
        if (Array.isArray(o))
            return o.forEach((v) => walk(v, inside));
        let here = inside;
        if (typeof x.uid === "string" && unitUids.has(x.uid))
            here = x.uid === uid;
        if (here && typeof x.op === "string" && x.op.startsWith("lib."))
            out.push(x.op);
        for (const [k, v] of Object.entries(x))
            if (k !== "ty" && v && typeof v === "object")
                walk(v, here);
    };
    for (const d of r.stored.decls)
        walk(d, d.uid === uid);
    return out;
}
