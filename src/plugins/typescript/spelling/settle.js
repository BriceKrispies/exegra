// The biome fixpoint for sparse sidecars: `expanded` is stored only where regenerating without it and running the
// pinned formatter prints a record differently. Settles a compressed sidecar until it lowers to the original,
// giving a declaration its full forms back where it cannot.
import ts from "typescript5";
import { codeLineSet } from "../lines.js";
import { expand } from "./sidecar.js";
/** Record sites by source offset, so biome's verdict on a record maps back to its IR path. */
export
function positions(x, p, out) {
    if (Array.isArray(x))
        return x.forEach((v, i) => positions(v, `${p}/${i}`, out));
    if (!x || typeof x !== "object")
        return;
    const pos = x.$pos;
    if (pos !== undefined)
        out.set(pos, p);
    for (const [k, v] of Object.entries(x))
        if (k !== "f")
            positions(v, `${p}/${k}`, out);
}
const isRec = (n) => ts.isObjectLiteralExpression(n) || ts.isTypeLiteralNode(n);
const expandedIn = (n, sf) => {
    const ms = ts.isObjectLiteralExpression(n) ? n.properties : n.members;
    return ms.length > 0 && sf.text.slice(n.getStart(sf) + 1, ms[0].getStart(sf)).includes("\n");
};
/** Records biome printed differently from the source, innermost first, in the statements given; a
 * statement whose trees differ in shape is skipped. */
function recordMismatches(a, b, which) {
    const all = [];
    a.statements.forEach((sa, si) => {
        const sb = b.statements[si];
        if (!sb || !which(si))
            return;
        const out = [];
        let ok = true;
        const walk = (x, y) => {
            if (x.kind !== y.kind)
                return (ok = false);
            const xs = [];
            const ys = [];
            ts.forEachChild(x, (n) => void xs.push(n));
            ts.forEachChild(y, (n) => void ys.push(n));
            if (xs.length !== ys.length)
                return (ok = false);
            let below = false;
            xs.forEach((n, i) => {
                if (walk(n, ys[i]))
                    below = true;
            });
            if (isRec(x) && isRec(y) && expandedIn(x, a) !== expandedIn(y, b)) {
                out.push({ pos: x.getStart(a), want: expandedIn(x, a), inner: !below });
                return true;
            }
            return below;
        };
        walk(sa, sb);
        if (ok)
            all.push(...out.filter((m) => m.inner).map(({ pos, want }) => ({ pos, want })));
    });
    return all;
}
/** Declaration-level comparison: per top-level statement, its code lines and whether it came back exact. */
function compare(file, original, lowered) {
    const a = ts.createSourceFile("a.ts", original, ts.ScriptTarget.ESNext, true);
    const b = ts.createSourceFile("b.ts", lowered, ts.ScriptTarget.ESNext, true);
    const codes = codeLineSet(file, original);
    const lead = (x, sf) => x.getFullText(sf).slice(0, x.getStart(sf) - x.getFullStart()).replace(/[ \t]+$/gm, "");
    return a.statements.map((st, i) => {
        const s = a.getLineAndCharacterOfPosition(st.getStart(a)).line;
        const e = a.getLineAndCharacterOfPosition(st.getEnd()).line;
        let n = 0;
        for (let l = s; l <= e; l++)
            if (codes.has(l))
                n++;
        const other = b.statements[i];
        return { index: i, lines: n, header: ts.isImportDeclaration(st) || ts.isExportDeclaration(st), exact: !!other && other.getText(b) === st.getText(a) && lead(other, b) === lead(st, a) };
    });
}
/**
 * Settle a compressed sidecar against the formatter (a measuring loop, as a function).
 * `lower(full)` lowers the module with a full sidecar and formats it; `priv` is the private module the sparse
 * forms are keyed on, `whole` the same module with its source positions.
 */
export function settle({ file, original, whole, priv, full, sparse, profile, lower, topLevel }) {
    const pos = new Map();
    positions(whole, "", pos);
    const base = compare(file, original, lower(full));
    const src = ts.createSourceFile("a.ts", original, ts.ScriptTarget.ESNext, true);
    const recs = [];
    const collect = (n) => {
        if (isRec(n) && expandedIn(n, src))
            recs.push({ pos: n.getStart(src), start: src.getLineAndCharacterOfPosition(n.getStart(src)).line, end: src.getLineAndCharacterOfPosition(n.getEnd()).line });
        ts.forEachChild(n, collect);
    };
    collect(src);
    let lowered = "";
    for (let round = 0; round < 60; round++) {
        const ex = expand(priv, sparse, profile);
        lowered = lower(ex);
        if (lowered === original)
            break;
        const low = ts.createSourceFile("b.ts", lowered, ts.ScriptTarget.ESNext, true);
        let fixed = 0;
        for (const { pos: at, want } of recordMismatches(src, low, (i) => !!base[i]?.exact)) {
            const p = pos.get(at);
            if (!p)
                continue;
            sparse.forms[p] = { ...(sparse.forms[p] ?? {}), expanded: want ? true : null };
            fixed++;
        }
        if (fixed)
            continue;
        // same record shapes, different output (biome's call-chain and argument hugging read the input
        // layout): expand the innermost unmarked record around the first differing line
        const cmp = compare(file, original, lowered);
        const d = cmp.find((x, i) => base[i].exact && !x.exact);
        if (!d)
            break;
        const st = src.statements[d.index];
        const other = low.statements[d.index];
        const al = st.getText(src).split("\n");
        const bl = other ? other.getText(low).split("\n") : [];
        let k = 0;
        while (k < al.length && al[k] === bl[k])
            k++;
        const line = src.getLineAndCharacterOfPosition(st.getStart(src)).line + k;
        const cand = recs.filter((r) => r.start <= line && line <= r.end && pos.has(r.pos) && ex.forms[pos.get(r.pos)]?.expanded !== true).sort((a, b) => a.end - a.start - (b.end - b.start))[0];
        if (!cand)
            break;
        const p = pos.get(cand.pos);
        sparse.forms[p] = { ...(sparse.forms[p] ?? {}), expanded: true };
    }
    // a declaration that lost exactness gets its full forms back
    const now = compare(file, original, lowered);
    const lost = base.filter((d, i) => d.exact && !now[i]?.exact).map((d) => topLevel[d.index]);
    for (const t of lost) {
        if (!t || t.kind !== "decl")
            continue;
        const di = priv.decls.findIndex((d) => d.uid === t.uid);
        for (const [p, f] of Object.entries(full.forms))
            if (p.startsWith(`/decls/${di}/`))
                sparse.forms[p] = { ...(sparse.forms[p] ?? {}), ...f };
    }
    if (lost.length)
        lowered = lower(expand(priv, sparse, profile));
    return { sparse, exact: lowered === original, lost: lost.length };
}
