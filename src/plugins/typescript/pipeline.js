// One module through the pipeline: lift (private ops + forms) -> split the forms out -> raise to the stored
// Spec IR 1.2 form -> validate (extended and strict registries) -> score units; and back: from11 -> lower.
import { createHash } from "node:crypto";
import { Lowerer } from "./lower/lowerer.js";
import { ModuleLifter } from "./lift/module.js";
import { packOf } from "./bindings.js";
import { classifyUnits, extendedRegistry, proposedUse, strictRegistry, validateModule } from "./catalogue.js";
import { From11, sameTree, To11 } from "./convert.js";
import { generatedCount, packs } from "./packs.js";
/** Split spelling (`f`) out of the stored form, keyed by JSON path. */
export function split(x, p, forms) {
    if (Array.isArray(x))
        return x.map((v, i) => split(v, `${p}/${i}`, forms));
    if (x && typeof x === "object") {
        const o = {};
        for (const [k, v] of Object.entries(x)) {
            if (k === "f") {
                if (v && Object.keys(v).length)
                    forms[p] = v;
                continue;
            }
            o[k] = split(v, `${p}/${k}`, forms);
        }
        return o;
    }
    return x;
}
let regs;
/** Drop the cached registries (packs reloaded or a new run). */
export function resetRegistries() {
    regs = undefined;
}
/** Registries with the current packs; rebuilt when the lift has met new library symbols. */
export function registries() {
    const n = generatedCount();
    if (!regs || regs.n !== n) {
        const ext = extendedRegistry([]);
        regs = { n, ext: extendedRegistry(packs(ext)), strict: strictRegistry(packs()) };
    }
    return regs;
}
function* ops(xs) {
    for (const o of xs) {
        if (!o || typeof o !== "object" || !("op" in o))
            continue;
        const x = o;
        yield x;
        yield* ops(x.args ?? []);
        for (const r of x.regions ?? [])
            yield* ops(r.body ?? []);
    }
}
const declRoots = (d) => (d.kind === "fn" || d.kind === "init" ? (d.body?.body ?? []) : d.kind === "const" ? [d.value] : d.kind === "struct" ? (d.body ?? []) : []);
function rowsOf(x, out) {
    if (!x || typeof x !== "object")
        return;
    const o = x;
    if (o.row && Array.isArray(o.row.effects))
        for (const l of o.row.effects)
            out.add(l);
    for (const v of Object.values(o))
        if (v && typeof v === "object")
            rowsOf(v, out);
}
const LIB_ROOT = (spec) => (spec.startsWith("node:") ? "@types/node" : spec === "bun" ? "bun-types" : spec.startsWith("@") ? spec.split("/").slice(0, 2).join("/") : spec.split("/")[0]);
export function liftModule(program, file, sf, Lift = ModuleLifter, setup) {
    const L = new Lift(program);
    setup?.(L);
    const lifted = L.liftFile(file, sf);
    const m = lifted.module;
    const forms = {};
    const priv = split(m.decls, "/decls", forms);
    const T = new To11(m.uid, Object.fromEntries(lifted.gapList.map((g) => [g.uid, g.lines])));
    const decls = priv.map((d, i) => T.decl(d, `/decls/${i}`));
    const F11 = new From11(T.hints);
    const lossless = decls.every((d, i) => sameTree(F11.decl(d, `/decls/${i}`), priv[i]));
    const { ext, strict } = registries();
    const used = new Set();
    for (const d of decls)
        for (const o of ops(declRoots(d)))
            used.add(o.op.slice(0, o.op.lastIndexOf(".")));
    rowsOf(decls, used);
    const header = {};
    const strictHeader = {};
    for (const dn of [...used].sort()) {
        if (ext.get(dn))
            header[dn] = ext.get(dn).version;
        if (strict.get(dn))
            strictHeader[dn] = strict.get(dn).version;
    }
    const imports = new Map(m.imports.map((x) => [x.module, new Set(x.names)]));
    const declared = new Set(lifted.declaredMembers);
    for (const [mu, target] of Object.entries(lifted.memberRefs)) {
        if (declared.has(mu))
            continue;
        const s = imports.get(target) ?? new Set();
        s.add(mu);
        imports.set(target, s);
    }
    const unrepresented = lifted.topGaps.filter((g) => g.lines > 0).map((g) => ({
        uid: g.uid,
        anchor: { path: file, locator: `L${g.start}-L${g.end}`, hash: createHash("sha256").update(g.text).digest("hex").slice(0, 12) },
        construct: g.construct,
        lines: g.lines,
    }));
    const stored = { ir: "1.2.0", uid: m.uid, path: m.path, dialects: header, imports: [...imports].map(([module, names]) => ({ module, names: [...names] })), decls, ...(unrepresented.length ? { unrepresented } : {}) };
    const findings = { extended: validateModule(stored, ext), strict: validateModule({ ...stored, dialects: strictHeader }, strict) };
    const gaps = {};
    for (const g of [...lifted.gapList, ...lifted.topGaps])
        gaps[g.uid] = { text: g.text, ...(g.stmt ? { stmt: true } : {}) };
    const sidecar = {
        names: lifted.names,
        exports: lifted.exports,
        forms,
        entrySpelling: lifted.entrySpelling,
        defaultVia: lifted.defaultVia,
        header: lifted.header.map((h) => h.text),
        topLevel: lifted.topLevel,
        ...(lifted.eof ? { eof: lifted.eof } : {}),
        gaps,
        hints: T.hints,
    };
    // ---- scores: Exegra's units (1.2: gap.unraised is a unit; a line shared with a child is the parent's) ----
    const linesByUid = {};
    for (const [u, n] of lifted.units)
        linesByUid[u] = lifted.shared[u] ? { lines: n, shared: lifted.shared[u] } : n;
    for (const g of lifted.gapList)
        if (lifted.shared[g.uid])
            linesByUid[g.uid] = { lines: g.lines, shared: lifted.shared[g.uid] };
    for (const i of lifted.infos)
        linesByUid[i.uid] = i.lines;
    const units = [];
    const byUid = new Map();
    decls.forEach((d) => {
        const proposed = proposedByUnit(d, linesByUid);
        for (const r of classifyUnits(d, ext, linesByUid)) {
            const u = { uid: r.uid, decl: r.decl, kind: r.kind, tier: r.tier, ownLines: r.ownLines, modelled: r.modelled, density: r.bindingDensity, proposed: [...(proposed.get(r.uid) ?? [])] };
            units.push(u);
            byUid.set(u.uid, u);
        }
    });
    const gapsByConstruct = {};
    const construct = new Map(lifted.gapList.map((g) => [g.uid, g.construct]));
    for (const u of units)
        if (u.kind === "gap")
            gapsByConstruct[construct.get(u.uid) ?? "unraised"] = (gapsByConstruct[construct.get(u.uid) ?? "unraised"] ?? 0) + u.ownLines;
    for (const g of lifted.topGaps)
        gapsByConstruct[g.construct] = (gapsByConstruct[g.construct] ?? 0) + g.lines;
    const lines = { neutral: 0, "library-bound": 0, foreign: 0, unrepresented: 0, modelled: 0, strict: 0, total: 0 };
    for (const u of units) {
        lines[u.tier] += u.ownLines;
        if (u.modelled)
            lines.modelled += u.ownLines;
        if (!u.proposed.length && u.tier !== "unrepresented")
            lines.strict += u.ownLines;
    }
    for (const g of lifted.topGaps)
        lines.unrepresented += g.lines;
    for (const h of lifted.header) {
        const bound = h.libs.some((l) => {
            const p = packOf(LIB_ROOT(l));
            return (lifted.usedPacks[p] ?? []).some((op) => !ext.get(p)?.ops?.get(op)?.means || ext.get(p)?.ops?.get(op)?.means?.fidelity !== "exact");
        });
        lines[bound ? "library-bound" : "neutral"] += h.lines;
        if (!bound)
            lines.modelled += h.lines;
        lines.strict += h.lines;
    }
    lines.total = lines.neutral + lines["library-bound"] + lines.foreign + lines.unrepresented;
    return { lifted, stored, sidecar, findings, lossless, units, lines, gapsByConstruct };
}
/** Per unit (Exegra's innermost-unit rule), the proposed ops and attributes it uses, gaps included. */
function proposedByUnit(d, linesByUid) {
    const out = new Map();
    const visit = (o, u, pos) => {
        if (!o || typeof o !== "object" || !("op" in o))
            return;
        let here = u;
        if (typeof o.uid === "string" && linesByUid[o.uid] !== undefined && (o.op === "eff.clo" || pos !== "arg"))
            here = o.uid;
        const p = proposedUse(o.op, o.attrs);
        if (p) {
            const s = out.get(here) ?? new Set();
            s.add(p);
            out.set(here, s);
        }
        for (const a of o.args ?? [])
            visit(a, here, o.op === "core.record" ? "member" : "arg");
        for (const r of o.regions ?? [])
            for (const b of r.body ?? [])
                visit(b, here, "statement");
    };
    for (const o of declRoots(d))
        visit(o, d.uid, d.kind === "fn" ? "statement" : "arg");
    return out;
}
/** Stored 1.2 module + sidecar -> TypeScript text (unformatted). */
export function lowerStored(stored, sidecar, Lower = Lowerer) {
    const F11 = new From11(sidecar.hints);
    const priv = { ...stored, decls: stored.decls.map((d, i) => F11.decl(d, `/decls/${i}`)) };
    return new Lower(sidecar).module(priv);
}
