// The spelling profile: per-project defaults and local rules that predict every spelling form from the
// stored IR alone, so a sidecar keeps only the sites that deviate. Rules are code (features); which
// value each rule picks is data, mined from a project's own corpus.
import { uidOf } from "../lift/lifter.js";
const LETS = new Set(["core.let", "cap.st.new", "core.let-rec", "core.let-fields"]);
const CALLS = (cls) => cls === "eff.apply" || cls === "core.call" || cls.startsWith("cap.") || cls.startsWith("lib.") || cls.startsWith("struct.");
function classOf(x, lastKey) {
    if (typeof x.op === "string")
        return x.op;
    if (typeof x.k === "string")
        return `ty:${x.k}`;
    if (typeof x.kind === "string" && typeof x.uid === "string")
        return `decl:${x.kind}`;
    if (typeof x.uid === "string" && x.ty && typeof x.ty === "object")
        return lastKey === "fields" ? "field" : lastKey === "variants" ? "variant" : "param";
    return null;
}
/** Every node that can carry forms, with the context the rules read. Reads meaning only, never forms. */
export function sites(mod) {
    const out = [];
    const peels = new Set();
    const markPeels = (params, body) => {
        const own = new Set(params.map((p) => p.uid));
        const seen = new Set();
        for (;;) {
            const first = body[0];
            if (body.length !== 1 || !first)
                return;
            if (first.op === "core.param-default") {
                peels.add(first);
                body = first.regions[0].body;
                continue;
            }
            const r = first.op === "core.let-fields" ? first.args?.[0]?.ref : undefined;
            if (r && own.has(r) && !seen.has(r)) {
                seen.add(r);
                peels.add(first);
                body = first.regions[0].body;
                continue;
            }
            return;
        }
    };
    const visit = (x, path, parent, rel, inAsync, stmt) => {
        if (Array.isArray(x)) {
            x.forEach((v, i) => visit(v, `${path}/${i}`, parent, [...rel, String(i)], inAsync));
            return;
        }
        if (!x || typeof x !== "object")
            return;
        const o = x;
        const lastKey = [...rel].reverse().find((s) => !/^\d+$/.test(s)) ?? "";
        const cls = classOf(o, lastKey);
        let here = parent;
        let rel2 = rel;
        let async = inAsync;
        if (cls) {
            here = { path, node: o, cls, parent, role: rel.join("/").replace(/\d+/g, "#"), inAsync, ...(stmt ? { stmt } : {}), ...(peels.has(o) ? { peel: true } : {}) };
            out.push(here);
            rel2 = [];
            if (cls === "eff.clo") {
                async = (o.attrs?.row ?? []).includes("cap.async");
                markPeels(o.regions[0].params, o.regions[0].body);
            }
            if (cls === "decl:fn") {
                async = (o.row?.effects ?? []).includes("cap.async");
                markPeels(o.params, o.body.body);
            }
        }
        for (const [k, v] of Object.entries(o)) {
            if (k === "f")
                continue;
            // statement lists: a region body, or a fn declaration's body
            if (k === "body" && Array.isArray(v) && Array.isArray(o.params)) {
                const owner = here;
                const ri = rel2.length >= 2 && rel2[rel2.length - 2] === "regions" ? Number(rel2[rel2.length - 1]) : -1;
                const cont = !!owner && LETS.has(owner.cls) && ri === 0 && owner.node.regions?.[0] === o;
                const peelCont = cont && peels.has(owner.node);
                v.forEach((s, i) => {
                    const info = { first: i === 0 && (!cont || peelCont), prev: i > 0 ? v[i - 1] : cont && !peelCont ? owner.node : undefined };
                    visit(s, `${path}/${k}/${i}`, here, [...rel2, k, String(i)], async, info);
                });
                continue;
            }
            visit(v, `${path}/${k}`, here, [...rel2, k], async);
        }
    };
    visit(mod, "", undefined, [], false);
    return out;
}
// ---------- context features: the local rules ----------
const stmtClass = (o) => {
    if (!o)
        return "none";
    if (LETS.has(o.op))
        return "let";
    if (o.op === "core.ret")
        return "ret";
    if (o.op === "core.ite" && o.regions)
        return "if";
    if (o.op === "cap.fail.raise")
        return "throw";
    if (["eff.while", "eff.for-each", "eff.for"].includes(o.op))
        return "loop";
    if (["cap.fail.catch", "cap.fail.bracket"].includes(o.op))
        return "try";
    if (["eff.break", "eff.continue"].includes(o.op))
        return "jump";
    if (typeof o.op === "string" && o.op.startsWith("cap.st.set"))
        return "assign";
    return "expr";
};
const contains = (x, pred) => {
    if (Array.isArray(x))
        return x.some((v) => contains(v, pred));
    if (!x || typeof x !== "object")
        return false;
    if (pred(x))
        return true;
    return Object.entries(x).some(([k, v]) => k !== "f" && contains(v, pred));
};
const blocky = (o) => {
    if (!o)
        return false;
    const clo = (x) => x.op === "eff.clo";
    if (LETS.has(o.op))
        return contains(o.args, clo);
    return !!o.regions?.length || contains(o.args, clo);
};
/** An early exit: an if with no else whose branch is a single return, throw, break or continue. */
const guard = (o) => !!o && o.op === "core.ite" && o.regions?.length === 1 && o.regions[0].body.length === 1 && ["core.ret", "cap.fail.raise", "eff.break", "eff.continue"].includes(o.regions[0].body[0].op);
const bigRecord = (o) => !!o && contains(LETS.has(o.op) ? o.args : o, (x) => (x.op === "core.record" || x.op === "core.record-extend") && (x.args?.length ?? 0) >= 3);
/** Where a value sits in its parent: the slot a closure or an awaited call occupies. */
export function slot(s) {
    const p = s.parent;
    if (s.cls === "decl:fn")
        return "decl";
    if (s.stmt)
        return "stmt";
    if (!p)
        return "top";
    if (p.cls === "decl:const")
        return "const";
    if (LETS.has(p.cls) && s.role.startsWith("args"))
        return "let";
    if (p.cls === "core.record" || p.cls === "core.record-extend")
        return "field";
    if (p.cls === "core.ret")
        return "ret";
    if (CALLS(p.cls) && s.role.startsWith("args"))
        return "arg";
    return "other";
}
const closureBody = (s) => (s.cls === "decl:fn" ? s.node.body.body : s.node.regions?.[0]?.body ?? []);
const singleRet = (s) => {
    let body = closureBody(s);
    // parameter defaults and destructuring are peeled into the parameter list
    while (body.length === 1 && (body[0].op === "core.param-default" || body[0].op === "core.let-fields"))
        body = body[0].regions[0].body;
    return body.length === 1 && body[0].op === "core.ret" && body[0].args?.length === 1;
};
const isAsyncFn = (s) => (s.cls === "decl:fn" ? (s.node.row?.effects ?? []).includes("cap.async") : (s.node.attrs?.row ?? []).includes("cap.async"));
/** How the enclosing function's written return type spells absence: null, undefined, both, or unwritten. */
function retNil(s, c) {
    let fn = s.parent;
    while (fn && fn.cls !== "decl:fn" && fn.cls !== "eff.clo")
        fn = fn.parent;
    if (!fn)
        return "none";
    const f = c.fx(fn);
    if (!f.ret)
        return "unwritten";
    const kinds = (t) => (/\bundefined\b/.test(t) && /\bnull\b/.test(t) ? "both" : /\bundefined\b/.test(t) ? "undefined" : /\bnull\b/.test(t) ? "null" : "neither");
    if (fn.cls === "eff.clo")
        return kinds(String(f.ret));
    // a fn declaration prints its IR return type; its nils form says how absence is written
    let t = fn.node.ret;
    let path = `${fn.path}/ret`;
    if (t?.k === "abstract" && t.args?.length)
        (t = t.args[0]), (path = `${path}/args/0`);
    if (t?.k !== "option")
        return "neither";
    const nils = c.fp(path).nils ?? [[0, "null"]];
    return kinds(nils.map((n) => n[1]).join(" "));
}
export const FEATURES = {
    blank: (s) => {
        const prev = s.stmt?.prev;
        const g = `${guard(prev)}|${guard(s.node)}`;
        return [`${stmtClass(prev)}|${blocky(prev)}|${bigRecord(prev)}|${stmtClass(s.node)}|${blocky(s.node)}|${g}`, `${stmtClass(prev)}|${blocky(prev)}|${stmtClass(s.node)}|${g}`, `${stmtClass(prev)}|${stmtClass(s.node)}`];
    },
    await: (s) => [`${!!s.node.attrs?.async}|${s.inAsync}|${slot(s)}`, `${!!s.node.attrs?.async}|${s.inAsync}`],
    typed: (s, c) => {
        const annotated = s.cls === "decl:fn" ? !!c.fx(s).declType : !!s.parent && LETS.has(s.parent.cls) && !!c.fx(s.parent).type;
        return [`${slot(s)}|${s.parent?.cls ?? ""}|${annotated}`, `${slot(s)}|${annotated}`, slot(s)];
    },
    concise: (s) => [`${singleRet(s)}|${slot(s)}|${singleRet(s) && /record/.test(closureBody(s)[0]?.args?.[0]?.op ?? "")}`, `${singleRet(s)}|${slot(s)}`, `${singleRet(s)}`],
    ret: (s, c) => [`${slot(s)}|${c.exports.has(s.node.uid)}|${isAsyncFn(s)}|${singleRet(s)}`, `${slot(s)}|${c.exports.has(s.node.uid)}|${isAsyncFn(s)}`, slot(s)],
    nil: (s, c) => (s.parent?.cls === "core.ret" ? [`ret|${retNil(s, c)}`, "ret"] : [`${s.parent?.cls ?? ""}|${s.role}`, s.parent?.cls ?? ""]),
    method: (s) => [`${s.parent?.cls ?? ""}|${isAsyncFn(s)}`],
    name: (s) => [`${s.node.ref ?? ""}`],
    template: (s) => [`${(s.node.args?.length ?? 0) === 2}`],
    compound: (s) => {
        const v = s.node.args?.[1];
        const self = !!v && ["core.add", "core.sub", "core.concat"].includes(v.op) && v.args?.[0]?.op && JSON.stringify(v.args[0].args?.[0]) === JSON.stringify(s.node.args[0]);
        return [`${self}`];
    },
    neq: (s) => [`${s.node.args?.[0]?.op === "core.dyn-is"}`],
    chain: (s) => [`${s.node.attrs?.kind ?? ""}`],
    new: (s, c) => [`${/^[A-Z]/.test(c.names[s.node.attrs?.fn] ?? "")}`],
    instanceof: (s) => [`${s.node.attrs?.tag ?? ""}`],
    merged: (s) => [`${s.node.regions?.[0]?.body?.length === 1 && s.node.regions[0].body[0].op === "cap.fail.catch"}`],
    // top-level blank lines between declarations
    topBlank: (s) => [s.role],
};
/** Keys whose value is predicted by a per-project default alone (no context). */
const PER_PROJECT = (key) => !FEATURES[key];
export const featuresOf = (key, s, c) => (PER_PROJECT(key) ? [] : FEATURES[key](s, c));
// ---------- printed types: spelling on a type the lowerer never prints is dead ----------
const TYPEISH = (cls) => cls.startsWith("ty:") || cls === "field" || cls === "variant" || cls === "param";
export function printed(s, c) {
    if (!TYPEISH(s.cls) || s.cls === "param")
        return true;
    let a = s.parent;
    let top = s;
    while (a && TYPEISH(a.cls)) {
        if (a.cls.startsWith("ty:") && c.fx(a).residue !== undefined)
            return false;
        top = a;
        a = a.parent;
    }
    if (!a)
        return false;
    const rel = top.path.slice(a.path.length);
    const f = c.fx(a);
    const typedHas = (i) => Array.isArray(f.typed) && f.typed.includes(i);
    if (a.cls === "decl:type")
        return rel === "/ty";
    if (a.cls === "decl:const")
        return rel === "/ty" && !!f.typed;
    if (a.cls === "decl:fn") {
        if (rel === "/ret")
            return !!f.ret;
        const m = /^\/params\/(\d+)/.exec(rel);
        return !!m && typedHas(Number(m[1]));
    }
    if (a.cls === "eff.clo" || a.cls.startsWith("struct.ui.")) {
        const m = /^\/regions\/0\/params\/(\d+)/.exec(rel);
        return !!m && typedHas(Number(m[1]));
    }
    return false;
}
// ---------- encodings: a predicted value is symbolic where the concrete one depends on the site ----------
const indices = (n) => Array.from({ length: n }, (_, i) => i);
const paramCount = (s) => (s.cls === "decl:fn" ? s.node.params.length : s.node.regions?.[0]?.params?.length ?? 0);
const possibleShorthand = (s, c) => {
    const fields = s.node.attrs?.fields ?? [];
    return (s.node.args ?? []).map((a, i) => (a && "ref" in a && fields[i] !== "..." && c.names[a.ref] === c.names[fields[i]] ? i : -1)).filter((i) => i >= 0);
};
/** Whether the lowerer reads the key at this site at all. */
const applicable = (key, s) => !(key === "method" && s.cls === "field" && s.node.ty?.k !== "fn");
/** Values the lowerer prints the same as no form at all. */
const LOWER_DEFAULT = { "ty:instant\tname": "Date", "ty:bytes\tname": "Uint8Array" };
export const lowerNorm = (key, s, v) => (v === false || v === null || (v !== undefined && LOWER_DEFAULT[`${s.cls}\t${key}`] === v) ? undefined : v);
/** Sites where every value of the key lowers the same; they say nothing about the default. */
export function vacuous(key, s, c) {
    if (!applicable(key, s))
        return true;
    if (key === "typed")
        return paramCount(s) === 0;
    if (key === "shorthand")
        return possibleShorthand(s, c).length === 0;
    return false;
}
export function encode(key, s, c, v0) {
    const v = lowerNorm(key, s, v0);
    if (v === undefined)
        return "-";
    if (key === "typed" && Array.isArray(v))
        return JSON.stringify(v) === JSON.stringify(indices(paramCount(s))) ? "all" : JSON.stringify(v);
    if (key === "shorthand" && Array.isArray(v))
        return JSON.stringify(v) === JSON.stringify(possibleShorthand(s, c)) ? "possible" : JSON.stringify(v);
    if (key === "ret" && s.cls === "decl:fn")
        return "true"; // lowered from the IR return type
    return JSON.stringify(v);
}
export function decode(key, s, c, e, actual) {
    if (e === "-" || !applicable(key, s))
        return undefined;
    if (key === "typed" && e === "all")
        return paramCount(s) ? indices(paramCount(s)) : undefined;
    if (key === "shorthand" && e === "possible") {
        const p = possibleShorthand(s, c);
        return p.length ? p : undefined;
    }
    if (key === "ret" && s.cls === "decl:fn")
        return actual ?? true;
    return JSON.parse(e);
}
export const FORMATTER_KEYS = ["paren", "quoted"]; // the printer and biome put these back
export const FIXPOINT_KEYS = ["expanded"]; // biome keeps an expanded record; stored only where it would otherwise collapse
export const DEAD_KEYS = ["noBinding", "underscore", "defaults", "void", "plus"]; // never read by the lowerer
export const DERIVED_KEYS = ["names"]; // fn-type binder uids, derived from the type's path
export const ENTRY_KEYS = ["shape", "name", "ns", "optRecv", "typeArgs"]; // a binding's call shape, per entry
export const MIN_SUPPORT = 5;
// a type's TS name is a binding, not a habit: one sighting in the corpus is enough
export const MIN_SUPPORT_BY_KEY = { name: 1 };
/** The coarsest context of a key at a site: what a module-level override is keyed by. */
export const groupOf = (key, s, c) => `${s.cls}\t${key}\t${featuresOf(key, s, c).at(-1) ?? "*"}`;
export function predict(p, key, s, c, module) {
    if (module) {
        const o = module[groupOf(key, s, c)];
        if (o !== undefined)
            return o;
    }
    const r = p.get(`${s.cls}\t${key}`);
    if (!r)
        return "-";
    for (const [i, f] of featuresOf(key, s, c).entries()) {
        const hit = r.table[`${i}:${f}`];
        if (hit !== undefined)
            return hit;
    }
    return r.fallback;
}
export const indexRules = (p) => new Map(p.rules.map((r) => [`${r.cls}\t${r.key}`, r]));
/** Majority value per context, kept only where the context has enough support. */
export class Miner {
    counts = new Map(); // cls\tkey -> ctx -> value -> n
    via = new Map();
    entry = new Map();
    add(cls, key, ctxs, value) {
        const k = `${cls}\t${key}`;
        const m = this.counts.get(k) ?? new Map();
        this.counts.set(k, m);
        for (const c of ["*", ...ctxs.map((x, i) => `${i}:${x}`)]) {
            const vm = m.get(c) ?? new Map();
            m.set(c, vm);
            vm.set(value, (vm.get(value) ?? 0) + 1);
        }
    }
    rules() {
        const top = (vm) => [...vm].sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1))[0];
        const out = [];
        for (const [k, m] of this.counts) {
            const [cls, key] = k.split("\t");
            const all = m.get("*");
            const fallback = top(all)[0];
            const table = {};
            for (const [c, vm] of m) {
                if (c === "*")
                    continue;
                const n = [...vm.values()].reduce((a, b) => a + b, 0);
                if (n >= (MIN_SUPPORT_BY_KEY[key] ?? MIN_SUPPORT))
                    table[c] = top(vm)[0];
            }
            // drop rules that never predict a form
            if (fallback === "-" && Object.values(table).every((v) => v === "-"))
                continue;
            out.push({ key, cls, fallback, table, support: [...all.values()].reduce((a, b) => a + b, 0) });
        }
        return out.sort((a, b) => (a.key + a.cls < b.key + b.cls ? -1 : 1));
    }
}
/** Fn-type binder uids derived from the type's path, so only their names stay in the names table. */
export const derivedParamUid = (path, i) => uidOf(`${path}#p${i}`);
