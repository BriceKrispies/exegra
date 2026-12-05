// The lifter's private stage and the stored Spec IR 1.2 form (Exegra docs/spec-ir.md 11.2). The lifter and
// the lowerer work on the private ops; To11 raises them to the 1.2 catalogue (plus any ops still proposed in
// ./catalogue), and From11 is its exact inverse. Where the stored form is shared by two private forms, a hint
// keyed by stored path tells them apart; hints are spelling and live in the sidecar.
import { uidOf } from "./lift/lifter.js";
const isOp = (x) => !!x && typeof x === "object" && typeof x.op === "string";
const keep = (o, extra) => ({ op: extra.op ?? o.op, ...(o.uid ? { uid: o.uid } : {}), ...(o.ty && !("ty" in extra) ? { ty: o.ty } : {}), ...strip(extra, "op") });
function strip(o, ...ks) {
    const r = {};
    for (const [k, v] of Object.entries(o))
        if (!ks.includes(k) && v !== undefined)
            r[k] = v;
    return r;
}
/** Map every op of a subtree bottom-up. */
function mapOps(x, f) {
    if (Array.isArray(x))
        return x.map((v) => mapOps(v, f));
    if (!x || typeof x !== "object")
        return x;
    const o = {};
    for (const [k, v] of Object.entries(x))
        o[k] = k === "ty" || k === "attrs" ? v : mapOps(v, f);
    return isOp(o) ? f(o) : o;
}
const isGetOf = (x, u) => isOp(x) && x.op === "cap.st.get" && x.args?.length === 1 && x.args[0]?.ref === u && !x.uid;
/** Whether a subtree writes the mutable binder `u`. */
function writes(x, u) {
    if (Array.isArray(x))
        return x.some((v) => writes(v, u));
    if (!x || typeof x !== "object")
        return false;
    if (isOp(x) && x.op === "cap.st.set" && x.args?.[0]?.ref === u)
        return true;
    return Object.entries(x).some(([k, v]) => k !== "ty" && k !== "attrs" && writes(v, u));
}
/** Whether `u` is referenced other than through cap.st.get. */
function bareRef(x, u) {
    if (Array.isArray(x))
        return x.some((v) => bareRef(v, u));
    if (!x || typeof x !== "object")
        return false;
    if (x.ref === u)
        return true;
    if (isGetOf(x, u))
        return false;
    return Object.entries(x).some(([k, v]) => k !== "ty" && k !== "attrs" && bareRef(v, u));
}
const renameRef = (x, from, to) => (x === undefined ? x : JSON.parse(JSON.stringify(x).replaceAll(`"ref":"${from}"`, `"ref":"${to}"`)));
const getsToRefs = (x, u, to) => mapOps(x, (o) => (isGetOf(o, u) ? { ref: to } : o));
const refsToGets = (x, u, from) => {
    const walk = (y) => {
        if (Array.isArray(y))
            return y.map(walk);
        if (!y || typeof y !== "object")
            return y;
        if (y.ref === from && Object.keys(y).length === 1)
            return { op: "cap.st.get", args: [{ ref: u }] };
        const o = {};
        for (const [k, v] of Object.entries(y))
            o[k] = k === "ty" || k === "attrs" ? v : walk(v);
        return o;
    };
    return walk(x);
};
export class To11 {
    module;
    gapLines;
    hints = {};
    constructor(module, gapLines = {}) {
        this.module = module;
        this.gapLines = gapLines;
    }
    syn(p, what) {
        return uidOf(`${this.module}${p}/${what}`);
    }
    decl(d, p) {
        if (d.kind === "fn" || d.kind === "init")
            return { ...d, body: { ...d.body, body: this.body(d.body.body, `${p}/body/body`) } };
        if (d.kind === "const")
            return { ...d, value: this.arg(d.value, `${p}/value`, true) };
        if (d.kind === "struct")
            return { ...d, body: this.body(d.body, `${p}/body`) };
        return d;
    }
    /** A statement list; a bare block is spelling, its statements spliced in place (1.2, section 6.3). */
    body(xs, p) {
        const out = [];
        this.flat(xs, p, out);
        return out;
    }
    flat(xs, p, out) {
        for (const x of xs) {
            if (isOp(x) && x.op === "core.block") {
                const at = out.length;
                const key = `${p}/${at}#block`;
                const slot = this.hints[key] ? this.hints[key].split(",").length : 0;
                const inner = x.regions[0].body;
                if (!inner.length)
                    out.push({ op: "core.none" });
                else
                    this.flat(inner, p, out);
                const entries = this.hints[key] ? this.hints[key].split(",") : [];
                entries.splice(slot, 0, `${inner.length ? out.length - at : 0}/${x.uid ?? ""}`);
                this.hints[key] = entries.join(",");
                continue;
            }
            out.push(this.arg(x, `${p}/${out.length}`, true));
        }
    }
    region(r, p) {
        return { ...r, body: this.body(r.body, `${p}/body`) };
    }
    args(xs, p) {
        return xs?.map((x, i) => this.arg(x, `${p}/${i}`, false));
    }
    regions(rs, p) {
        return rs?.map((r, i) => this.region(r, `${p}/${i}`));
    }
    /** A value where an op is required: refs and literals are wrapped in core.id (1.2's region result). */
    wrap(x, p, hint = "w") {
        if (isOp(x))
            return x;
        this.hints[p] = hint;
        return { op: "core.id", args: [x] };
    }
    /** A literal standing for a private literal op; wrapped when an op is required. */
    lit(v, p, need, hint) {
        if (!need) {
            this.hints[p] = hint;
            return { lit: v };
        }
        this.hints[`${p}/args/0`] = hint;
        return this.wrap({ lit: v }, p);
    }
    arg(x, p, need) {
        if (!isOp(x))
            return need ? this.wrap(x, p) : x;
        const o = x;
        const a = o.args;
        const sub = () => ({ args: this.args(a, `${p}/args`), regions: this.regions(o.regions, `${p}/regions`) });
        switch (o.op) {
            case "core.ret":
                return keep(o, { ...strip(o, "uid"), op: "eff.return", ...sub() });
            case "core.id": {
                // the private wrapper that lets a reference or literal carry forms
                const inner = a[0];
                if (isOp(inner))
                    throw new Error("core.id around an op");
                this.hints[p] = "id";
                return need ? keep(o, { op: "core.id", args: [inner] }) : inner;
            }
            case "core.text":
                return this.lit(a[0].lit, p, need, "text");
            case "core.num":
                return this.lit(a[0].lit, p, need, "num");
            case "core.regex":
                return this.lit(o.attrs.source, p, need, "regex");
            case "core.discard":
                this.hints[p] = "void";
                return keep(o, { op: "core.let", args: [this.arg(a[0], `${p}/args/0`, false)], regions: [{ params: [{ uid: this.syn(p, "void"), ty: { k: "dyn" } }], body: [{ op: "core.none" }] }] });
            case "core.assume": {
                // an unchecked downcast: its target is the attribute, not the op's type
                const to = o.ty ?? { k: "dyn" };
                if (!o.ty)
                    this.hints[p] = "assume:noty";
                return { op: "core.assume", ...(o.uid ? { uid: o.uid } : {}), args: this.args(a, `${p}/args`), attrs: { ...(o.attrs ?? {}), to } };
            }
            case "core.f64-mod":
                return keep(o, { ...strip(o, "uid"), op: "core.f64-rem", ...sub() });
            case "core.index":
                return keep(o, { ...strip(o, "uid"), op: "core.list-get", ...sub() });
            case "core.unit":
                this.hints[p] = "unit";
                return keep(o, { op: "core.none" });
            case "core.dyn-get":
                if (a.length === 1) {
                    this.hints[p] = "dot";
                    const attrs = strip(o.attrs, "key");
                    return keep(o, { ...strip(o, "uid", "attrs"), args: [this.arg(a[0], `${p}/args/0`, false), { lit: o.attrs.key }], ...(Object.keys(attrs).length ? { attrs } : {}) });
                }
                break;
            case "core.dyn-is":
                // typeof x === "tag" is a dyn-kind comparison; a representation test keeps its kind
                if (o.attrs?.tag !== undefined) {
                    this.hints[p] = "typeof";
                    return keep(o, { op: "core.eq", args: [{ op: "core.dyn-kind", args: [this.arg(a[0], `${p}/args/0/args/0`, false)] }, { lit: o.attrs.tag }] });
                }
                break;
            case "core.falsy":
                this.hints[p] = "falsy";
                return keep(o, { op: "core.not", args: [{ op: "core.truthy", args: [this.arg(a[0], `${p}/args/0/args/0`, false)] }] });
            case "core.ite":
                if (!o.regions) {
                    this.hints[p] = "expr";
                    return keep(o, { op: "core.ite", args: [this.arg(a[0], `${p}/args/0`, false)], regions: [1, 2].map((i, j) => ({ params: [], body: [this.arg(a[i], `${p}/regions/${j}/body/0`, true)] })) });
                }
                // an if with no else is 1.2's core.when; an empty else stays ite
                if (o.regions.length === 1)
                    return keep(o, { ...strip(o, "uid"), op: "core.when", ...sub() });
                break;
            case "eff.while":
                return keep(o, { op: "eff.while", regions: [{ params: [], body: [this.arg(a[0], `${p}/regions/0/body/0`, true)] }, this.region(o.regions[0], `${p}/regions/1`)] });
            case "cap.st.new":
                return keep(o, { op: "core.let", args: [{ op: "cap.st.new", args: [this.arg(a[0], `${p}/args/0/args/0`, false)] }], regions: this.regions(o.regions, `${p}/regions`), ...(o.ty ? { ty: o.ty } : {}) });
            case "cap.fail.catch": {
                if (!o.regions)
                    break;
                const [body, handler] = o.regions;
                const h = handler.params.length ? handler : { ...handler, params: [{ uid: this.syn(p, "err"), ty: { k: "dyn" } }] };
                if (!handler.params.length)
                    this.hints[p] = "nobind";
                return keep(o, { op: "cap.fail.catch", regions: [this.region(body, `${p}/regions/0`), this.region(h, `${p}/regions/1`)] });
            }
            case "cap.fail.bracket": {
                const [body, fin] = o.regions;
                const r = (x, i) => this.region({ ...x, params: [{ uid: this.syn(p, `r${i}`), ty: { k: "unit" } }] }, `${p}/regions/${i}`);
                return keep(o, { op: "cap.fail.bracket", regions: [{ params: [], body: [] }, r(body, 1), r(fin, 2)] });
            }
            case "core.param-default":
                this.hints[p] = "pdef";
                return keep(o, { op: "core.let", args: [{ op: "core.option-or", args: [a[0], this.arg(a[1], `${p}/args/0/args/1`, false)] }], regions: this.regions(o.regions, `${p}/regions`) });
            case "core.let-fields":
                return this.letFields(o, p);
            case "core.let-items":
                return this.letItems(o, p);
            case "core.record-extend":
                // spread members and computed keys: 1.2's record-merge, its parts the fields in source order
                return keep(o, { op: "core.record-merge", args: this.args(a, `${p}/args`), attrs: { ...strip(o.attrs, "fields"), parts: o.attrs.fields } });
            case "core.list-concat":
                if (a.length === 1) {
                    this.hints[p] = "pad";
                    return keep(o, { op: "core.list-concat", args: [this.arg(a[0], `${p}/args/0`, false), { op: "core.list" }] });
                }
                break;
            case "core.gap":
                return { op: "gap.unraised", uid: o.attrs.gap, attrs: { construct: o.attrs.what ?? "unraised", lines: this.gapLines[o.attrs.gap] ?? 1 } };
            case "core.switch":
                return keep(o, { ...strip(o, "uid"), op: "eff.switch", ...sub() });
            case "eff.for":
                return this.forLoop(o, p);
            case "eff.clo": {
                const row = o.attrs?.row ?? [];
                const attrs = strip(o.attrs ?? {}, "row");
                return keep(o, { op: "eff.clo", attrs: { ...attrs, row: { effects: row } }, regions: this.regions(o.regions, `${p}/regions`) });
            }
        }
        return keep(o, { ...strip(o, "uid"), ...sub() });
    }
    /**
     * A C-style for: 1.2's eff.for(init) {test} {body} {step}. When the body never assigns the loop variable,
     * the loop value is the number and each region binds it; otherwise the value is the variable's ref.
     */
    forLoop(o, p) {
        const [init, cond, step] = o.args;
        const r = o.regions[0];
        const i = r.params[0].uid;
        const t = this.syn(p, "test");
        const s = this.syn(p, "step");
        const stepSetsI = isOp(step) && step.op === "cap.st.set" && step.args[0]?.ref === i && !step.uid;
        const noStep = isOp(step) && step.op === "core.unit";
        const valueForm = (stepSetsI || noStep) && !writes(r.body, i) && !bareRef(r.body, i) && !bareRef(cond, i) && !(stepSetsI && bareRef(step.args[1], i));
        const param = (u) => ({ uid: u, ty: r.params[0].ty });
        if (valueForm) {
            this.hints[p] = noStep ? "for:v0" : "for:v";
            const next = noStep ? { ref: s } : getsToRefs(step.args[1], i, s);
            return keep(o, {
                op: "eff.for",
                args: [this.arg(init, `${p}/args/0`, false)],
                regions: [
                    { params: [param(t)], body: [this.arg(getsToRefs(cond, i, t), `${p}/regions/0/body/0`, true)] },
                    { params: r.params, body: this.body(getsToRefs(r.body, i, i), `${p}/regions/1/body`) },
                    { params: [param(s)], body: [this.arg(next, `${p}/regions/2/body/0`, true)] },
                ],
            });
        }
        this.hints[p] = noStep ? "for:r0" : "for:r";
        const ref = { k: "dyn" };
        const stepBody = noStep ? [] : [this.arg(renameRef(step, i, s), `${p}/regions/2/body/0`, true)];
        return keep(o, {
            op: "eff.for",
            args: [{ op: "cap.st.new", args: [this.arg(init, `${p}/args/0/args/0`, false)] }],
            regions: [
                { params: [{ uid: t, ty: ref }], body: [this.arg(renameRef(cond, i, t), `${p}/regions/0/body/0`, true)] },
                { params: r.params, body: this.body(r.body, `${p}/regions/1/body`) },
                { params: [{ uid: s, ty: ref }], body: [...stepBody, this.arg({ ref: s }, `${p}/regions/2/body/${stepBody.length}`, true)] },
            ],
        });
    }
    /** Array destructuring is a let of the value and a let per position read from it. */
    letItems(o, p) {
        const at = o.attrs.at;
        const defaults = (o.attrs.defaults ?? {});
        const r = o.regions[0];
        const tmp = this.syn(p, "tmp");
        this.hints[p] = `items:${at.join(",")}`;
        let q = `${p}/regions/0/body/0`;
        const top = { params: [{ uid: tmp, ty: { k: "dyn" } }], body: [] };
        let cur = top;
        at.forEach((idx, i) => {
            const read = { op: "core.list-get", args: [{ ref: tmp }, { lit: idx }] };
            const v = defaults[i] !== undefined ? { op: "core.option-or", args: [read, this.arg(defaults[i], `${q}/args/0/args/1`, false)] } : read;
            const inner = { op: "core.let", args: [v], regions: [{ params: [r.params[i]], body: [] }] };
            cur.body.push(inner);
            cur = inner.regions[0];
            q = `${q}/regions/0/body/0`;
        });
        cur.body = this.body(r.body, q.slice(0, q.lastIndexOf("/")));
        return keep(o, { op: "core.let", args: [this.arg(o.args[0], `${p}/args/0`, false)], regions: [top] });
    }
    /** Destructuring is a let of the value and a let per field read from it. */
    letFields(o, p) {
        const fields = o.attrs.fields;
        const defaults = (o.attrs.defaults ?? {});
        const r = o.regions[0];
        const tmp = this.syn(p, "tmp");
        this.hints[p] = `fields:${fields.length}`;
        let q = `${p}/regions/0/body/0`;
        const top = { params: [{ uid: tmp, ty: { k: "dyn" } }], body: [] };
        let at = top;
        fields.forEach((f, i) => {
            const read = f.startsWith("#") ? { op: "core.dyn-get", args: [{ ref: tmp }, { lit: f.slice(1) }] } : { op: "core.get", args: [{ ref: tmp }], attrs: { field: f } };
            const v = defaults[i] !== undefined ? { op: "core.option-or", args: [read, this.arg(defaults[i], `${q}/args/0/args/1`, false)] } : read;
            const inner = { op: "core.let", args: [v], regions: [{ params: [r.params[i]], body: [] }] };
            at.body.push(inner);
            at = inner.regions[0];
            q = `${q}/regions/0/body/0`;
        });
        const tail = q.slice(0, q.lastIndexOf("/"));
        at.body = this.body(r.body, tail);
        return keep(o, { op: "core.let", args: [this.arg(o.args[0], `${p}/args/0`, false)], regions: [top] });
    }
}
export class From11 {
    hints;
    constructor(hints) {
        this.hints = hints;
    }
    decl(d, p) {
        if (d.kind === "fn" || d.kind === "init")
            return { ...d, body: { ...d.body, body: this.body(d.body.body, `${p}/body/body`) } };
        if (d.kind === "const")
            return { ...d, value: this.arg(d.value, `${p}/value`) };
        if (d.kind === "struct")
            return { ...d, body: this.body(d.body, `${p}/body`) };
        return d;
    }
    /** A statement list, regrouping the bare blocks the store spliced in. */
    body(xs, p) {
        const skip = new Map();
        const parse = (from, to) => {
            const out = [];
            let j = from;
            while (j < to) {
                const entries = this.hints[`${p}/${j}#block`]?.split(",") ?? [];
                const k = skip.get(j) ?? 0;
                if (k < entries.length) {
                    skip.set(j, k + 1);
                    const [cnt, uid] = entries[k].split("/");
                    const n = Number(cnt);
                    const inner = n ? parse(j, j + n) : [];
                    out.push({ op: "core.block", ...(uid ? { uid } : {}), regions: [{ params: [], body: inner }] });
                    j += n || 1;
                    continue;
                }
                out.push(this.arg(xs[j], `${p}/${j}`));
                j++;
            }
            return out;
        };
        return parse(0, xs.length);
    }
    region(r, p) {
        return { ...r, body: this.body(r.body, `${p}/body`) };
    }
    args(xs, p) {
        return xs?.map((x, i) => this.arg(x, `${p}/${i}`));
    }
    regions(rs, p) {
        return rs?.map((r, i) => this.region(r, `${p}/${i}`));
    }
    litOp(x, h) {
        if (h === "text")
            return { op: "core.text", args: [{ lit: x.lit }] };
        if (h === "num")
            return { op: "core.num", args: [{ lit: x.lit }] };
        return { op: "core.regex", attrs: { source: x.lit } };
    }
    arg(x, p) {
        const h = this.hints[p];
        if (!isOp(x)) {
            if (h === "text" || h === "num" || h === "regex")
                return this.litOp(x, h);
            if (h === "id")
                return { op: "core.id", args: [x] };
            return x;
        }
        const o = x;
        const a = o.args;
        const sub = () => ({ args: this.args(a, `${p}/args`), regions: this.regions(o.regions, `${p}/regions`) });
        if (h === "w") {
            const inner = a[0];
            const ih = this.hints[`${p}/args/0`];
            return ih ? this.litOp(inner, ih) : inner;
        }
        if (h === "id")
            return keep(o, { op: "core.id", args: [a[0]] });
        switch (h) {
            case "void":
                return keep(o, { op: "core.discard", args: [this.arg(a[0], `${p}/args/0`)] });
            case "unit":
                return keep(o, { op: "core.unit" });
            case "dot": {
                const attrs = { key: a[1].lit, ...(o.attrs ?? {}) };
                return keep(o, { ...strip(o, "uid"), args: [this.arg(a[0], `${p}/args/0`)], attrs });
            }
            case "typeof":
                return keep(o, { op: "core.dyn-is", args: [this.arg(a[0].args[0], `${p}/args/0/args/0`)], attrs: { tag: a[1].lit } });
            case "falsy":
                return keep(o, { op: "core.falsy", args: [this.arg(a[0].args[0], `${p}/args/0/args/0`)] });
            case "expr":
                return keep(o, { op: "core.ite", args: [this.arg(a[0], `${p}/args/0`), ...o.regions.map((r, j) => this.arg(r.body[0], `${p}/regions/${j}/body/0`))] });
            case "nobind": {
                const [b, hd] = o.regions;
                return keep(o, { op: "cap.fail.catch", regions: [this.region(b, `${p}/regions/0`), this.region({ ...hd, params: [] }, `${p}/regions/1`)] });
            }
            case "pdef":
                return keep(o, { op: "core.param-default", args: [a[0].args[0], this.arg(a[0].args[1], `${p}/args/0/args/1`)], regions: this.regions(o.regions, `${p}/regions`) });
            case "pad":
                return keep(o, { op: "core.list-concat", args: [this.arg(a[0], `${p}/args/0`)] });
        }
        if (h?.startsWith("fields:"))
            return this.letFields(o, p, Number(h.slice(7)));
        if (h?.startsWith("items:"))
            return this.letItems(o, p, h.slice(6) ? h.slice(6).split(",").map(Number) : []);
        if (h?.startsWith("for:"))
            return this.forLoop(o, p, h.slice(4));
        switch (o.op) {
            case "eff.return":
                return keep(o, { ...strip(o, "uid"), op: "core.ret", ...sub() });
            case "core.assume": {
                const { to, ...rest } = o.attrs ?? {};
                return { op: "core.assume", ...(o.uid ? { uid: o.uid } : {}), args: this.args(a, `${p}/args`), ...(Object.keys(rest).length ? { attrs: rest } : {}), ...(h === "assume:noty" ? {} : { ty: to }) };
            }
            case "core.f64-rem":
                return keep(o, { ...strip(o, "uid"), op: "core.f64-mod", ...sub() });
            case "core.list-get":
                return keep(o, { ...strip(o, "uid"), op: "core.index", ...sub() });
            case "core.when":
                return keep(o, { ...strip(o, "uid"), op: "core.ite", ...sub() });
            case "eff.while":
                return keep(o, { op: "eff.while", args: [this.arg(o.regions[0].body[0], `${p}/regions/0/body/0`)], regions: [this.region(o.regions[1], `${p}/regions/1`)] });
            case "core.let":
                if (isOp(a[0]) && a[0].op === "cap.st.new")
                    return keep(o, { op: "cap.st.new", args: [this.arg(a[0].args[0], `${p}/args/0/args/0`)], regions: this.regions(o.regions, `${p}/regions`), ...(o.ty ? { ty: o.ty } : {}) });
                break;
            case "cap.fail.bracket": {
                const r = (i) => ({ ...this.region(o.regions[i], `${p}/regions/${i}`), params: [] });
                return keep(o, { op: "cap.fail.bracket", regions: [r(1), r(2)] });
            }
            case "core.record-merge":
                return keep(o, { op: "core.record-extend", args: this.args(a, `${p}/args`), attrs: { ...strip(o.attrs, "parts"), fields: o.attrs.parts } });
            case "gap.unraised":
                return { op: "core.gap", attrs: { gap: o.uid, what: o.attrs.construct } };
            case "eff.switch":
                return keep(o, { ...strip(o, "uid"), op: "core.switch", ...sub() });
            case "eff.clo": {
                const row = o.attrs?.row?.effects ?? [];
                return keep(o, { op: "eff.clo", regions: this.regions(o.regions, `${p}/regions`), attrs: { ...strip(o.attrs ?? {}, "row"), row } });
            }
        }
        return keep(o, { ...strip(o, "uid"), ...sub() });
    }
    forLoop(o, p, form) {
        const [test, body, step] = o.regions;
        const i = body.params[0].uid;
        const t = test.params[0].uid;
        const s = step.params[0].uid;
        const b = this.body(body.body, `${p}/regions/1/body`);
        const cond0 = this.arg(test.body[0], `${p}/regions/0/body/0`);
        if (form.startsWith("v")) {
            const next = form === "v0" ? { op: "core.unit" } : null;
            const stepV = next ?? this.arg(step.body[0], `${p}/regions/2/body/0`);
            return keep(o, {
                op: "eff.for",
                args: [this.arg(o.args[0], `${p}/args/0`), refsToGets(cond0, i, t), next ?? { op: "cap.st.set", args: [{ ref: i }, refsToGets(stepV, i, s)] }],
                regions: [{ params: body.params, body: refsToGets(b, i, i) }],
            });
        }
        const init = this.arg(o.args[0].args[0], `${p}/args/0/args/0`);
        const stepOp = form === "r0" ? { op: "core.unit" } : renameRef(this.arg(step.body[0], `${p}/regions/2/body/0`), s, i);
        return keep(o, { op: "eff.for", args: [init, renameRef(cond0, t, i), stepOp], regions: [{ params: body.params, body: b }] });
    }
    letItems(o, p, at) {
        const params = [];
        const defaults = {};
        let cur = o.regions[0];
        let q = `${p}/regions/0/body/0`;
        at.forEach((_, i) => {
            const inner = cur.body[0];
            const v = inner.args[0];
            if (v.op === "core.option-or")
                defaults[i] = this.arg(v.args[1], `${q}/args/0/args/1`);
            params.push(inner.regions[0].params[0]);
            cur = inner.regions[0];
            q = `${q}/regions/0/body/0`;
        });
        const attrs = { at, ...(Object.keys(defaults).length ? { defaults } : {}) };
        return keep(o, { op: "core.let-items", args: [this.arg(o.args[0], `${p}/args/0`)], attrs, regions: [{ params, body: this.body(cur.body, q.slice(0, q.lastIndexOf("/"))) }] });
    }
    letFields(o, p, n) {
        const fields = [];
        const params = [];
        const defaults = {};
        let at = o.regions[0];
        let q = `${p}/regions/0/body/0`;
        for (let i = 0; i < n; i++) {
            const inner = at.body[0];
            let v = inner.args[0];
            if (v.op === "core.option-or") {
                defaults[i] = this.arg(v.args[1], `${q}/args/0/args/1`);
                v = v.args[0];
            }
            fields.push(v.op === "core.dyn-get" ? `#${v.args[1].lit}` : v.attrs.field);
            params.push(inner.regions[0].params[0]);
            at = inner.regions[0];
            q = `${q}/regions/0/body/0`;
        }
        const tail = q.slice(0, q.lastIndexOf("/"));
        const attrs = { fields, ...(Object.keys(defaults).length ? { defaults } : {}) };
        return keep(o, { op: "core.let-fields", args: [this.arg(o.args[0], `${p}/args/0`)], attrs, regions: [{ params, body: this.body(at.body, tail) }] });
    }
}
/** Order-insensitive structural equality, for the lossless check from11(to11(x)) == x. */
export function sameTree(x, y) {
    if (x === y)
        return true;
    if (Array.isArray(x))
        return Array.isArray(y) && x.length === y.length && x.every((v, i) => sameTree(v, y[i]));
    if (x && y && typeof x === "object" && typeof y === "object") {
        const kx = Object.keys(x).filter((k) => x[k] !== undefined);
        const ky = Object.keys(y).filter((k) => y[k] !== undefined);
        return kx.length === ky.length && kx.every((k) => sameTree(x[k], y[k]));
    }
    return false;
}
