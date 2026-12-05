// The TypeScript lifter: source module -> the lifter's private ops plus spelling forms. convert.js
// raises the private ops to the stored Spec IR 1.1 form. Every construct goes through one rule table; source
// with no rule becomes a gap that keeps its text (the unrepresented tier), and nothing low is ever stored.
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import path from "node:path";
import ts from "typescript5";
import { project } from "../config.js";
import { ALIASES, HOST, HOST_ORIGINS, PACKAGES } from "../bindings.js";
import { opSig } from "../catalogue.js";
import { generatedEntry } from "../packs.js";
import { originOf } from "../origin.js";
const isStatementNode = (n) => ts.isBlock(n.parent) || ts.isSourceFile(n.parent) || ts.isCaseClause(n.parent) || ts.isDefaultClause(n.parent) || (ts.isStatement(n) && !ts.isExpressionStatement(n.parent));
/** Thrown by a rule that cannot give a clean replacement; the enclosing statement becomes a gap. */
export class Unlifted extends Error {
    node;
    what;
    constructor(node, what) {
        super(what);
        this.node = node;
        this.what = what;
    }
}
/** Ops the lowerer spells natively; a binding that means one of them is marked so it keeps its own spelling. */
export const NATIVE = new Set(["core.dyn-is", "core.list-concat", "eff.widen", "eff.for-each", "core.concat", "core.not", "core.get", "core.dyn-get", "core.index", "core.call", "eff.apply", "core.record", "core.list", "core.ite", "core.option-or", "core.eq", "core.ne", "cap.st.set", "cap.st.get", "cap.st.set-key", "core.hex-encode", "core.base64-encode", "cap.crypto.digest"]);
/** Optional chaining (1.2): `head` where `?.` tests the receiver, `link` on the later accesses of the chain. */
export function optOf(n) {
    if (n.questionDotToken)
        return { opt: "head" };
    return n.flags & ts.NodeFlags.OptionalChain ? { opt: "link" } : undefined;
}
export const uidOf = (birth) => `u-${createHash("sha256").update(birth).digest("hex").slice(0, 12)}`;
// A symbol-keyed member's escaped name (`__@iterator@<n>`) ends in the checker's process-global symbol id;
// without it the name, and the uid born from it, does not depend on what was checked before.
export const stableName = (name) => name.replace(/^(__@.+)@\d+$/, "$1");
const TS_LIB = path.dirname(createRequire(import.meta.url).resolve("typescript5/lib/lib.d.ts"));
const NUMERIC = (t) => !!(t.flags & ts.TypeFlags.NumberLike);
const STRINGY = (t) => !!(t.flags & ts.TypeFlags.StringLike);
const BOOLY = (t) => !!(t.flags & ts.TypeFlags.BooleanLike);
export const isHost = (origin) => origin.startsWith("ts-lib:") || HOST_ORIGINS.includes(origin);
export class Lifter {
    program;
    checker;
    sf;
    file;
    modUid = "";
    codes = new Set();
    names = {};
    dialects = new Set();
    binderUid = new Map();
    mutable = new Set();
    gaps = [];
    casts = 0;
    counter = 0;
    declUid = "";
    /** How each binding entry is spelt in TypeScript (the plugin's pack spelling, not per site). */
    entrySpelling = {};
    usedPacks = new Map(); // pack -> entries used (for import-line tiers)
    /** Outlined units: op uid -> code lines (the spelling layer's spans). */
    units = [];
    unitRanges = {};
    /** Lines a unit shares with its parent (1.2, 9.2): its first or last line also holds the parent's code. */
    shared = {};
    gapList = [];
    /** Member uids declared by a type in this module, and members referenced with where they are declared. */
    declaredMembers = new Set();
    memberRefs = new Map(); // member uid -> declaring module uid
    constructor(program) {
        this.program = program;
        this.checker = program.getTypeChecker();
    }
    // ---------- identity ----------
    rel(f) {
        if (project.typescriptLib !== null && path.dirname(path.resolve(f)) === TS_LIB) return `${project.typescriptLib}/${path.basename(f)}`;
        return path.relative(project.root, f).replaceAll("\\", "/");
    }
    declUidFor(d) {
        const n = ts.getNameOfDeclaration(d);
        // a type sharing its name with a value (`const X = ...; type X = ...`) is a second declaration
        const typeTwin = (ts.isTypeAliasDeclaration(d) || ts.isInterfaceDeclaration(d)) && n && (this.checker.getSymbolAtLocation(n)?.flags ?? 0) & ts.SymbolFlags.Value;
        return uidOf(`${this.rel(d.getSourceFile().fileName)}#${n ? n.getText() : d.pos}${typeTwin ? ":type" : ""}`);
    }
    bind(node, name) {
        const u = uidOf(`${this.declUid}/${this.counter++}:${name}`);
        this.binderUid.set(node, u);
        this.names[u] = name;
        return u;
    }
    use(dialectOfOp) {
        this.dialects.add(dialectOfOp.slice(0, dialectOfOp.lastIndexOf(".")));
    }
    mk(op, rest = {}) {
        this.use(op);
        return { op, ...rest };
    }
    linesOf(n) {
        const s = this.sf.getLineAndCharacterOfPosition(n.getStart(this.sf)).line;
        const e = this.sf.getLineAndCharacterOfPosition(n.getEnd()).line;
        let k = 0;
        for (let l = s; l <= e; l++)
            if (this.codes.has(l))
                k++;
        return k;
    }
    /** Record an op as an outlined unit: a uid and its line count, so its tier is scored apart. */
    unit(op, n, min = 3) {
        const lines = this.linesOf(n);
        if (lines < min || op.uid)
            return op;
        op.uid = uidOf(`${this.modUid}/unit:${n.getStart(this.sf)}:${n.getEnd()}:${op.op}`);
        this.units.push([op.uid, lines]);
        const sh = this.sharedOf(n, lines);
        if (sh)
            this.shared[op.uid] = sh;
        this.unitRanges[op.uid] = [n.getStart(this.sf), n.getEnd()];
        return op;
    }
    sharedOf(n, lines) {
        if (!lines)
            return 0;
        const text = this.sf.text;
        const s = n.getStart(this.sf);
        const e = n.getEnd();
        const ls = text.lastIndexOf("\n", s - 1) + 1;
        let le = text.indexOf("\n", e);
        if (le < 0)
            le = text.length;
        const code = (t) => /\S/.test(t.replace(/\/\*.*?\*\//g, "").replace(/\/\/.*$/, ""));
        const before = code(text.slice(ls, s));
        const after = code(text.slice(e, le));
        const one = this.sf.getLineAndCharacterOfPosition(s).line === this.sf.getLineAndCharacterOfPosition(e).line;
        return Math.min(lines, one ? (before || after ? 1 : 0) : (before ? 1 : 0) + (after ? 1 : 0));
    }
    /** Source the lifter cannot represent: kept as text, counted unrepresented. */
    gap(n, what) {
        const start = this.sf.getLineAndCharacterOfPosition(n.getStart(this.sf)).line + 1;
        const end = this.sf.getLineAndCharacterOfPosition(n.getEnd()).line + 1;
        this.gaps.push(`${what} @${start}`);
        // a node lifted twice (the read and the write of `a ??= b`) gets a second uid
        const birth = `${this.modUid}/gap:${n.getStart(this.sf)}:${n.getEnd()}`;
        let uid = uidOf(birth);
        for (let k = 1; this.gapList.some((g) => g.uid === uid); k++)
            uid = uidOf(`${birth}/${k}`);
        this.gapList.push({ uid, construct: what, start, end, lines: this.linesOf(n), text: n.getText(this.sf), ...(isStatementNode(n) ? { stmt: true } : {}), pos: [n.getStart(this.sf), n.getEnd()] });
        const sh = this.sharedOf(n, this.linesOf(n));
        if (sh)
            this.shared[uid] = sh;
        return this.mk("core.gap", { attrs: { gap: uid, what } });
    }
    /** Run a rule; on Unlifted, roll back what it recorded and return a gap for the whole node. */
    guarded(n, run, onGap) {
        const marks = [this.gapList.length, this.units.length, this.gaps.length];
        const members = this.declaredMembers.size;
        try {
            return run();
        }
        catch (e) {
            if (!(e instanceof Unlifted))
                throw e;
            this.dropMembers(members);
            this.gapList.length = marks[0];
            this.units.length = marks[1];
            this.gaps.length = marks[2];
            return onGap(this.gap(n, e.what));
        }
    }
    /** Forget members declared after the first `keep`: the types that declared them were rolled back. */
    dropMembers(keep) {
        [...this.declaredMembers].slice(keep).forEach((u) => this.declaredMembers.delete(u));
    }
    // ---------- members (fields) ----------
    /** The uid of a member declaration: where it was born. */
    memberUidOf(d) {
        return uidOf(`member:${this.rel(d.getSourceFile().fileName)}#${d.getStart(d.getSourceFile())}`);
    }
    /** A member uid this module declares in one of its types (a fresh copy if it is declared already). */
    declareMember(d, name) {
        let u = d ? this.memberUidOf(d) : uidOf(`${this.declUid}/m${this.counter++}:${name}`);
        if (this.declaredMembers.has(u))
            u = uidOf(`${u}/copy${this.counter++}`);
        this.declaredMembers.add(u);
        this.names[u] = name;
        return u;
    }
    copyMember(name) {
        const u = uidOf(`${this.declUid}/m${this.counter++}:${name}`);
        this.declaredMembers.add(u);
        this.names[u] = name;
        return u;
    }
    /** A reference to a member by its declaration: a uid, or `#name` when no declaration is known (a dyn key). */
    memberRef(sym, name) {
        const d = sym?.declarations?.[0];
        if (!d || !(sym.flags & (ts.SymbolFlags.Property | ts.SymbolFlags.Method | ts.SymbolFlags.GetAccessor | ts.SymbolFlags.SetAccessor)))
            return `#${name}`;
        const u = this.memberUidOf(d);
        this.names[u] ??= name;
        const f = d.getSourceFile().fileName;
        const origin = originOf(d);
        this.memberRefs.set(u, origin.startsWith("repo:") ? uidOf(`module:${this.rel(f)}`) : uidOf(`module:lib:${origin}`));
        return u;
    }
    // ---------- types ----------
    tyOfType(t, depth = 0) {
        const c = this.checker;
        if (t.flags & ts.TypeFlags.Any || t.flags & ts.TypeFlags.Unknown)
            return { k: "dyn" };
        if (t.flags & ts.TypeFlags.StringLiteral)
            return { k: "refine", of: { k: "str" }, pred: { in: [t.value] } };
        if (t.flags & ts.TypeFlags.NumberLiteral)
            return { k: "refine", of: { k: "f64" }, pred: { in: [t.value] } };
        if (STRINGY(t))
            return { k: "str" };
        if (NUMERIC(t))
            return { k: "f64" };
        if (BOOLY(t))
            return { k: "bool" };
        if (t.flags & (ts.TypeFlags.Void | ts.TypeFlags.Undefined | ts.TypeFlags.Null))
            return { k: "unit" };
        if (t.flags & ts.TypeFlags.Never)
            return { k: "sum", variants: [] };
        if (t.isUnion()) {
            const parts = t.types.filter((x) => !(x.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)));
            if (parts.length < t.types.length)
                return { k: "option", of: parts.length === 1 ? this.tyOfType(parts[0], depth) : this.tyOfType(c.getUnionType?.(parts) ?? parts[0], depth) };
            if (parts.every((x) => x.flags & ts.TypeFlags.StringLiteral))
                return { k: "refine", of: { k: "str" }, pred: { in: parts.map((x) => x.value) } };
            if (parts.every((x) => x.flags & ts.TypeFlags.BooleanLiteral))
                return { k: "bool" };
            return { k: "sum", variants: parts.map((x, i) => ({ uid: uidOf(`${this.declUid}/v${this.counter++}:${i}`), ty: depth > 2 ? { k: "dyn" } : this.tyOfType(x, depth + 1) })) };
        }
        const sym = t.aliasSymbol ?? t.getSymbol();
        const name = sym?.getName();
        if (sym?.declarations?.[0]) {
            const origin = originOf(sym.declarations[0]);
            const mapped = this.libType(origin, name ?? "");
            if (mapped)
                return mapped;
            if (origin.startsWith("repo:") && (t.aliasSymbol || sym.flags & (ts.SymbolFlags.Interface | ts.SymbolFlags.TypeAlias | ts.SymbolFlags.Class | ts.SymbolFlags.Enum)))
                return { k: "named", ref: this.declUidFor(typeDecl(sym)) };
        }
        const sigs = t.getCallSignatures();
        if (sigs.length) {
            const s = sigs[0];
            return { k: "fn", params: s.parameters.map((p) => (depth > 2 ? { k: "dyn" } : this.tyOfType(c.getTypeOfSymbol(p), depth + 1))), ret: depth > 2 ? { k: "dyn" } : this.tyOfType(s.getReturnType(), depth + 1), row: { effects: [] } };
        }
        if (c.isArrayType(t) || c.isTupleType(t)) {
            const el = c.getTypeArguments(t)[0];
            return { k: "list", of: el && depth < 4 ? this.tyOfType(el, depth + 1) : { k: "dyn" } };
        }
        const idx = t.getStringIndexType();
        if (idx)
            return { k: "map", key: { k: "str" }, value: this.tyOfType(idx, depth + 1) };
        if (t.flags & ts.TypeFlags.Object) {
            if (depth > 3 || t.getProperties().length > 64)
                return { k: "dyn" };
            // an inferred structural type restates members declared elsewhere: copies, never the declaration
            return { k: "record", fields: t.getProperties().map((p) => ({ uid: this.copyMember(stableName(p.getName())), ty: this.tyOfType(c.getTypeOfSymbol(p), depth + 1), ...(p.flags & ts.SymbolFlags.Optional ? { optional: true } : {}) })) };
        }
        return { k: "dyn" };
    }
    /** Library-owned types: capability types are abstract (neutral), the rest foreign (library-bound). */
    libType(origin, name) {
        const abs = (cap) => ({ k: "abstract", ref: uidOf(`abstract:${cap}`) });
        if (origin.startsWith("repo:"))
            return null;
        if (isHost(origin)) {
            // DOM objects are host capabilities; restating their hundreds of members as records is noise
            if (origin.startsWith("ts-lib:lib.dom"))
                return abs(`ui.dom.${name}`);
            if (["Array", "ReadonlyArray", "Promise", "Set", "ReadonlySet", "Record", "Map", "ReadonlyMap"].includes(name))
                return null;
            if (name === "Date")
                return { k: "instant" };
            if (["Uint8Array", "Buffer", "ArrayBuffer"].includes(name))
                return { k: "bytes" };
            if (["Response", "Request", "Headers", "RequestInit"].includes(name))
                return abs(`http.client.${name}`);
            if (name === "AbortSignal" || name === "DOMException" || name === "AbortController")
                return abs(`async.${name}`);
            if (name.startsWith("ReadableStream"))
                return abs(`stream.${name}`);
            if (name === "TextDecoder" || name === "TextEncoder")
                return abs(`core.${name}`);
            if (name === "Error")
                return abs("fail.error");
            if (name === "ProcessEnv" || name === "Env")
                return { k: "map", key: { k: "str" }, value: { k: "option", of: { k: "str" } } };
            if (name === "URL" || name === "URLSearchParams")
                return abs(`url.${name}`);
            return null;
        }
        if (origin === "@opentelemetry/api" || origin === "@opentelemetry/api-logs")
            return abs(`observe.${name}`);
        if (origin === "elysia" || origin === "@sinclair/typebox")
            return abs(`http.serve.${name}`);
        // tables, columns and query builders are relational schema and query values
        if (origin === "drizzle-orm")
            return abs(`persist.rel.${name}`);
        if (origin === "zod")
            return abs(`json.schema.${name}`);
        return { k: "foreign", binding: `${origin}.${name || "T"}` };
    }
    tyOfNode(n, fallback) {
        if (n)
            return this.tyOfType(this.checker.getTypeFromTypeNode(n));
        return fallback ? this.tyOfType(this.checker.getTypeAtLocation(fallback)) : { k: "dyn" };
    }
    // ---------- bindings ----------
    lookup(sym, key) {
        if (!sym?.declarations?.[0])
            return null;
        const origin = originOf(sym.declarations[0]);
        if (origin.startsWith("repo:"))
            return null;
        const host = isHost(origin);
        const k0 = host ? key : `${origin}|${key}`;
        const k = ALIASES[k0] ?? k0;
        const e = host ? HOST[k] : PACKAGES[k];
        if (e)
            return { ...e, key: k };
        return { ...generatedEntry(origin, key), key: `${origin}|${key}` };
    }
    qual(sym) {
        const parent = sym.parent;
        return parent && !(parent.flags & ts.SymbolFlags.ValueModule) ? `${this.checker.symbolToString(parent)}.${sym.getName()}` : sym.getName();
    }
    resolved(n) {
        const s = this.checker.getSymbolAtLocation(n);
        return s && s.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(s) : s;
    }
    libOp(e) {
        this.dialects.add(e.pack);
        const s = this.usedPacks.get(e.pack) ?? new Set();
        s.add(e.op);
        this.usedPacks.set(e.pack, s);
        return `${e.pack}.${e.op}`;
    }
    /**
     * The op a binding entry lifts to. With an exact means (or a domain means whose guard holds) it is the meant
     * op, its arguments mapped and a callback raised to a region; otherwise the entry's lib op (library-bound).
     * `bargs` are the binding's arguments in source order (a method's receiver first).
     */
    bindingOp(e, bargs, spelling, attrs, src) {
        const sig = e.means ? opSig(e.means) : undefined;
        const attrsFit = !attrs || Object.keys(attrs).every((k) => sig?.openAttrs || sig?.attrs?.[k]);
        const meant = attrsFit ? this.applyMeans(e, bargs, src, attrs) : null;
        const op = meant ? e.means : this.libOp(e);
        const sp = this.entrySpelling[e.key];
        const f = {};
        if (!sp)
            this.entrySpelling[e.key] = spelling;
        else
            for (const k of new Set([...Object.keys(sp), ...Object.keys(spelling)]))
                if (JSON.stringify(sp[k]) !== JSON.stringify(spelling[k]))
                    f[k] = spelling[k] ?? null;
        const via = this.defaultVia[op];
        if (!via)
            this.defaultVia[op] = e.key;
        else if (via !== e.key)
            f.via = e.key;
        if (meant?.layout)
            f.layout = meant.layout;
        if (meant && NATIVE.has(op))
            f.bound = true;
        const allAttrs = { ...(attrs ?? {}), ...(meant?.attrs ?? {}) };
        return this.mk(op, { args: meant ? meant.args : bargs, ...(Object.keys(allAttrs).length ? { attrs: allAttrs } : {}), ...(meant?.regions ? { regions: meant.regions } : {}), ...(Object.keys(f).length ? { f } : {}) });
    }
    /** Map binding arguments onto the meant op, or null when the site falls outside the means. */
    applyMeans(e, bargs, src, site = {}) {
        if (!e.means)
            return null;
        if (e.fidelity === "domain" && !(e.guard && src && e.guard(src, this.checker)))
            return null;
        const sig = opSig(e.means);
        if (!sig)
            return null;
        const fits = (args, attrs) => args.length >= sig.min && args.length <= sig.max && Object.entries(sig.attrs).every(([k, a]) => a.optional || attrs[k] !== undefined || site[k] !== undefined);
        const special = e.region !== undefined || e.attrs || e.drop || e.args || e.fixed;
        if (!special)
            return fits(bargs, {}) && !sig.regions?.length ? { args: bargs } : null;
        const layout = [];
        const attrs = { ...(e.fixed ?? {}) };
        let regions;
        let cbUid;
        const used = new Set();
        const attrAt = {};
        for (const [name, at] of Object.entries(e.attrs ?? {})) {
            const kind = sig.attrs[name]?.kind;
            const lit = (a) => !!a && "lit" in a && (kind === "int" ? Number.isInteger(a.lit) : kind === "num" || kind === "f64" ? typeof a.lit === "number" : typeof a.lit === "string");
            // a list of indexes: the first literal wins (one entry for a static call and a receiver call)
            const cands = Array.isArray(at) ? at : [at];
            if (cands.every((j) => j >= bargs.length))
                continue;
            const i = cands.find((j) => lit(bargs[j]));
            if (i === undefined)
                return null;
            attrs[name] = bargs[i].lit;
            attrAt[i] = name;
            used.add(i);
        }
        if (e.region !== undefined) {
            const cb = bargs[e.region];
            const want = sig.regions?.[0];
            if (!cb || !("op" in cb) || cb.op !== "eff.clo" || cb.regions[0].params.length !== want || cb.f?.typeParams)
                return null;
            const r = cb.regions[0];
            const async = (cb.attrs?.row ?? []).length > 0;
            regions = [{ ...r, f: { ...(cb.f ?? {}), ...(async ? { async: true } : {}) } }];
            cbUid = cb.uid;
            used.add(e.region);
        }
        else if (sig.regions?.length)
            return null;
        const dropped = {};
        for (const i of e.drop ?? []) {
            const s = src?.[i - (bargs.length - (src?.length ?? 0))];
            const a = bargs[i];
            if (!a)
                continue;
            if ("lit" in a)
                dropped[i] = a.lit;
            else if ("ref" in a && s && ts.isIdentifier(s))
                dropped[i] = { ref: a.ref };
            else
                return null;
            used.add(i);
        }
        const order = e.args ?? bargs.map((_, i) => i).filter((i) => !used.has(i));
        const args = order.filter((i) => i < bargs.length).map((i) => bargs[i]);
        if (bargs.some((_, i) => !used.has(i) && !order.includes(i)))
            return null;
        if (!fits(args, attrs))
            return null;
        bargs.forEach((_, i) => {
            if (e.region === i)
                layout.push("r");
            else if (attrAt[i] !== undefined)
                layout.push(`@${attrAt[i]}`);
            else if (i in dropped)
                layout.push(`d${JSON.stringify(dropped[i])}`);
            else
                layout.push(`a${args.indexOf(bargs[i])}`);
        });
        if (cbUid)
            this.units = this.units.filter(([u]) => u !== cbUid);
        const trivial = layout.every((x, i) => x === `a${i}`);
        return { args, ...(Object.keys(attrs).length ? { attrs } : {}), regions, ...(trivial ? {} : { layout }) };
    }
    defaultVia = {};
    closureLets = new Map();
    // ---------- expressions ----------
    expr(n) {
        const notes = this.exprNotes(n);
        const a0 = this.expr1(n);
        const a = notes ? this.withForm(a0, notes) : a0;
        // the formatter keeps a multi-line template that starts its own line there
        if ((ts.isTemplateExpression(n) || ts.isNoSubstitutionTemplateLiteral(n) || ts.isTaggedTemplateExpression(n)) && "op" in a && a.op !== "core.gap") {
            const lead = this.sf.text.slice(n.getFullStart(), n.getStart(this.sf));
            if (lead.includes("\n") && n.getText(this.sf).includes("\n"))
                a.f = { ...(a.f ?? {}), ownLine: true };
        }
        return a;
    }
    expr1(n) {
        const K = ts.SyntaxKind;
        const c = this.checker;
        if (ts.isParenthesizedExpression(n))
            return this.withForm(this.expr(n.expression), { paren: true });
        if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) {
            const lit = { lit: n.text };
            if (ts.isStringLiteral(n) && n.getText(this.sf) !== printedString(n.text))
                return this.mk("core.text", { args: [lit], f: { raw: n.getText(this.sf) } });
            return ts.isNoSubstitutionTemplateLiteral(n) ? this.mk("core.text", { args: [lit], f: { template: true, ...(n.rawText !== undefined && n.rawText !== escapeTemplate(n.text) ? { raws: [n.rawText] } : {}) } }) : lit;
        }
        if (ts.isNumericLiteral(n)) {
            const v = Number(n.text.replaceAll("_", ""));
            return n.getText(this.sf) === String(v) ? { lit: v } : this.mk("core.num", { args: [{ lit: v }], f: { raw: n.getText(this.sf) } });
        }
        if (n.kind === K.TrueKeyword)
            return { lit: true };
        if (n.kind === K.FalseKeyword)
            return { lit: false };
        if (n.kind === K.NullKeyword)
            return this.mk("core.none");
        if (ts.isRegularExpressionLiteral(n))
            return this.mk("core.regex", { attrs: { source: n.text } });
        if (ts.isIdentifier(n))
            return this.ident(n);
        if (ts.isAwaitExpression(n))
            return this.withForm(this.expr(n.expression), { await: true });
        if (ts.isVoidExpression(n))
            return this.mk("core.discard", { args: [this.expr(n.expression)] });
        if (ts.isNonNullExpression(n)) {
            this.casts++;
            return this.mk("core.assume", { args: [this.expr(n.expression)], ty: this.tyOfType(this.checker.getNonNullableType(this.checker.getTypeAtLocation(n.expression))), f: { nonNull: true } });
        }
        if (ts.isAsExpression(n) || ts.isSatisfiesExpression(n))
            return this.cast(n);
        if (ts.isTemplateExpression(n)) {
            const parts = [{ lit: n.head.text }];
            const raws = [n.head.rawText];
            for (const s of n.templateSpans) {
                parts.push(this.toText(s.expression));
                parts.push({ lit: s.literal.text });
                raws.push(s.literal.rawText);
            }
            const f = raws.every((r, i) => r === escapeTemplate(i === 0 ? n.head.text : n.templateSpans[i - 1].literal.text)) ? undefined : { raws };
            // whitespace inside ${ } is kept by the formatter, so it is spelling
            const holes = {};
            n.templateSpans.forEach((s, i) => {
                const open = i === 0 ? n.head.end : n.templateSpans[i - 1].literal.end;
                const pre = this.sf.text.slice(open, s.expression.getStart(this.sf));
                const post = this.sf.text.slice(s.expression.end, s.literal.getStart(this.sf));
                if (pre || post)
                    holes[i] = [pre, post];
            });
            // the formatter leaves a multi-line hole as written: its layout is residue, checked against the IR at lowering
            const layout = {};
            n.templateSpans.forEach((s, i) => {
                const t = s.expression.getText(this.sf);
                if (t.includes("\n"))
                    layout[i] = t;
            });
            return this.mk("core.concat", { args: parts, f: { template: true, ...(f ?? {}), ...(Object.keys(holes).length ? { holes } : {}), ...(Object.keys(layout).length ? { layout } : {}) } });
        }
        if (ts.isTaggedTemplateExpression(n))
            return this.tagged(n);
        if (ts.isArrayLiteralExpression(n)) {
            if (n.elements.some((x) => x.kind === K.OmittedExpression))
                return this.gap(n, "array hole");
            const tv = this.listTrivia(n.elements, n.end - 1);
            const lf = Object.keys(tv).length ? { f: tv } : {};
            if (n.elements.some(ts.isSpreadElement))
                return this.mk("core.list-concat", { args: n.elements.map((el) => (ts.isSpreadElement(el) ? this.expr(el.expression) : this.mk("core.list", { args: [this.expr(el)], f: { single: true } }))), ...lf });
            return this.mk("core.list", { args: n.elements.map((el) => this.expr(el)), ...lf });
        }
        if (ts.isObjectLiteralExpression(n))
            return this.object(n);
        if (ts.isArrowFunction(n) || ts.isFunctionExpression(n))
            return this.closure(n);
        if (ts.isConditionalExpression(n))
            return this.mk("core.ite", { args: [this.cond(n.condition), this.expr(n.whenTrue), this.expr(n.whenFalse)] });
        if (ts.isPrefixUnaryExpression(n)) {
            if (n.operator === K.ExclamationToken) {
                const t = c.getTypeAtLocation(n.operand);
                return this.mk(BOOLY(t) && !(t.flags & ts.TypeFlags.Union && t.types.some((x) => !BOOLY(x))) ? "core.not" : "core.falsy", { args: [this.expr(n.operand)] });
            }
            if (n.operator === K.MinusToken)
                return this.mk("core.neg", { args: [this.expr(n.operand)] });
            if (n.operator === K.PlusPlusToken || n.operator === K.MinusMinusToken)
                return this.incr(n, true);
            return this.gap(n, `prefix ${K[n.operator]}`);
        }
        if (ts.isPostfixUnaryExpression(n))
            return this.incr(n, false);
        if (ts.isBinaryExpression(n))
            return this.binary(n);
        if (ts.isPropertyAccessExpression(n))
            return this.access(n);
        if (ts.isElementAccessExpression(n)) {
            const rt = c.getNonNullableType(c.getTypeAtLocation(n.expression));
            const op = c.isArrayType(rt) || c.isTupleType(rt) ? "core.index" : "core.dyn-get";
            return this.mk(op, { args: [this.expr(n.expression), this.expr(n.argumentExpression)], ...(optOf(n) ? { attrs: optOf(n) } : {}) });
        }
        if (ts.isCallExpression(n) || ts.isNewExpression(n)) {
            const tv = n.arguments ? this.listTrivia(n.arguments, n.end - 1) : {};
            delete tv.blanks;
            const a = this.asyncMark(n, ts.isCallExpression(n) ? this.call(n) : this.newExpr(n));
            if (Object.keys(tv).length && "op" in a && a.op !== "core.gap")
                a.f = { ...(a.f ?? {}), args: tv };
            return a;
        }
        if (ts.isTypeOfExpression(n))
            return this.mk("core.dyn-kind", { args: [this.expr(n.expression)] });
        if (ts.isYieldExpression(n)) {
            if (!ts.findAncestor(n, (x) => ts.isFunctionLike(x)))
                throw new Unlifted(n, "yield outside a generator");
            return this.mk(n.asteriskToken ? "cap.stream.yield-all" : "cap.stream.yield", { args: n.expression ? [this.expr(n.expression)] : [this.mk("core.none", { f: { nil: "undefined", bare: true } })] });
        }
        if (ts.isSpreadElement(n))
            throw new Unlifted(n, "spread argument");
        return this.gap(n, `expr ${K[n.kind]}`);
    }
    /** A call whose value is a promise performs `async`: the callee's row, restated at the call site. */
    asyncMark(n, a) {
        if (!("op" in a) || a.op === "core.gap")
            return a;
        const t = this.checker.getTypeAtLocation(n);
        const thenable = (x) => (x.isUnion() ? x.types.some(thenable) : !!x.getProperty("then"));
        // 1.2 `@async`: the callee suspends where its row is not visible (calls, applications, method calls)
        if (thenable(t) && ["core.call", "eff.apply", "cap.obj.invoke"].includes(a.op))
            a.attrs = { ...(a.attrs ?? {}), async: true };
        return a;
    }
    withForm(a, f) {
        if ("op" in a) {
            a.f = { ...(a.f ?? {}), ...f };
            return a;
        }
        return this.mk("core.id", { args: [a], f });
    }
    ident(n) {
        if (n.text === "undefined")
            return this.mk("core.none", { f: { nil: "undefined" } });
        const sym = this.resolved(n);
        const d = sym?.valueDeclaration ?? sym?.declarations?.[0];
        if (!d)
            return this.gap(n, "unresolved identifier");
        const local = this.binderUid.get(d);
        if (local) {
            if (this.mutable.has(local))
                return this.mk("cap.st.get", { args: [{ ref: local }] });
            return { ref: local };
        }
        const origin = originOf(d);
        if (origin.startsWith("repo:")) {
            const u = this.declUidFor(d);
            this.names[u] ??= n.text;
            return { ref: u };
        }
        // a bare library value (an enum, a namespace object, a global)
        const e = this.lookup(sym, this.qual(sym));
        return this.bindingOp(e, [], { shape: "value", name: n.text });
    }
    toText(e) {
        const t = this.checker.getTypeAtLocation(e);
        const a = this.expr(e);
        if (STRINGY(t))
            return a;
        if (NUMERIC(t))
            return this.mk("core.f64-to-text", { args: [a] });
        return this.mk("core.to-text", { args: [a] });
    }
    cast(n) {
        const inner = this.expr(n.expression);
        if (ts.isSatisfiesExpression(n))
            return this.mk("eff.widen", { args: [inner], ty: this.tyOfNode(n.type), f: { satisfies: n.type.getText(this.sf) } });
        if (ts.isTypeReferenceNode(n.type) && n.type.getText(this.sf) === "const")
            return this.withForm(inner, { asConst: true });
        const from = this.checker.getTypeAtLocation(n.expression);
        const to = this.checker.getTypeFromTypeNode(n.type);
        const widen = this.checker.isTypeAssignableTo(from, to);
        if (widen)
            return this.mk("eff.widen", { args: [inner], ty: this.tyOfNode(n.type), f: { as: n.type.getText(this.sf) } });
        this.casts++;
        return this.mk("core.assume", { args: [inner], ty: this.tyOfNode(n.type), f: { as: n.type.getText(this.sf) } });
    }
    truthy(e) {
        const t = this.checker.getTypeAtLocation(e);
        const allBool = (x) => (x.isUnion() ? x.types.every(allBool) : BOOLY(x));
        return allBool(t) ? "bool" : "truthy";
    }
    cond(e) {
        const a = this.expr(e);
        return this.truthy(e) === "bool" ? a : this.mk("core.truthy", { args: [a] });
    }
    binary(n) {
        const K = ts.SyntaxKind;
        const k = n.operatorToken.kind;
        const c = this.checker;
        // typeof x === "tag" is a dyn type test
        const tagTest = (l, r) => (ts.isTypeOfExpression(l) && ts.isStringLiteral(r) ? { x: l.expression, tag: r.text } : null);
        if (k === K.EqualsEqualsEqualsToken || k === K.ExclamationEqualsEqualsToken) {
            const tt = tagTest(n.left, n.right);
            if (tt) {
                const test = this.mk("core.dyn-is", { args: [this.expr(tt.x)], attrs: { tag: tt.tag } });
                return k === K.EqualsEqualsEqualsToken ? test : this.mk("core.not", { args: [test], f: { neq: true } });
            }
            const lt = c.getTypeAtLocation(n.left);
            const rt = c.getTypeAtLocation(n.right);
            const objy = (t) => !!(t.flags & ts.TypeFlags.Object) && !c.isTupleType(t);
            if (objy(lt) && objy(rt))
                return this.gap(n, "reference equality");
            return this.mk(k === K.EqualsEqualsEqualsToken ? "core.eq" : "core.ne", { args: [this.expr(n.left), this.expr(n.right)] });
        }
        const arith = { [K.MinusToken]: "core.sub", [K.AsteriskToken]: "core.mul", [K.SlashToken]: "core.f64-div", [K.PercentToken]: "core.f64-mod" };
        const cmp = { [K.LessThanToken]: "core.lt", [K.LessThanEqualsToken]: "core.le", [K.GreaterThanToken]: "core.gt", [K.GreaterThanEqualsToken]: "core.ge" };
        if (k === K.PlusToken) {
            const str = STRINGY(c.getTypeAtLocation(n.left)) || STRINGY(c.getTypeAtLocation(n.right));
            return this.mk(str ? "core.concat" : "core.add", { args: [this.expr(n.left), this.expr(n.right)], ...(str ? { f: { plus: true } } : {}) });
        }
        if (arith[k])
            return this.mk(arith[k], { args: [this.expr(n.left), this.expr(n.right)] });
        if (cmp[k]) {
            const str = STRINGY(c.getTypeAtLocation(n.left));
            return this.mk(cmp[k], { args: [this.expr(n.left), this.expr(n.right)], ...(str ? { attrs: { order: "code-unit" } } : {}) });
        }
        if (k === K.AmpersandAmpersandToken || k === K.BarBarToken) {
            const both = this.truthy(n.left) === "bool" && this.truthy(n.right) === "bool";
            const op = k === K.AmpersandAmpersandToken ? (both ? "core.and" : "core.truthy-and") : both ? "core.or" : "core.truthy-or";
            return this.mk(op, { args: [this.expr(n.left), this.expr(n.right)] });
        }
        if (k === K.QuestionQuestionToken)
            return this.mk("core.option-or", { args: [this.expr(n.left), this.expr(n.right)] });
        if (k === K.InKeyword)
            return this.mk("core.dyn-has", { args: [this.expr(n.right), this.expr(n.left)] });
        if (k === K.InstanceOfKeyword) {
            const s = this.resolved(n.right);
            const nm = s?.getName();
            if (nm === "Date")
                return this.mk("core.dyn-is", { args: [this.expr(n.left)], attrs: { kind: "host", type: uidOf("abstract:time.instant") }, f: { instanceof: "Date" } });
            const d = s?.valueDeclaration ?? s?.declarations?.[0];
            if (!d || !ts.isIdentifier(n.right))
                throw new Unlifted(n, "instanceof on an expression");
            if (nm === "Error" && isHost(originOf(d)))
                return this.mk("cap.fail.is-error", { args: [this.expr(n.left)], f: { instanceof: "Error" } });
            if (originOf(d).startsWith("repo:")) {
                const u = this.declUidFor(d);
                this.names[u] ??= n.right.text;
                return this.mk("cap.obj.is", { args: [this.expr(n.left)], attrs: { class: u }, f: { instanceof: n.right.text } });
            }
            const e = this.lookup(s, `${this.qual(s)}.instanceof`);
            return this.bindingOp(e, [this.expr(n.left)], { shape: "instanceof", name: n.right.text });
        }
        if (k === K.EqualsToken || (k >= K.FirstCompoundAssignment && k <= K.LastCompoundAssignment))
            return this.assign(n);
        return this.gap(n, `binary ${K[k]}`);
    }
    /** The op a compound assignment applies to the current value (a += b is a = a + b). */
    compoundOp(k, left, right) {
        const K = ts.SyntaxKind;
        if (k === K.PlusEqualsToken || k === K.PlusPlusToken)
            return STRINGY(this.checker.getTypeAtLocation(left)) || STRINGY(this.checker.getTypeAtLocation(right)) ? "core.concat" : "core.add";
        const m = { [K.MinusEqualsToken]: "core.sub", [K.MinusMinusToken]: "core.sub", [K.AsteriskEqualsToken]: "core.mul", [K.SlashEqualsToken]: "core.f64-div", [K.QuestionQuestionEqualsToken]: "core.option-or", [K.BarBarEqualsToken]: "core.truthy-or", [K.AmpersandAmpersandEqualsToken]: "core.truthy-and" };
        return m[k] ?? null;
    }
    /** A place a value can be written to: a mutable binder, a field or a computed key, with its read and its write. */
    place(t, n) {
        if (ts.isParenthesizedExpression(t))
            return this.place(t.expression, n);
        if (ts.isIdentifier(t)) {
            const d = this.resolved(t)?.valueDeclaration;
            const u = d && this.binderUid.get(d);
            if (!u || !this.mutable.has(u))
                throw new Unlifted(n, "assignment to non-local");
            return { read: () => this.mk("cap.st.get", { args: [{ ref: u }] }), write: (v, f) => this.mk("cap.st.set", { args: [{ ref: u }, v], ...(f ? { f } : {}) }) };
        }
        const pure = (e) => ts.isIdentifier(e) || e.kind === ts.SyntaxKind.ThisKeyword || ((ts.isPropertyAccessExpression(e) || ts.isNonNullExpression(e) || ts.isParenthesizedExpression(e)) && pure(e.expression)) || (ts.isElementAccessExpression(e) && pure(e.expression) && (ts.isIdentifier(e.argumentExpression) || ts.isLiteralExpression(e.argumentExpression)));
        if (ts.isPropertyAccessExpression(t) && !ts.isPrivateIdentifier(t.name) && !t.questionDotToken) {
            if (t.expression.kind === ts.SyntaxKind.ThisKeyword || t.expression.kind === ts.SyntaxKind.SuperKeyword)
                throw new Unlifted(n, "assignment through this");
            const field = this.memberRef(this.resolved(t.name), t.name.text);
            const obj = this.expr(t.expression);
            const read = () => {
                if (!pure(t.expression))
                    throw new Unlifted(n, "compound assignment to an impure target");
                return this.expr(t);
            };
            if (field.startsWith("#"))
                return { read, write: (v, f) => this.mk("cap.st.set-key", { args: [obj, { lit: t.name.text }, v], f: { dot: true, ...(f ?? {}) } }) };
            return { read, write: (v, f) => this.mk("cap.st.set-field", { args: [obj, v], attrs: { field }, ...(f ? { f } : {}) }) };
        }
        if (ts.isElementAccessExpression(t) && !t.questionDotToken) {
            const obj = this.expr(t.expression);
            const key = this.expr(t.argumentExpression);
            const read = () => {
                if (!pure(t))
                    throw new Unlifted(n, "compound assignment to an impure target");
                return this.expr(t);
            };
            return { read, write: (v, f) => this.mk("cap.st.set-key", { args: [obj, key, v], ...(f ? { f } : {}) }) };
        }
        throw new Unlifted(n, "assignment target");
    }
    assign(n) {
        const K = ts.SyntaxKind;
        const k = n.operatorToken.kind;
        if (ts.isObjectLiteralExpression(n.left) || ts.isArrayLiteralExpression(n.left))
            throw new Unlifted(n, "destructuring assignment");
        const p = this.place(n.left, n);
        if (k === K.EqualsToken)
            return p.write(this.expr(n.right));
        const op = this.compoundOp(k, n.left, n.right);
        if (!op)
            throw new Unlifted(n, `compound ${K[k]}`);
        const cur = p.read();
        return p.write(this.mk(op, { args: [cur, this.expr(n.right)] }), { compound: n.operatorToken.getText(this.sf) });
    }
    /** ++ and -- whose value is not used: a write of the value plus or minus one. */
    incr(n, prefix) {
        const used = !(ts.isExpressionStatement(n.parent) || (ts.isForStatement(n.parent) && n.parent.incrementor === n));
        if (used)
            throw new Unlifted(n, "increment used as a value");
        const p = this.place(n.operand, n);
        const op = this.compoundOp(n.operator, n.operand, n.operand);
        return p.write(this.mk(op, { args: [p.read(), { lit: 1 }] }), { incr: n.operator === ts.SyntaxKind.PlusPlusToken ? "++" : "--", ...(prefix ? { prefix: true } : {}) });
    }
    access(n) {
        const c = this.checker;
        const sym = this.resolved(n.name);
        const opt = optOf(n);
        if (ts.isPrivateIdentifier(n.name))
            return this.gap(n, "private name");
        if (sym && /^(Env|ProcessEnv)\./.test(this.qual(sym)) && !opt)
            return this.mk("cap.config.read", { attrs: { key: n.name.text }, f: { env: n.expression.getText(this.sf) } });
        if (sym && /^(Env|ProcessEnv)\./.test(this.qual(sym)))
            return this.mk("core.dyn-get", { args: [this.expr(n.expression)], attrs: { key: n.name.text, ...opt } });
        const d0 = sym?.declarations?.[0];
        const libMember = !!d0 && !originOf(d0).startsWith("repo:");
        if (libMember && !this.isDataProp(sym)) {
            const e = this.lookup(sym, this.qual(sym));
            const recvSym = this.resolved(n.expression);
            const recvDecl = recvSym?.valueDeclaration ?? recvSym?.declarations?.[0];
            const isStatic = ts.isIdentifier(n.expression) && !!recvDecl && !this.binderUid.has(recvDecl) && !originOf(recvDecl).startsWith("repo:");
            if (isStatic)
                return this.bindingOp(e, [], { shape: "static-get", ns: n.expression.getText(this.sf), name: n.name.text }, opt);
            return this.bindingOp(e, [this.expr(n.expression)], { shape: "getter", name: n.name.text }, opt);
        }
        const rt = c.getNonNullableType(c.getTypeAtLocation(n.expression));
        const field = this.memberRef(sym, n.name.text);
        const dyn = (!!rt.getStringIndexType() && !rt.getProperty(n.name.text)) || field.startsWith("#");
        if (dyn || rt.flags & ts.TypeFlags.Unknown)
            return this.mk("core.dyn-get", { args: [this.expr(n.expression)], attrs: { key: n.name.text, ...(opt ?? {}) } });
        return this.mk("core.get", { args: [this.expr(n.expression)], attrs: { field, ...(opt ?? {}) } });
    }
    isDataProp(sym) {
        const d = sym.declarations?.[0];
        return !!d && (ts.isPropertySignature(d) || ts.isPropertyAssignment(d)) && originOf(d).startsWith("repo:");
    }
    call(n) {
        const callee = n.expression;
        const opt = optOf(n);
        // a method binding tests its receiver itself: `a?.m()` is a head on the call
        const mopt = ts.isPropertyAccessExpression(callee) && callee.questionDotToken ? { opt: "head" } : opt;
        const optSp = n.questionDotToken && ts.isPropertyAccessExpression(callee) ? { optCall: true } : {};
        if (callee.kind === ts.SyntaxKind.SuperKeyword || callee.kind === ts.SyntaxKind.ImportKeyword)
            return this.gap(n, callee.kind === ts.SyntaxKind.SuperKeyword ? "super call" : "dynamic import");
        // schema builders: t.X(...) from elysia, z.x() from zod, and their chained refinements
        const schema = this.schemaCall(n);
        if (schema)
            return schema;
        const sym = this.resolved(ts.isPropertyAccessExpression(callee) ? callee.name : callee);
        const args = () => n.arguments.map((a) => this.expr(a));
        // a spread argument stays a library call with the spread as spelling: no means applies to it
        const spreadAt = n.arguments.flatMap((a, i) => (ts.isSpreadElement(a) ? [i] : []));
        if (spreadAt.length) {
            const callee0 = ts.isPropertyAccessExpression(callee) ? callee.name : callee;
            const s0 = this.resolved(callee0);
            const d0 = s0?.valueDeclaration ?? s0?.declarations?.[0];
            if (!d0 || originOf(d0).startsWith("repo:"))
                throw new Unlifted(n, "spread argument");
            const e = { ...this.lookup(s0, this.qual(s0)), means: undefined };
            const sargs = n.arguments.map((a) => this.expr(ts.isSpreadElement(a) ? a.expression : a));
            const recvSym = ts.isPropertyAccessExpression(callee) ? this.resolved(callee.expression) : undefined;
            const recvDecl = recvSym?.valueDeclaration ?? recvSym?.declarations?.[0];
            if (ts.isPropertyAccessExpression(callee) && !(ts.isIdentifier(callee.expression) && recvDecl && !this.binderUid.has(recvDecl) && !originOf(recvDecl).startsWith("repo:")))
                return this.bindingOp(e, [this.expr(callee.expression), ...sargs], { shape: "method", name: callee.name.text, spread: spreadAt.map((i) => i + 1), ...(callee.questionDotToken ? { optRecv: true } : {}), ...optSp, ...this.typeArgs(n), ...this.chainLead(callee) }, mopt);
            if (ts.isPropertyAccessExpression(callee))
                return this.bindingOp(e, sargs, { shape: "static", ns: callee.expression.getText(this.sf), name: callee.name.text, spread: spreadAt, ...this.typeArgs(n) }, opt);
            if (ts.isIdentifier(callee))
                return this.bindingOp(e, sargs, { shape: "call", name: callee.text, spread: spreadAt, ...this.typeArgs(n) }, opt);
            throw new Unlifted(n, "spread argument");
        }
        if (sym) {
            const digest = this.digestChain(n, sym);
            if (digest)
                return digest;
            if (sym.getName() === "Number" && ts.isIdentifier(callee)) {
                const e = this.lookup(sym, "Number.call");
                if (e)
                    return this.bindingOp(e, args(), { shape: "call", name: "Number" }, undefined, n.arguments);
            }
            const d = sym.valueDeclaration ?? sym.declarations?.[0];
            const lib = !!d && !originOf(d).startsWith("repo:");
            if (lib) {
                const e = this.lookup(sym, this.qual(sym));
                if (ts.isPropertyAccessExpression(callee)) {
                    const recvSym = this.resolved(callee.expression);
                    const recvDecl = recvSym?.valueDeclaration ?? recvSym?.declarations?.[0];
                    const staticRecv = ts.isIdentifier(callee.expression) && recvDecl && !this.binderUid.has(recvDecl) && !originOf(recvDecl).startsWith("repo:");
                    if (staticRecv)
                        return this.bindingOp(e, args(), { shape: "static", ns: callee.expression.getText(this.sf), name: callee.name.text, ...this.typeArgs(n) }, opt, n.arguments);
                    return this.bindingOp(e, [this.expr(callee.expression), ...args()], { shape: "method", name: callee.name.text, ...(callee.questionDotToken ? { optRecv: true } : {}), ...optSp, ...this.typeArgs(n), ...this.chainLead(callee) }, mopt, [callee.expression, ...n.arguments]);
                }
                if (ts.isIdentifier(callee))
                    return this.bindingOp(e, args(), { shape: "call", name: callee.text, ...this.typeArgs(n) }, opt, n.arguments);
            }
            // a repository function by uid, or a closure value
            if (d && !lib && ts.isIdentifier(callee) && !this.binderUid.has(d) && (ts.isFunctionDeclaration(d) || (ts.isVariableDeclaration(d) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))) || ts.isImportSpecifier(d))) {
                const u = this.declUidFor(d);
                this.names[u] ??= callee.text;
                const c = this.mk("core.call", { args: args(), attrs: { fn: u, ...(opt ?? {}) } });
                return n.typeArguments ? this.withForm(c, this.typeArgs(n)) : c;
            }
        }
        // closure application: a binder, a record-of-closures member, an imported value
        const fnArg = this.expr(callee);
        const ap = this.mk("eff.apply", { args: [fnArg, ...args()], ...(opt ? { attrs: opt } : {}) });
        // explicit instantiation is spelling: 1.1 has no type arguments at a call
        return n.typeArguments ? this.withForm(ap, this.typeArgs(n)) : ap;
    }
    typeArgs(n) {
        return n.typeArguments ? { typeArgs: n.typeArguments.map((t) => t.getText(this.sf)) } : {};
    }
    /** Own-line comments before the `.` of a chained call. */
    chainLead(callee) {
        const text = this.sf.text;
        const from = callee.expression.end;
        const rs = (ts.getLeadingCommentRanges(text, from) ?? []).filter((r) => r.end <= callee.name.getStart(this.sf) && !this.seen.has(r.pos));
        if (!rs.length || !text.slice(from, rs[0].pos).includes("\n"))
            return {};
        for (const r of rs)
            this.seen.add(r.pos);
        const blank = /\n[ \t]*\r?\n/.test(text.slice(from, rs[0].pos)) ? "\n" : "";
        return { chainLead: `${blank}${normComment(text.slice(rs[0].pos, rs[rs.length - 1].end))}` };
    }
    /** createHash(alg).update(x).digest(enc): one digest, then the encoding. */
    digestChain(n, sym) {
        const callee = n.expression;
        if (!ts.isPropertyAccessExpression(callee) || sym.getName() !== "digest")
            return null;
        const upd = callee.expression;
        if (!ts.isCallExpression(upd) || !ts.isPropertyAccessExpression(upd.expression) || !ts.isCallExpression(upd.expression.expression))
            return null;
        const mk = upd.expression.expression;
        const origin = this.resolved(mk.expression)?.declarations?.[0];
        if (!origin || originOf(origin) !== "@types/node" || !ts.isIdentifier(mk.expression) || mk.expression.text !== "createHash")
            return null;
        const alg = mk.arguments[0];
        const enc = n.arguments[0];
        if (!alg || !ts.isStringLiteral(alg) || !["sha1", "sha256", "sha384", "sha512"].includes(alg.text) || upd.arguments.length !== 1)
            return null;
        const encOp = !enc ? null : ts.isStringLiteral(enc) && enc.text === "hex" ? "core.hex-encode" : ts.isStringLiteral(enc) && enc.text === "base64" ? "core.base64-encode" : undefined;
        if (encOp === undefined)
            return null;
        const digest = this.mk("cap.crypto.digest", { args: [this.expr(upd.arguments[0])], attrs: { alg: alg.text } });
        if (!encOp)
            return this.withForm(digest, { hashChain: true });
        return this.mk(encOp, { args: [digest], f: { hashChain: true } });
    }
    schemaCall(n) {
        const root = (e) => {
            if (ts.isIdentifier(e))
                return e;
            if (ts.isPropertyAccessExpression(e))
                return root(e.expression);
            if (ts.isCallExpression(e))
                return root(e.expression);
            return null;
        };
        const r = root(n.expression);
        if (!r || !ts.isPropertyAccessExpression(n.expression) || n.typeArguments)
            return null;
        const s = this.resolved(r);
        const d = s?.declarations?.[0];
        if (!d)
            return null;
        const o = originOf(d);
        const key = o === "elysia" && r.text === "t" ? "elysia|t" : o === "zod" && r.text === "z" ? "zod|z" : null;
        if (!key)
            return null;
        const e = PACKAGES[key];
        const kind = n.expression.name.text;
        const recv = n.expression.expression;
        const args = [];
        if (!ts.isIdentifier(recv))
            args.push(this.expr(recv)); // a chained refinement: schema first
        for (const a of n.arguments)
            args.push(this.expr(a));
        return this.bindingOp({ ...e, key }, args, { shape: "schema", ns: r.text, chain: !ts.isIdentifier(recv) }, { kind });
    }
    newExpr(n) {
        const sym = this.resolved(n.expression);
        const name = sym?.getName() ?? "";
        if (n.arguments?.some(ts.isSpreadElement))
            throw new Unlifted(n, "spread argument");
        const args = (n.arguments ?? []).map((a) => this.expr(a));
        const d = sym?.valueDeclaration ?? sym?.declarations?.[0];
        if (!d)
            return this.gap(n, "new of an unresolved class");
        if (originOf(d).startsWith("repo:")) {
            if (n.typeArguments || !ts.isIdentifier(n.expression))
                return this.gap(n, "new with type arguments");
            const u = this.declUidFor(d);
            this.names[u] ??= n.expression.getText(this.sf);
            return this.mk("core.call", { args, attrs: { fn: u }, f: { new: true, ...(n.arguments ? {} : { noParens: true }) } });
        }
        if (!n.arguments)
            return this.gap(n, "new without arguments");
        if (name === "Date") {
            const a0 = n.arguments[0];
            const t = a0 && this.checker.getTypeAtLocation(a0);
            const key = !a0 ? "Date.now" : NUMERIC(t) ? "Date.from-number" : STRINGY(t) ? "Date.from-string" : t && this.tyOfType(t).k === "instant" ? "Date.from-date" : n.arguments.length > 1 ? "Date.from-parts" : "Date.from-string";
            const e = this.lookup(sym, key);
            return this.bindingOp(e, args, { shape: "new", name: "Date" }, undefined, n.arguments);
        }
        const e = this.lookup(sym, `${this.qual(sym)}.new`);
        return this.bindingOp(e, args, { shape: "new", name: n.expression.getText(this.sf), ...this.typeArgs(n) }, undefined, n.arguments);
    }
    tagged(n) {
        const sym = this.resolved(n.tag);
        if (!sym?.declarations?.[0] || originOf(sym.declarations[0]).startsWith("repo:") || n.typeArguments)
            return this.gap(n, "tagged template");
        let e = this.lookup(sym, this.qual(sym));
        if (!e.means && /^Sql/.test(this.checker.typeToString(this.checker.getTypeAtLocation(n.tag))) && originOf(sym.declarations[0]) === "postgres")
            e = { ...PACKAGES["postgres|Sql"], key: "postgres|Sql" };
        const t = n.template;
        const parts = ts.isNoSubstitutionTemplateLiteral(t) ? [t.rawText ?? t.text] : [t.head.rawText ?? t.head.text, ...t.templateSpans.map((s) => s.literal.rawText ?? s.literal.text)];
        const holes = ts.isNoSubstitutionTemplateLiteral(t) ? [] : t.templateSpans.map((s) => this.expr(s.expression));
        if (e.means !== "cap.persist.rel.raw-fragment")
            return this.gap(n, "tagged template");
        return this.bindingOp(e, holes, { shape: "tag", name: n.tag.getText(this.sf) }, { parts });
    }
    object(n) {
        const trivia = this.listTrivia(n.properties, n.end - 1);
        const fields = [];
        const args = [];
        const short = [];
        const own = [];
        let spread = false;
        const ctx0 = this.checker.getContextualType(n);
        const ctx = ctx0 && this.checker.getNonNullableType(ctx0);
        const field = (p, nm) => {
            const declared = ctx?.getProperty(nm);
            const dd = declared?.declarations?.[0];
            if (dd && (ts.isPropertySignature(dd) || ts.isMethodSignature(dd) || ts.isPropertyDeclaration(dd)))
                return this.memberRef(declared, nm);
            const u = this.declareMember(p, nm);
            own.push({ uid: u, ty: { k: "dyn" } });
            return u;
        };
        n.properties.forEach((p, i) => {
            if (p.name && ts.isPrivateIdentifier(p.name))
                throw new Unlifted(n, "private name in an object literal");
            if (p.name && ts.isComputedPropertyName(p.name)) {
                if (!ts.isPropertyAssignment(p))
                    throw new Unlifted(n, "computed method name");
                fields.push("[]");
                args.push(this.expr(p.name.expression), this.expr(p.initializer));
                spread = true;
                return;
            }
            if (ts.isPropertyAssignment(p)) {
                const nm = ts.isIdentifier(p.name) || ts.isStringLiteral(p.name) ? p.name.text : p.name.getText(this.sf);
                fields.push(field(p, nm));
                args.push(this.expr(p.initializer));
                if (ts.isStringLiteral(p.name))
                    short.push(-i - 1);
            }
            else if (ts.isShorthandPropertyAssignment(p)) {
                if (p.objectAssignmentInitializer)
                    throw new Unlifted(n, "shorthand initializer");
                fields.push(field(p, p.name.text));
                args.push(this.ident(p.name));
                short.push(i);
            }
            else if (ts.isSpreadAssignment(p)) {
                fields.push("...");
                args.push(this.expr(p.expression));
                spread = true;
            }
            else if (ts.isMethodDeclaration(p) && !p.asteriskToken && ts.isIdentifier(p.name)) {
                fields.push(field(p, p.name.text));
                args.push(this.withForm(this.closure(p), { method: true }));
            }
            else
                throw new Unlifted(n, `object member ${ts.SyntaxKind[p.kind]}`);
        });
        const f = {};
        if (n.properties.length && this.sf.text.slice(n.getStart(this.sf) + 1, n.properties[0].getStart(this.sf)).includes("\n"))
            f.expanded = true;
        Object.assign(f, trivia);
        if (short.some((i) => i >= 0))
            f.shorthand = short.filter((i) => i >= 0);
        if (short.some((i) => i < 0))
            f.quoted = short.filter((i) => i < 0).map((i) => -i - 1);
        const rec = this.mk(spread ? "core.record-extend" : "core.record", { args, attrs: { fields }, ...(own.length ? { ty: { k: "record", fields: own } } : {}), ...(Object.keys(f).length ? { f } : {}) });
        Object.defineProperty(rec, "$pos", { value: n.getStart(this.sf), enumerable: false });
        return rec;
    }
    // ---------- functions ----------
    params(ps) {
        const params = [];
        const pre = [];
        const f = {};
        const pn = this.paramNotes(ps);
        if (pn)
            f.paramNotes = pn;
        ps.forEach((p, i) => {
            if (p.dotDotDotToken && (i !== ps.length - 1 || !ts.isIdentifier(p.name) || p.initializer))
                throw new Unlifted(p, "rest parameter pattern");
            if (p.modifiers?.length) {
                // a constructor's parameter property: the class lifter declares the field
                if (!this.paramProps || p.modifiers.some(ts.isDecorator) || !ts.isIdentifier(p.name))
                    throw new Unlifted(p, "parameter property");
                this.paramProps.push(p);
                (f.paramMods ??= {})[i] = p.modifiers.map((m) => m.getText(this.sf));
            }
            const ty = this.tyOfNode(p.type, p);
            if (p.type)
                (f.typed ??= []) && f.typed.push(i);
            if (p.questionToken)
                (f.optional ??= []) && f.optional.push(i);
            if (ts.isIdentifier(p.name)) {
                if (p.initializer) {
                    // the parameter may be absent; the body sees the defaulted value under a fresh binder
                    const outer = uidOf(`${this.declUid}/${this.counter++}:${p.name.text}?`);
                    this.names[outer] = p.name.text;
                    const dflt = this.expr(p.initializer);
                    const u = this.bind(p, p.name.text);
                    params.push({ uid: outer, ty: { k: "option", of: ty } });
                    (f.defaults ??= {}) && (f.defaults[i] = true);
                    // the defaulted binder restates the type: a copy, so member uids stay unique
                    const inner = this.tyOfType(this.checker.getNonNullableType(this.checker.getTypeAtLocation(p)));
                    pre.push((rest) => [this.mk("core.param-default", { args: [{ ref: outer }, dflt], regions: [{ params: [{ uid: u, ty: inner }], body: rest }] })]);
                }
                else if (p.dotDotDotToken) {
                    const lt = ty.k === "list" || ty.k === "var" ? ty : { k: "list", of: { k: "dyn" }, ...(ty.f ? { f: { residue: p.type?.getText(this.sf) } } : {}) };
                    params.push({ uid: this.bind(p, p.name.text), ty: lt, rest: true });
                }
                else
                    params.push({ uid: this.bind(p, p.name.text), ty });
            }
            else if (ts.isObjectBindingPattern(p.name)) {
                if (p.initializer)
                    throw new Unlifted(p, "destructured parameter with a default");
                const u = uidOf(`${this.declUid}/${this.counter++}:param${i}`);
                params.push({ uid: u, ty });
                const pat = p.name;
                const t = this.checker.getTypeAtLocation(p);
                const build = this.destructure(pat, { ref: u }, t);
                pre.push((rest) => {
                    const o = build(rest);
                    o.f = { ...(o.f ?? {}), param: true };
                    return [o];
                });
            }
            else if (ts.isArrayBindingPattern(p.name)) {
                if (p.initializer)
                    throw new Unlifted(p, "destructured parameter with a default");
                const u = uidOf(`${this.declUid}/${this.counter++}:param${i}`);
                params.push({ uid: u, ty });
                const build = this.destructureItems(p.name, { ref: u });
                pre.push((rest) => {
                    const o = build(rest);
                    o.f = { ...(o.f ?? {}), param: true };
                    return [o];
                });
            }
            else
                throw new Unlifted(p, "parameter pattern");
            if (p.name.kind === ts.SyntaxKind.Identifier && p.name.text === "_")
                f.underscore = true;
        });
        return { params, pre, f };
    }
    closure(n) {
        if (ts.isFunctionExpression(n) && n.name)
            throw new Unlifted(n, "named function expression");
        const { params, pre, f } = this.params(n.parameters);
        const async = !!n.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword);
        if (async)
            this.use("cap.async.x");
        let body;
        const form = { ...f };
        if (ts.isFunctionExpression(n))
            form.function = true;
        if (ts.isArrowFunction(n) && !ts.isBlock(n.body)) {
            body = [this.mk("core.ret", { args: [this.expr(n.body)] })];
            form.concise = true;
        }
        else if (n.body)
            body = this.blockNode(n.body);
        else
            throw new Unlifted(n, "bodiless method");
        for (const p of [...pre].reverse())
            body = p(body);
        if (n.asteriskToken) {
            body = [this.mk("cap.stream.generate", { regions: [{ params: [], body }] })];
            form.generator = true;
        }
        if (n.type)
            form.ret = n.type.getText(this.sf);
        // `<T,>` in TSX keeps the comma, or the arrow parses as an element
        if (n.typeParameters)
            form.typeParams = n.typeParameters.map((t, i, all) => `${t.getText(this.sf)}${all.hasTrailingComma && i === all.length - 1 ? "," : ""}`);
        return this.unit(this.mk("eff.clo", { regions: [{ params, body }], attrs: { row: async ? ["cap.async"] : [] }, f: form }), n, 1);
    }
    destructure(pat, value, t) {
        const fields = [];
        const ps = [];
        const renames = [];
        const defaults = {};
        const vt = t ? this.checker.getNonNullableType(t) : undefined;
        pat.elements.forEach((el, i) => {
            if (!ts.isIdentifier(el.name) || el.dotDotDotToken)
                throw new Unlifted(pat, "nested or rest destructuring");
            if (el.propertyName && !ts.isIdentifier(el.propertyName) && !ts.isStringLiteral(el.propertyName))
                throw new Unlifted(pat, "computed destructuring key");
            const key = el.propertyName ? el.propertyName.text : el.name.text;
            if (el.propertyName)
                renames.push(i);
            fields.push(this.memberRef(vt?.getProperty(key), key));
            ps.push({ uid: this.bind(el, el.name.text), ty: this.tyOfType(this.checker.getTypeAtLocation(el)) });
            if (el.initializer)
                defaults[i] = this.expr(el.initializer);
        });
        const f = {};
        if (renames.length)
            f.renames = renames;
        const dflt = Object.keys(defaults).length ? { defaults: Object.fromEntries(Object.entries(defaults)) } : {};
        return (rest) => this.mk("core.let-fields", { args: [value], attrs: { fields, ...dflt }, regions: [{ params: ps, body: rest }], ...(Object.keys(f).length ? { f } : {}) });
    }
    /** Array destructuring: a let of the value and a let per position read from it (holes skipped). */
    destructureItems(pat, value) {
        const at = [];
        const ps = [];
        const defaults = {};
        pat.elements.forEach((el, i) => {
            if (ts.isOmittedExpression(el))
                return;
            if (!ts.isIdentifier(el.name) || el.dotDotDotToken)
                throw new Unlifted(pat, "nested or rest destructuring");
            at.push(i);
            ps.push({ uid: this.bind(el, el.name.text), ty: this.tyOfType(this.checker.getTypeAtLocation(el)) });
            if (el.initializer)
                defaults[ps.length - 1] = this.expr(el.initializer);
        });
        const dflt = Object.keys(defaults).length ? { defaults } : {};
        const len = pat.elements.length;
        return (rest) => this.mk("core.let-items", { args: [value], attrs: { at, ...dflt }, regions: [{ params: ps, body: rest }], ...(len !== (at[at.length - 1] ?? -1) + 1 ? { f: { len } } : {}) });
    }
    // ---------- statements ----------
    /** A block's statements, with the comments before its closing brace. */
    blockNode(b) {
        const ops = this.block(b.statements, true);
        const from = b.statements.length ? b.statements[b.statements.length - 1].end : b.getStart(this.sf) + 1;
        const tail = this.commentsAt(from, b.end - 1, !b.statements.length);
        if (!tail)
            return ops;
        if (!ops.length)
            return [this.mk("core.none", { f: { only: tail } })];
        let last = ops[ops.length - 1];
        // a let's rest is its region: the tail goes after the innermost last statement
        while (["core.let", "cap.st.new", "core.let-rec", "core.let-fields"].includes(last.op) && last.regions?.[0]?.body.length)
            last = last.regions[0].body[last.regions[0].body.length - 1];
        last.f = { ...(last.f ?? {}), after: tail };
        return ops;
    }
    block(stmts, first = true) {
        const out = [];
        for (let i = 0; i < stmts.length; i++) {
            const s = stmts[i];
            const lead = this.leadOf(s);
            const blank = !(first && i === 0) && lead.blank;
            const trail = this.trailOf(s);
            const mark = (op) => {
                if (!op)
                    return;
                if (blank || lead.text || trail)
                    op.f = { ...(op.f ?? {}), ...(blank ? { blank: true } : {}), ...(lead.text ? { lead: lead.text } : {}), ...(trail ? { trail } : {}) };
            };
            if (ts.isVariableStatement(s) || ts.isFunctionDeclaration(s)) {
                const head = this.guarded(s, () => (ts.isFunctionDeclaration(s) ? this.fnHead(s, stmts.slice(0, i)) : this.varHead(s)), (g) => g);
                const op = typeof head === "function" ? head(this.block(stmts.slice(i + 1), false)) : head;
                mark(op);
                out.push(op);
                if (typeof head === "function")
                    return out;
                continue;
            }
            const ops = this.guarded(s, () => this.stmt(s), (g) => [g]);
            mark(ops[0]);
            out.push(...ops);
        }
        return out;
    }
    /** Comments before a node's first token, normalised, and whether a blank line comes before them. */
    leadOf(n) {
        const full = n.getFullStart();
        const start = n.getStart(this.sf);
        const ranges = ts.getLeadingCommentRanges(this.sf.text, full) ?? [];
        const first = ranges[0]?.pos ?? start;
        const blank = /\n[ \t]*\r?\n/.test(this.sf.text.slice(full, first));
        if (!ranges.length)
            return { blank };
        for (const r of ranges)
            this.seen.add(r.pos);
        return { blank, text: normComment(this.sf.text.slice(first, start), first - (this.sf.text.lastIndexOf("\n", first - 1) + 1)) };
    }
    /** Comments the notes have taken, by position, so no comment is kept twice. */
    seen = new Set();
    /** Set while lifting a constructor: its parameter properties. */
    paramProps = null;
    /** Comments around an expression not taken by a statement or list: before it (own line or inline) and after it. */
    exprNotes(n) {
        const text = this.sf.text;
        const full = n.getFullStart();
        const start = n.getStart(this.sf);
        if (full === start && !ts.getTrailingCommentRanges(text, n.end)?.length)
            return null;
        const before = [...(ts.getTrailingCommentRanges(text, full) ?? []), ...(ts.getLeadingCommentRanges(text, full) ?? [])].filter((r) => r.end <= start && !this.seen.has(r.pos));
        const after = (ts.getTrailingCommentRanges(text, n.end) ?? []).filter((r) => !this.seen.has(r.pos));
        if (!before.length && !after.length)
            return null;
        const f = {};
        if (before.length) {
            for (const r of before)
                this.seen.add(r.pos);
            const t = normComment(text.slice(before[0].pos, before[before.length - 1].end));
            const ownLine = text.slice(before[before.length - 1].end, start).includes("\n");
            // `a || // why` then a new line: the comment ends the operator's line
            if (ownLine && !text.slice(full, before[0].pos).includes("\n") && full > 0)
                f.xafterOp = t;
            else if (ownLine)
                f.xlead = t;
            else
                f.inline = t;
        }
        if (after.length) {
            for (const r of after)
                this.seen.add(r.pos);
            f.xtrail = text.slice(after[0].pos, after[after.length - 1].end);
        }
        return f;
    }
    /** Comments around parameters (to the closing parenthesis). */
    paramNotes(ps) {
        if (!ps.length)
            return undefined;
        const close = this.sf.text.indexOf(")", ps.end);
        const tv = this.listTrivia(ps, close < 0 ? ps.end : close);
        delete tv.blanks;
        return Object.keys(tv).length ? tv : undefined;
    }
    /** Blank lines and comments around the elements of a bracketed list: forms blanks, leads, trails, tail. */
    listTrivia(els, close) {
        const f = {};
        const blanks = [];
        const leads = {};
        const trails = {};
        els.forEach((p, i) => {
            const l = this.leadOf(p);
            if (i > 0 && l.blank)
                blanks.push(i);
            if (l.text)
                leads[i] = l.text;
            const t = this.trailOf(p);
            if (t)
                trails[i] = t;
        });
        if (blanks.length)
            f.blanks = blanks;
        if (Object.keys(leads).length)
            f.leads = leads;
        if (Object.keys(trails).length)
            f.trails = trails;
        const last = els[els.length - 1];
        const from = last ? last.end : els.pos;
        const tail = this.commentsAt(from, close, !last);
        // a blank line between the last element and the closing comments is kept as a leading empty line
        if (tail)
            f.tail = last && /^,?[ \t]*\r?\n[ \t]*\r?\n/.test(this.sf.text.slice(from)) ? `\n${tail}` : tail;
        return f;
    }
    /** A comment on the same line after a node (after its comma, in a list). */
    trailOf(n) {
        let pos = n.end;
        if (this.sf.text[pos] === ",")
            pos++;
        const r = (ts.getTrailingCommentRanges(this.sf.text, pos) ?? []).filter((x) => !this.seen.has(x.pos));
        for (const x of r)
            this.seen.add(x.pos);
        return r.length ? this.sf.text.slice(r[0].pos, r[r.length - 1].end) : undefined;
    }
    /** Comments between two positions (the end of a list and its closing token). */
    commentsAt(from, to, sameLine) {
        if (this.sf.text[from] === ",")
            from++;
        const rs = [...(sameLine ? (ts.getTrailingCommentRanges(this.sf.text, from) ?? []) : []), ...(ts.getLeadingCommentRanges(this.sf.text, from) ?? [])].filter((r) => r.end <= to && !this.seen.has(r.pos));
        if (!rs.length)
            return undefined;
        for (const r of rs)
            this.seen.add(r.pos);
        return normComment(this.sf.text.slice(rs[0].pos, rs[rs.length - 1].end));
    }
    blankBefore(s, first) {
        if (first)
            return false;
        const full = s.getFullText(this.sf);
        const lead = full.slice(0, s.getStart(this.sf) - s.getFullStart());
        return /\n[ \t]*\r?\n/.test(lead);
    }
    /** A function declaration in a block: a let of its closure, when nothing before it uses the hoisted name. */
    fnHead(s, before) {
        if (!s.name || !s.body)
            throw new Unlifted(s, "overload in a block");
        const sym = this.checker.getSymbolAtLocation(s.name);
        const uses = (n) => (ts.isIdentifier(n) && n.text === s.name.text && this.checker.getSymbolAtLocation(n) === sym) || !!ts.forEachChild(n, (k) => (uses(k) ? true : undefined));
        if (before.some(uses))
            throw new Unlifted(s, "hoisted function use");
        const self = uses(s.body);
        const u = this.bind(s, s.name.text);
        const clo = this.closure(s);
        const ty = { k: "dyn" };
        return (rest) => this.mk(self ? "core.let-rec" : "core.let", { args: [clo], regions: [{ params: [{ uid: u, ty }], body: rest }], f: { fnDecl: true } });
    }
    /** The checks, initializer and binder of a declaration; the rest of the block is lifted after, outside the guard. */
    varHead(s) {
        const list = s.declarationList;
        const isLet = !!(list.flags & ts.NodeFlags.Let);
        if (!(list.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)))
            throw new Unlifted(s, "var declaration");
        if (list.declarations.length !== 1)
            throw new Unlifted(s, "multiple declarators");
        const d = list.declarations[0];
        if (ts.isObjectBindingPattern(d.name)) {
            if (isLet || d.type || !d.initializer)
                throw new Unlifted(s, "let or typed destructuring");
            const v = this.expr(d.initializer);
            return this.destructure(d.name, v, this.checker.getTypeAtLocation(d.initializer));
        }
        if (ts.isArrayBindingPattern(d.name)) {
            if (isLet || d.type || !d.initializer)
                throw new Unlifted(s, "let or typed destructuring");
            return this.destructureItems(d.name, this.expr(d.initializer));
        }
        if (!ts.isIdentifier(d.name))
            throw new Unlifted(s, "binding pattern");
        if (d.exclamationToken)
            throw new Unlifted(s, "definite assignment");
        const ty = this.tyOfNode(d.type, d.name);
        const self = !!d.initializer && refersTo(d.initializer, d.name.text);
        const pre = self ? this.bind(d, d.name.text) : "";
        const init = d.initializer ? this.expr(d.initializer) : this.mk("core.none", { f: { uninit: true } });
        const u = pre || this.bind(d, d.name.text);
        if ("op" in init && init.op === "eff.clo")
            this.closureLets.set(u, { op: init, node: s });
        if (self)
            return (rest) => this.mk("core.let-rec", { args: [init], regions: [{ params: [{ uid: u, ty }], body: rest }], ...(d.type ? { f: { type: d.type.getText(this.sf) } } : {}) });
        if (isLet)
            this.mutable.add(u);
        const f = {};
        if (d.type)
            f.type = d.type.getText(this.sf);
        return (rest) => this.mk(isLet ? "cap.st.new" : "core.let", { args: [init], regions: [{ params: [{ uid: u, ty }], body: rest }], ...(Object.keys(f).length ? { f } : {}) });
    }
    stmt(s) {
        const K = ts.SyntaxKind;
        if (ts.isExpressionStatement(s)) {
            const a = this.expr(s.expression);
            return [this.unit("op" in a ? a : this.mk("core.id", { args: [a] }), s)];
        }
        if (ts.isReturnStatement(s))
            return [this.unit(this.mk("core.ret", { args: s.expression ? [this.expr(s.expression)] : [] }), s)];
        if (ts.isIfStatement(s)) {
            const then = this.blockOf(s.thenStatement);
            const els = s.elseStatement ? this.blockOf(s.elseStatement) : null;
            const f = {};
            if (!ts.isBlock(s.thenStatement))
                f.bare = true;
            if (s.elseStatement && ts.isIfStatement(s.elseStatement))
                f.elseIf = true;
            else if (s.elseStatement && !ts.isBlock(s.elseStatement))
                f.bareElse = true;
            if (s.elseStatement) {
                // comments between the then-branch and `else`
                const text = this.sf.text;
                const at = text.lastIndexOf("else", s.elseStatement.getFullStart());
                const rs = (ts.getLeadingCommentRanges(text, s.thenStatement.end) ?? []).filter((r) => r.end <= at && !this.seen.has(r.pos));
                if (rs.length) {
                    for (const r of rs)
                        this.seen.add(r.pos);
                    const t = normComment(text.slice(rs[0].pos, rs[rs.length - 1].end));
                    if (text.slice(s.thenStatement.end, rs[0].pos).includes("\n"))
                        f.elseLead = t;
                    else
                        f.elseTrail = t;
                }
            }
            return [this.unit(this.mk("core.ite", { args: [this.cond(s.expression)], regions: [{ params: [], body: then }, ...(els ? [{ params: [], body: els }] : [])], ...(Object.keys(f).length ? { f } : {}) }), s)];
        }
        if (ts.isThrowStatement(s))
            return [this.unit(this.mk("cap.fail.raise", { args: [this.expr(s.expression)] }), s)];
        if (ts.isTryStatement(s)) {
            const body = this.blockNode(s.tryBlock);
            const regions = [{ params: [], body }];
            let op = "cap.fail.bracket";
            const f = {};
            if (s.catchClause) {
                op = "cap.fail.catch";
                const v = s.catchClause.variableDeclaration;
                if (v && (!ts.isIdentifier(v.name) || v.type))
                    throw new Unlifted(s, "catch binding pattern");
                const params = v && ts.isIdentifier(v.name) ? [{ uid: this.bind(v, v.name.text), ty: { k: "dyn" } }] : [];
                if (!v)
                    f.noBinding = true;
                regions.push({ params, body: this.blockNode(s.catchClause.block) });
            }
            if (s.finallyBlock) {
                const fin = this.blockNode(s.finallyBlock);
                if (s.catchClause) {
                    return [this.unit(this.mk("cap.fail.bracket", { regions: [{ params: [], body: [this.mk(op, { regions, ...(Object.keys(f).length ? { f } : {}) })] }, { params: [], body: fin }], f: { merged: true } }), s)];
                }
                regions.push({ params: [], body: fin });
            }
            return [this.unit(this.mk(op, { regions, ...(Object.keys(f).length ? { f } : {}) }), s)];
        }
        if (ts.isWhileStatement(s))
            return [this.unit(this.mk("eff.while", { args: [this.cond(s.expression)], regions: [{ params: [], body: this.loopBody(s.statement) }], ...(ts.isBlock(s.statement) ? {} : { f: { bare: true } }) }), s)];
        if (ts.isForOfStatement(s)) {
            const init = s.initializer;
            if (!ts.isVariableDeclarationList(init) || init.declarations.length !== 1 || !(init.flags & ts.NodeFlags.Const))
                throw new Unlifted(s, "for-of head");
            const d = init.declarations[0];
            const coll = this.expr(s.expression);
            if (ts.isIdentifier(d.name)) {
                const u = this.bind(d, d.name.text);
                return [this.unit(this.mk(s.awaitModifier ? "cap.stream.each" : "eff.for-each", { args: [coll], regions: [{ params: [{ uid: u, ty: this.tyOfType(this.checker.getTypeAtLocation(d.name)) }], body: this.loopBody(s.statement) }], ...(Object.keys(this.bareOf(s.statement)).length ? { f: this.bareOf(s.statement) } : {}) }), s)];
            }
            if (ts.isObjectBindingPattern(d.name) && !s.awaitModifier) {
                const u = uidOf(`${this.declUid}/${this.counter++}:item`);
                const pat = d.name;
                const build = this.destructure(pat, { ref: u }, this.checker.getTypeAtLocation(d.name));
                return [this.unit(this.mk("eff.for-each", { args: [coll], regions: [{ params: [{ uid: u, ty: { k: "dyn" } }], body: [build(this.loopBody(s.statement))] }], f: { destructured: true, ...this.bareOf(s.statement) } }), s)];
            }
            if (ts.isArrayBindingPattern(d.name) && !s.awaitModifier) {
                const u = uidOf(`${this.declUid}/${this.counter++}:item`);
                const build = this.destructureItems(d.name, { ref: u });
                return [this.unit(this.mk("eff.for-each", { args: [coll], regions: [{ params: [{ uid: u, ty: { k: "dyn" } }], body: [build(this.loopBody(s.statement))] }], f: { destructured: true, ...this.bareOf(s.statement) } }), s)];
            }
            throw new Unlifted(s, "for-of pattern");
        }
        if (ts.isForStatement(s)) {
            if (!s.initializer || !ts.isVariableDeclarationList(s.initializer) || s.initializer.declarations.length !== 1)
                throw new Unlifted(s, "for head");
            const d = s.initializer.declarations[0];
            if (!ts.isIdentifier(d.name) || !d.initializer || d.type || !(s.initializer.flags & ts.NodeFlags.Let))
                throw new Unlifted(s, "for head");
            const init = this.expr(d.initializer);
            const u = this.bind(d, d.name.text);
            this.mutable.add(u);
            const cond = s.condition ? this.cond(s.condition) : { lit: true };
            const step = s.incrementor ? this.expr(s.incrementor) : this.mk("core.unit");
            return [this.unit(this.mk("eff.for", { args: [init, cond, step], regions: [{ params: [{ uid: u, ty: { k: "f64" } }], body: this.loopBody(s.statement) }], ...(s.condition && ts.isBlock(s.statement) ? {} : { f: { ...(s.condition ? {} : { noCond: true }), ...this.bareOf(s.statement) } }) }), s)];
        }
        if (ts.isBreakStatement(s) || ts.isContinueStatement(s)) {
            if (s.label)
                throw new Unlifted(s, "labelled jump");
            return [this.mk(s.kind === K.BreakStatement ? "eff.break" : "eff.continue")];
        }
        if (ts.isSwitchStatement(s)) {
            const clauses = s.caseBlock.clauses;
            const scrut = this.expr(s.expression);
            const values = [];
            const regions = [];
            let def;
            clauses.forEach((c, i) => {
                if (ts.isCaseClause(c))
                    values.push(this.expr(c.expression));
                else
                    def = i;
                regions.push({ params: [], body: this.block(c.statements) });
            });
            const f = this.listTrivia(clauses, s.caseBlock.end - 1);
            return [this.unit(this.mk("core.switch", { args: [scrut, ...values], regions, ...(def !== undefined ? { attrs: { default: def } } : {}), ...(Object.keys(f).length ? { f: { clauses: f } } : {}) }), s)];
        }
        if (ts.isBlock(s))
            return [this.unit(this.mk("core.block", { regions: [{ params: [], body: this.blockNode(s) }] }), s)];
        if (ts.isVariableStatement(s))
            return [this.varHead(s)([])];
        throw new Unlifted(s, `stmt ${K[s.kind]}`);
    }
    loopBody(s) {
        if (!ts.isBlock(s))
            return this.guarded(s, () => this.stmt(s), (g) => [g]);
        return this.blockNode(s);
    }
    /** The bare form of a loop whose body is one statement without braces. */
    bareOf(s) {
        return ts.isBlock(s) ? {} : { bare: true };
    }
    blockOf(s) {
        return ts.isBlock(s) ? this.blockNode(s) : this.guarded(s, () => this.stmt(s), (g) => [g]);
    }
}
/** Whether an initializer mentions its own binding (a record of closures over itself). */
function refersTo(n, name) {
    if (ts.isIdentifier(n) && n.text === name && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) && !ts.isPropertyAssignment(n.parent))
        return true;
    return ts.forEachChild(n, (k) => (refersTo(k, name) ? true : undefined)) ?? false;
}
const PRINTER = ts.createPrinter({ newLine: ts.NewLineKind.LineFeed });
const DUMMY = ts.createSourceFile("x.ts", "", ts.ScriptTarget.ESNext);
/** A symbol's type declaration, preferred over a value declaration of the same name. */
export function typeDecl(sym) {
    const ds = sym?.declarations ?? [];
    return ds.find((d) => ts.isTypeAliasDeclaration(d) || ts.isInterfaceDeclaration(d) || ts.isClassDeclaration(d) || ts.isEnumDeclaration(d)) ?? ds[0];
}
/** How the lowerer prints a string literal (double quotes, no ASCII escaping). */
export function printedString(text) {
    if (/^[^"\\\u0000-\u001f\u007f-\u009f\u2028\u2029]*$/.test(text))
        return `"${text}"`;
    return PRINTER.printNode(ts.EmitHint.Unspecified, ts.setEmitFlags(ts.factory.createStringLiteral(text), ts.EmitFlags.NoAsciiEscaping), DUMMY);
}
/** Comment text with its continuation lines unindented (JSDoc lines keep one space before the star). */
export function normComment(raw, col) {
    const body = raw.replace(/\s+$/, "");
    // a blank line between the comments and what follows is kept as a trailing empty line
    const gap = (raw.slice(body.length).match(/\n/g) ?? []).length >= 2 ? "\n" : "";
    return `${norm(body, col)}${gap}`;
}
function norm(body, col) {
    return body
        .split(/\r?\n/)
        .map((l, i) => {
        if (i === 0)
            return l.trimEnd();
        const t = l.trim();
        if (t.startsWith("*"))
            return ` ${t}`;
        // biome leaves a block comment's plain continuation lines where they are: kept verbatim, marked
        if (col === undefined || t.startsWith("//"))
            return t;
        return `\u0001${l.trimEnd()}`;
    })
        .join("\n");
}
export function escapeTemplate(s) {
    return s.replace(/\\/g, "\\\\").replace(/`/g, "\\`").replace(/\$\{/g, "\\${");
}
