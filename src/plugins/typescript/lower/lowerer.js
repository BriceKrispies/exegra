// Lowering: stored IR module + spelling sidecar -> TypeScript source, through the TypeScript printer
// and then biome (the repository's formatter). Reads only the stored module and its sidecar.
import ts from "typescript5";
const F = ts.factory;
const K = ts.SyntaxKind;
/** Put the sidecar's forms back on the stored objects (the inverse of the split). */
export function merge(stored, forms) {
    const doc = structuredClone(stored);
    for (const [p, f] of Object.entries(forms)) {
        let cur = doc;
        for (const seg of p.split("/").filter(Boolean))
            cur = cur[seg];
        if (cur && typeof cur === "object")
            cur.f = f;
    }
    return doc;
}
const BLANK = "__BLANK__";
const blank = (n, on) => (on ? ts.addSyntheticLeadingComment(n, K.MultiLineCommentTrivia, BLANK, true) : n);
const raw = (text) => F.createIdentifier(text); // printer emits identifier text verbatim
const str = (text) => ts.setEmitFlags(F.createStringLiteral(text), ts.EmitFlags.NoAsciiEscaping);
export class Lowerer {
    sc;
    constructor(sc) {
        this.sc = sc;
    }
    name(u) {
        if (u.startsWith("#"))
            return u.slice(1);
        return this.sc.names[u] ?? `__${u}`;
    }
    gapMark(o, stmt) {
        return `__GAP${stmt ? "S" : "E"}_${o.attrs.gap}__`;
    }
    // ---------- types ----------
    ty(t) {
        const f = (t.f ?? {});
        if (typeof f.residue === "string")
            return F.createTypeReferenceNode(raw(f.residue));
        let node = this.tyBare(t, f);
        if (f.readonly)
            node = F.createTypeOperatorNode(K.ReadonlyKeyword, node);
        if (f.paren)
            node = F.createParenthesizedType(node);
        return node;
    }
    tyBare(t, f) {
        const kw = (k) => F.createKeywordTypeNode(k);
        const ref = (n, args) => F.createTypeReferenceNode(n, args?.map((a) => this.ty(a)));
        if (typeof f.name === "string" && t.k === "omap")
            return ref(f.name, [t.key, t.value]);
        if (typeof f.name === "string" && t.k === "set")
            return ref(f.name, [t.of]);
        if (typeof f.name === "string" && t.k !== "named" && !f.generic)
            return ref(f.name, t.args);
        switch (t.k) {
            case "str": return kw(K.StringKeyword);
            case "f64": return kw(K.NumberKeyword);
            case "bool": return kw(K.BooleanKeyword);
            case "dyn": return kw(f.any ? K.AnyKeyword : K.UnknownKeyword);
            case "unit": return f.null ? F.createLiteralTypeNode(F.createNull()) : f.undefined ? kw(K.UndefinedKeyword) : kw(K.VoidKeyword);
            case "refine": {
                const vals = t.pred.in;
                const lit = (v) => F.createLiteralTypeNode(typeof v === "string" ? str(v) : typeof v === "number" ? F.createNumericLiteral(v) : v ? F.createTrue() : F.createFalse());
                return vals.length === 1 ? lit(vals[0]) : F.createUnionTypeNode(vals.map(lit));
            }
            case "option": {
                const inner = this.ty(t.of);
                const parts = inner.kind === K.UnionType && !t.of.f?.paren ? [...inner.types] : [inner];
                const nils = f.nils ?? [[parts.length, "null"]];
                const out = [...parts];
                for (const [i, k] of nils)
                    out.splice(i, 0, k === "null" ? F.createLiteralTypeNode(F.createNull()) : kw(K.UndefinedKeyword));
                return F.createUnionTypeNode(out);
            }
            case "sum": {
                const vs = t.variants.map((v) => this.ty(v.ty));
                return vs.length ? F.createUnionTypeNode(vs) : kw(K.NeverKeyword);
            }
            case "list": {
                if (f.generic)
                    return ref(f.generic, [t.of]);
                const el = this.ty(t.of);
                return F.createArrayTypeNode([K.UnionType, K.IntersectionType, K.FunctionType, K.ConstructorType, K.ConditionalType, K.TypeOperator, K.InferType].includes(el.kind) || (el.kind === K.TypeReference && /^(keyof|readonly|unique|infer) |^[^(<{]*[&|]|=>/.test(el.typeName.text ?? "")) ? F.createParenthesizedType(el) : el);
            }
            case "map": return f.record ? ref("Record", [t.key, t.value]) : ref("Map", [t.key, t.value]);
            case "record": {
                const fields = t.fields;
                if (f.tuple)
                    return F.createTupleTypeNode(fields.map((x) => this.ty(x.ty)));
                const lit = F.createTypeLiteralNode(this.members(fields, f, t.index));
                return f.expanded ? lit : ts.setEmitFlags(lit, ts.EmitFlags.SingleLine);
            }
            case "fn": {
                const names = f.names ?? [];
                const opt = f.optional ?? [];
                const ps = t.params.map((p, i) => F.createParameterDeclaration(undefined, undefined, names[i] ? this.name(names[i]) : `arg${i}`, opt[i] ? F.createToken(K.QuestionToken) : undefined, this.ty(p)));
                const tps = f.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, x));
                return F.createFunctionTypeNode(tps, ps, this.ty(t.ret));
            }
            case "named": return ref(f.name ?? this.name(t.ref), t.args);
            case "var": return ref(t.name);
            case "instant": return ref(f.name ?? "Date");
            case "bytes": return ref(f.name ?? "Uint8Array");
            default:
                if (f.name)
                    return ref(f.name, t.args);
                return kw(K.UnknownKeyword);
        }
    }
    members(fields, rf = {}, index) {
        const nodes = this.memberNodes(fields);
        if (index) {
            const key = F.createParameterDeclaration(undefined, undefined, rf.indexParam, undefined, F.createKeywordTypeNode(index.key.k === "str" ? K.StringKeyword : K.NumberKeyword));
            nodes.splice(rf.indexAt, 0, F.createIndexSignature(undefined, [key], this.ty(index.value)));
        }
        const els = this.listNotes(nodes, rf);
        if (typeof rf.tail === "string")
            els.push(F.createPropertySignature(undefined, `__TAIL${this.notes.push(rf.tail) - 1}__`, undefined, undefined));
        return els;
    }
    memberNodes(fields) {
        return fields.map((x) => {
            const nm = this.propName(this.name(x.uid));
            const q = x.optional ? F.createToken(K.QuestionToken) : undefined;
            if (x.f?.method) {
                const ft = x.ty;
                const names = ft.f?.names ?? [];
                const opt = ft.f?.optional ?? [];
                const ps = ft.params.map((p, i) => F.createParameterDeclaration(undefined, undefined, this.name(names[i]), opt[i] ? F.createToken(K.QuestionToken) : undefined, this.ty(p)));
                const pn = ft.f?.paramNotes;
                return F.createMethodSignature(undefined, nm, q, undefined, pn ? this.listNotes(ps, pn) : ps, this.ty(ft.ret));
            }
            if (typeof x.f?.member === "string")
                return F.createPropertySignature(undefined, raw(x.f.member), undefined, undefined);
            const mods = x.f?.readonly ? [F.createModifier(K.ReadonlyKeyword)] : undefined;
            return F.createPropertySignature(mods, nm, q, this.ty(x.ty));
        });
    }
    propName(n) {
        if (/^\d+$/.test(n))
            return F.createNumericLiteral(n);
        return /^[A-Za-z_$][\w$]*$/.test(n) ? F.createIdentifier(n) : str(n);
    }
    // ---------- expressions ----------
    ex(a) {
        if ("ref" in a)
            return F.createIdentifier(this.name(a.ref));
        if ("lit" in a) {
            const v = a.lit;
            if (typeof v === "string")
                return str(v);
            if (typeof v === "number")
                return v < 0 ? F.createPrefixUnaryExpression(K.MinusToken, F.createNumericLiteral(-v)) : F.createNumericLiteral(v);
            if (typeof v === "boolean")
                return v ? F.createTrue() : F.createFalse();
            return F.createNull();
        }
        const f = (a.f ?? {});
        let e = this.exBare(a, f);
        if (f.await)
            e = F.createAwaitExpression(e);
        if (f.asConst)
            e = F.createAsExpression(e, F.createTypeReferenceNode("const"));
        // an own-line comment goes inside the parentheses, where a line break cannot end a return
        if (f.paren)
            e = F.createParenthesizedExpression(typeof f.xlead === "string" ? this.note(e, f.xlead, undefined) : e);
        if (f.ownLine)
            e = ts.addSyntheticLeadingComment(e, K.MultiLineCommentTrivia, "__NL__", false);
        if (typeof f.inline === "string")
            e = ts.addSyntheticLeadingComment(e, K.MultiLineCommentTrivia, `__I${this.notes.push(f.inline) - 1}__`, false);
        if (typeof f.xafterOp === "string")
            e = ts.addSyntheticLeadingComment(e, K.MultiLineCommentTrivia, `__O${this.notes.push(f.xafterOp) - 1}__`, false);
        return this.note(e, f.paren ? undefined : f.xlead, f.xtrail);
    }
    chained(recv, lead) {
        return typeof lead === "string" ? ts.addSyntheticTrailingComment(recv, K.MultiLineCommentTrivia, `__K${this.notes.push(lead) - 1}__`, false) : recv;
    }
    targs(f) {
        return f.typeArgs?.map((t) => F.createTypeReferenceNode(raw(t)));
    }
    args(o, from = 0) {
        return (o.args ?? []).slice(from).map((x) => this.ex(x));
    }
    exBare(o, f) {
        const a = o.args ?? [];
        const at = (o.attrs ?? {});
        const bin = (op) => F.createBinaryExpression(this.ex(a[0]), op, this.ex(a[1]));
        const optq = head(at) ? F.createToken(K.QuestionDotToken) : undefined;
        if (f.bound)
            return this.binding(o, f);
        switch (o.op) {
            case "core.gap": return raw(this.gapMark(o, false));
            case "core.dyn-kind": return F.createTypeOfExpression(this.ex(a[0]));
            case "cap.config.read": return F.createPropertyAccessExpression(raw(f.env), at.key);
            case "cap.crypto.digest":
                if (f.hashChain)
                    return this.hashChain(o, undefined);
                return this.binding(o, f);
            case "core.hex-encode":
            case "core.base64-encode":
                if (f.hashChain)
                    return this.hashChain(a[0], o.op === "core.hex-encode" ? "hex" : "base64");
                return this.binding(o, f);
            case "core.text":
                if (typeof f.raw === "string")
                    return raw(f.raw);
                return F.createNoSubstitutionTemplateLiteral(a[0].lit, f.raws?.[0] ?? escapeTemplate(a[0].lit));
            case "core.num": return F.createNumericLiteral(f.raw);
            case "core.none": return f.nil === "undefined" ? F.createIdentifier("undefined") : F.createNull();
            case "core.regex": return F.createRegularExpressionLiteral(at.source);
            case "core.discard": return F.createVoidExpression(this.ex(a[0]));
            case "core.assume":
                if (f.nonNull)
                    return F.createNonNullExpression(this.ex(a[0]));
                return F.createAsExpression(this.ex(a[0]), F.createTypeReferenceNode(raw(f.as)));
            case "eff.widen":
                if (typeof f.satisfies === "string")
                    return F.createSatisfiesExpression(this.ex(a[0]), F.createTypeReferenceNode(raw(f.satisfies)));
                return F.createAsExpression(this.ex(a[0]), F.createTypeReferenceNode(raw(f.as)));
            case "core.id": return this.ex(a[0]);
            case "core.f64-to-text":
            case "core.to-text": return this.ex(a[0]);
            case "core.concat":
                if (f.template)
                    return this.template(a, f.raws, f.holes, f.layout);
                return bin(K.PlusToken);
            case "core.list": return F.createArrayLiteralExpression(this.withTail(this.listNotes(this.args(o), f), f));
            case "core.list-concat":
                return F.createArrayLiteralExpression(this.withTail(this.listNotes(a.map((x) => ("op" in x && x.op === "core.list" && x.f?.single ? this.ex(x.args[0]) : F.createSpreadElement(this.ex(x)))), f), f));
            case "core.record":
            case "core.record-extend": return this.object(o, f);
            case "eff.clo": return this.closure(o, f);
            case "core.ite": return F.createConditionalExpression(this.ex(a[0]), F.createToken(K.QuestionToken), this.ex(a[1]), F.createToken(K.ColonToken), this.ex(a[2]));
            case "core.not":
                if (f.neq && "op" in a[0] && a[0].op === "core.dyn-is")
                    return this.typeTest(a[0], K.ExclamationEqualsEqualsToken);
                return F.createPrefixUnaryExpression(K.ExclamationToken, this.ex(a[0]));
            case "core.falsy": return F.createPrefixUnaryExpression(K.ExclamationToken, this.ex(a[0]));
            case "core.truthy": return this.ex(a[0]);
            case "core.neg": return F.createPrefixUnaryExpression(K.MinusToken, this.ex(a[0]));
            case "core.dyn-is": return this.typeTest(o, K.EqualsEqualsEqualsToken);
            case "core.eq": return bin(K.EqualsEqualsEqualsToken);
            case "core.ne": return bin(K.ExclamationEqualsEqualsToken);
            case "core.add": return bin(K.PlusToken);
            case "core.sub": return bin(K.MinusToken);
            case "core.mul": return bin(K.AsteriskToken);
            case "core.f64-div": return bin(K.SlashToken);
            case "core.f64-mod": return bin(K.PercentToken);
            case "core.lt": return bin(K.LessThanToken);
            case "core.le": return bin(K.LessThanEqualsToken);
            case "core.gt": return bin(K.GreaterThanToken);
            case "core.ge": return bin(K.GreaterThanEqualsToken);
            case "core.and":
            case "core.truthy-and": return bin(K.AmpersandAmpersandToken);
            case "core.or":
            case "core.truthy-or": return bin(K.BarBarToken);
            case "core.option-or": return bin(K.QuestionQuestionToken);
            case "core.dyn-has": return F.createBinaryExpression(this.ex(a[1]), K.InKeyword, this.ex(a[0]));
            case "cap.fail.is-error":
            case "cap.obj.is": return F.createBinaryExpression(this.ex(a[0]), K.InstanceOfKeyword, F.createIdentifier(f.instanceof));
            case "cap.stream.yield":
            case "cap.stream.yield-all": {
                const v = a[0];
                const none = "op" in v && v.op === "core.none" && v.f?.bare;
                return F.createYieldExpression(o.op === "cap.stream.yield-all" ? F.createToken(K.AsteriskToken) : undefined, none ? undefined : this.ex(v));
            }
            case "core.get": return F.createPropertyAccessChain(this.ex(a[0]), optq, this.name(at.field));
            case "cap.obj.get": return F.createPropertyAccessChain(this.ex(a[0]), optq, this.name(at.member));
            case "cap.obj.set": return this.write(F.createPropertyAccessExpression(this.ex(a[0]), this.name(at.member)), a[1], f);
            case "cap.obj.invoke": return F.createCallChain(F.createPropertyAccessChain(this.chained(this.ex(a[0]), f.chainLead), optq, this.name(at.member)), undefined, this.targs(f), this.argNotes(this.args(o, 1), f));
            case "cap.obj.super":
                if (f.ctor)
                    return F.createCallExpression(F.createSuper(), this.targs(f), this.argNotes(this.args(o, 1), f));
                return F.createCallExpression(F.createPropertyAccessExpression(this.chained(F.createSuper(), f.chainLead), this.name(at.member)), this.targs(f), this.argNotes(this.args(o, 1), f));
            case "cap.obj.new": return F.createNewExpression(F.createIdentifier(f.name ?? this.name(at.class)), this.targs(f), f.noParens ? undefined : this.argNotes(this.args(o), f));
            case "core.dyn-get":
                if (a.length > 1)
                    return F.createElementAccessChain(this.ex(a[0]), optq, this.ex(a[1]));
                return F.createPropertyAccessChain(this.ex(a[0]), optq, at.key);
            case "core.index": return F.createElementAccessChain(this.ex(a[0]), optq, this.ex(a[1]));
            case "core.call": {
                const callee = F.createIdentifier(this.name(at.fn));
                if (f.new)
                    return F.createNewExpression(callee, this.targs(f), f.noParens ? undefined : this.argNotes(this.args(o), f));
                return F.createCallChain(callee, optq, this.targs(f), this.argNotes(this.args(o), f));
            }
            case "eff.apply": return F.createCallChain(this.ex(a[0]), optq, this.targs(f), this.argNotes(this.args(o, 1), f));
            case "cap.st.get": return this.ex(a[0]);
            case "cap.st.set":
                return this.write(this.ex(a[0]), a[1], f);
            case "cap.st.set-field":
                return this.write(F.createPropertyAccessExpression(this.ex(a[0]), this.name(at.field)), a[1], f);
            case "cap.st.set-key": {
                const target = f.dot ? F.createPropertyAccessExpression(this.ex(a[0]), a[1].lit) : F.createElementAccessExpression(this.ex(a[0]), this.ex(a[1]));
                return this.write(target, a[2], f);
            }
            case "cap.persist.rel.raw-fragment": {
                const sp = this.spelling(o, f);
                const parts = at.parts;
                const tpl = parts.length === 1 ? F.createNoSubstitutionTemplateLiteral(parts[0], parts[0]) : F.createTemplateExpression(F.createTemplateHead(parts[0], parts[0]), a.map((h, i) => F.createTemplateSpan(this.ex(h), i === a.length - 1 ? F.createTemplateTail(parts[i + 1], parts[i + 1]) : F.createTemplateMiddle(parts[i + 1], parts[i + 1]))));
                return F.createTaggedTemplateExpression(F.createIdentifier(sp.name), undefined, tpl);
            }
            default:
                return this.binding(o, f);
        }
    }
    /** An assignment, compound assignment or increment to a target. */
    write(target, v, f) {
        if (f.incr) {
            const tok = f.incr === "++" ? K.PlusPlusToken : K.MinusMinusToken;
            return f.prefix ? F.createPrefixUnaryExpression(tok, target) : F.createPostfixUnaryExpression(target, tok);
        }
        if (f.compound) {
            const COMPOUND = { "+=": K.PlusEqualsToken, "-=": K.MinusEqualsToken, "*=": K.AsteriskEqualsToken, "/=": K.SlashEqualsToken, "??=": K.QuestionQuestionEqualsToken, "||=": K.BarBarEqualsToken, "&&=": K.AmpersandAmpersandEqualsToken };
            const tok = typeof f.compound === "string" ? COMPOUND[f.compound] : v.op === "core.sub" ? K.MinusEqualsToken : K.PlusEqualsToken;
            return F.createBinaryExpression(target, tok, this.ex(v.args[1]));
        }
        return F.createAssignment(target, this.ex(v));
    }
    hashChain(digest, enc) {
        const mk = F.createCallExpression(F.createIdentifier("createHash"), undefined, [str(digest.attrs.alg)]);
        const up = F.createCallExpression(F.createPropertyAccessExpression(mk, "update"), undefined, [this.ex(digest.args[0])]);
        return F.createCallExpression(F.createPropertyAccessExpression(up, "digest"), undefined, enc ? [str(enc)] : []);
    }
    /** The binding's own arguments in source order, rebuilt from the meant op through its layout form. */
    bargs(o, f) {
        const layout = f.layout;
        if (!layout)
            return o.args ?? [];
        return layout.map((x) => {
            if (x === "r")
                return this.cloOf(o.regions[0]);
            if (x.startsWith("@"))
                return { lit: o.attrs[x.slice(1)] };
            if (x.startsWith("d")) {
                const v = JSON.parse(x.slice(1));
                return v && typeof v === "object" && "ref" in v ? v : { lit: v };
            }
            return o.args[Number(x.slice(1))];
        });
    }
    cloOf(r) {
        const f = (r.f ?? {});
        return { op: "eff.clo", regions: [{ params: r.params, body: r.body }], attrs: { row: f.async ? ["cap.async"] : [] }, f };
    }
    typeTest(o, tok) {
        const f = (o.f ?? {});
        if (f.instanceof)
            return F.createBinaryExpression(this.ex(o.args[0]), K.InstanceOfKeyword, F.createIdentifier(f.instanceof));
        return F.createBinaryExpression(F.createTypeOfExpression(this.ex(o.args[0])), tok, str(o.attrs.tag));
    }
    /** Layout residue: the written text of a node, used only where it says what the IR lowers to. */
    residue(e, text) {
        if (!text)
            return e;
        const norm = (s) => s.replace(/\s+/g, "").replace(/,([)\]}])/g, "$1").replace(/[()]/g, "");
        const printed = ts.createPrinter({ newLine: ts.NewLineKind.LineFeed }).printNode(ts.EmitHint.Expression, e, ts.createSourceFile("x.ts", "", ts.ScriptTarget.ESNext));
        return norm(printed) === norm(text) ? raw(text) : e;
    }
    template(a, raws, ws, layout) {
        const text = (i) => a[i].lit;
        const r = (i) => raws?.[i] ?? escapeTemplate(text(2 * i));
        const holes = (a.length - 1) / 2;
        if (holes === 0)
            return F.createNoSubstitutionTemplateLiteral(text(0), r(0));
        const spans = [];
        for (let i = 0; i < holes; i++) {
            const lit = text(2 * i + 2);
            const rr = r(i + 1);
            let e = this.residue(this.ex(a[2 * i + 1]), layout?.[i]);
            if (ws?.[i]) {
                e = ts.addSyntheticLeadingComment(e, K.MultiLineCommentTrivia, `__W${this.notes.push(ws[i][0]) - 1}__`, false);
                e = ts.addSyntheticTrailingComment(e, K.MultiLineCommentTrivia, `__X${this.notes.push(ws[i][1]) - 1}__`, false);
            }
            spans.push(F.createTemplateSpan(e, i === holes - 1 ? F.createTemplateTail(lit, rr) : F.createTemplateMiddle(lit, rr)));
        }
        return F.createTemplateExpression(F.createTemplateHead(text(0), r(0)), spans);
    }
    spelling(o, f) {
        const via = f.via ?? this.sc.defaultVia[o.op];
        return { ...(via ? this.sc.entrySpelling[via] : {}), ...f };
    }
    /** A binding-backed op or a lib op, spelt the way its pack entry is spelt in TypeScript. */
    binding(o, f) {
        const sp = this.spelling(o, f);
        const a = this.bargs(o, f);
        const at = (o.attrs ?? {});
        const optq = head(at) ? F.createToken(K.QuestionDotToken) : undefined;
        const nm = sp.name;
        const spread = new Set(sp.spread ?? []);
        const rest = (from = 0) => this.argNotes(a.slice(from).map((x, j) => (spread.has(from + j) ? F.createSpreadElement(this.ex(x)) : this.ex(x))), f);
        const targs = sp.typeArgs?.map((t) => F.createTypeReferenceNode(raw(t)));
        switch (sp.shape) {
            case "method": return F.createCallChain(F.createPropertyAccessChain(this.chained(this.ex(a[0]), sp.chainLead), sp.optRecv ? F.createToken(K.QuestionDotToken) : undefined, nm), sp.optCall ? F.createToken(K.QuestionDotToken) : undefined, targs, rest(1));
            case "instanceof": return F.createBinaryExpression(this.ex(a[0]), K.InstanceOfKeyword, F.createIdentifier(nm));
            case "getter": return F.createPropertyAccessChain(this.ex(a[0]), optq, nm);
            case "static": return F.createCallChain(F.createPropertyAccessExpression(F.createIdentifier(sp.ns), nm), optq, targs, rest());
            case "static-get": return F.createPropertyAccessChain(F.createIdentifier(sp.ns), optq, nm);
            case "call": return F.createCallChain(F.createIdentifier(nm), optq, targs, rest());
            case "new": return F.createNewExpression(F.createIdentifier(nm), targs, rest());
            case "value": return F.createIdentifier(nm);
            case "hash-chain": {
                const [alg, data, enc] = this.args(o);
                const mk = F.createCallExpression(F.createIdentifier("createHash"), undefined, [alg]);
                const up = F.createCallExpression(F.createPropertyAccessExpression(mk, "update"), undefined, [data]);
                return F.createCallExpression(F.createPropertyAccessExpression(up, "digest"), undefined, [enc]);
            }
            case "schema": {
                const kind = at.kind;
                if (sp.chain)
                    return F.createCallExpression(F.createPropertyAccessExpression(this.ex(a[0]), kind), undefined, rest(1));
                return F.createCallExpression(F.createPropertyAccessExpression(F.createIdentifier(sp.ns), kind), undefined, rest());
            }
            default:
                return F.createIdentifier(`__unlowered_${o.op}`);
        }
    }
    object(o, f) {
        const fields = o.attrs.fields;
        const short = new Set(f.shorthand ?? []);
        const quoted = new Set(f.quoted ?? []);
        // "..." spreads one argument, "[]" takes a key and a value
        const args = o.args ?? [];
        let k = 0;
        const els = fields.map((fld, i) => {
            if (fld === "[]") {
                const p = F.createPropertyAssignment(F.createComputedPropertyName(this.ex(args[k])), this.ex(args[k + 1]));
                k += 2;
                return p;
            }
            return this.prop(fields, short, quoted, args[k++], i);
        });
        const props = this.listNotes(els, f);
        if (typeof f.tail === "string")
            props.push(F.createShorthandPropertyAssignment(`__TAIL${this.notes.push(f.tail) - 1}__`));
        return F.createObjectLiteralExpression(props, !!f.expanded);
    }
    prop(fields, short, quoted, v, i) {
        if (fields[i] === "...")
            return F.createSpreadAssignment(this.ex(v));
        const n = this.name(fields[i]);
        if (short.has(i))
            return F.createShorthandPropertyAssignment(n);
        if ("op" in v && v.op === "eff.clo" && v.f?.method)
            return this.method(n, v);
        return F.createPropertyAssignment(quoted.has(i) ? str(n) : this.propName(n), this.ex(v));
    }
    params(o) {
        return this.params0(o);
    }
    params0(o) {
        const f = (o.f ?? {});
        const region = o.regions[0];
        let body = region.body;
        const typed = new Set(f.typed ?? []);
        const optional = new Set(f.optional ?? []);
        const init = new Map();
        const pattern = new Map();
        void pattern;
        // peel parameter defaults and destructuring off the front of the body
        for (;;) {
            const first = body[0];
            if (body.length === 1 && first?.op === "core.param-default") {
                init.set(first.args[0].ref, this.ex(first.args[1]));
                body = first.regions[0].body;
                continue;
            }
            if (body.length === 1 && (first?.op === "core.let-fields" || first?.op === "core.let-items") && first.f?.param && "ref" in first.args[0] && region.params.some((p) => p.uid === first.args[0].ref) && !pattern.has(first.args[0].ref)) {
                pattern.set(first.args[0].ref, this.pattern(first));
                body = first.regions[0].body;
                continue;
            }
            // a generator's body is the generate region's, and its parameter defaults sit inside it
            if (f.generator && body.length === 1 && first?.op === "cap.stream.generate") {
                body = first.regions[0].body;
                continue;
            }
            break;
        }
        const paramNodes = region.params.map((p, i) => {
            const pat = pattern.get(p.uid);
            const ty = p.ty;
            const shown = init.has(p.uid) && ty.k === "option" ? ty.of : ty;
            return F.createParameterDeclaration(undefined, p.rest ? F.createToken(K.DotDotDotToken) : undefined, pat ?? this.name(p.uid), optional.has(i) ? F.createToken(K.QuestionToken) : undefined, typed.has(i) ? this.ty(shown) : undefined, init.get(p.uid));
        });
        const params = f.paramNotes ? this.listNotes(paramNodes, f.paramNotes) : paramNodes;
        const tail = f.paramNotes?.tail;
        if (typeof tail === "string" && params.length)
            this.chained(params[params.length - 1], tail);
        return { params, body };
    }
    itemsPattern(o) {
        const at = o.attrs.at;
        const defaults = o.attrs.defaults ?? {};
        const ps = o.regions[0].params;
        const len = o.f?.len ?? (at.length ? at[at.length - 1] + 1 : 0);
        const els = [];
        for (let i = 0; i < len; i++) {
            const j = at.indexOf(i);
            els.push(j < 0 ? F.createOmittedExpression() : F.createBindingElement(undefined, undefined, this.name(ps[j].uid), defaults[j] ? this.ex(defaults[j]) : undefined));
        }
        return F.createArrayBindingPattern(els);
    }
    pattern(o) {
        return o.op === "core.let-items" ? this.itemsPattern(o) : this.bindingPattern(o);
    }
    bindingPattern(o) {
        const at = o.attrs;
        const fields = at.fields;
        const renames = new Set(o.f?.renames ?? []);
        const defaults = at.defaults ?? {};
        const ps = o.regions[0].params;
        return F.createObjectBindingPattern(ps.map((p, i) => F.createBindingElement(undefined, renames.has(i) ? this.name(fields[i]) : undefined, this.name(p.uid), defaults[i] ? this.ex(defaults[i]) : undefined)));
    }
    closure(o, f) {
        const { params, body } = this.params(o);
        const async = o.attrs?.row?.length ? [F.createModifier(K.AsyncKeyword)] : undefined;
        const ret = f.ret ? F.createTypeReferenceNode(raw(f.ret)) : undefined;
        const tps = f.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, raw(x)));
        const star = f.generator ? F.createToken(K.AsteriskToken) : undefined;
        if (f.function)
            return F.createFunctionExpression(async, star, undefined, tps, params, ret, F.createBlock(this.stmts(body), true));
        const b = f.concise ? this.ex(body[0].args[0]) : F.createBlock(this.stmts(body), true);
        return F.createArrowFunction(async, tps, params, ret, F.createToken(K.EqualsGreaterThanToken), ts.isObjectLiteralExpression(b) ? F.createParenthesizedExpression(b) : b);
    }
    method(n, o) {
        const { params, body } = this.params(o);
        const async = o.attrs?.row?.length ? [F.createModifier(K.AsyncKeyword)] : undefined;
        const f = (o.f ?? {});
        const tps = f.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, raw(x)));
        return F.createMethodDeclaration(async, f.generator ? F.createToken(K.AsteriskToken) : undefined, n, undefined, tps, params, f.ret ? F.createTypeReferenceNode(raw(f.ret)) : undefined, F.createBlock(this.stmts(body), true));
    }
    // ---------- statements ----------
    stmts(ops) {
        const out = [];
        for (const o of ops) {
            const f = (o.f ?? {});
            if (o.op === "core.none" && typeof f.only === "string") {
                out.push(this.tailStmt(f.only));
                continue;
            }
            const ss = this.stmt(o);
            if (ss[0])
                this.note(ss[0], f.lead, f.trail);
            out.push(...ss);
            if (typeof f.after === "string")
                out.push(this.tailStmt(f.after));
        }
        return out;
    }
    /** Comments as markers the printer keeps in place; module() swaps the text back in. */
    note(n, lead, trail) {
        if (typeof lead === "string")
            ts.addSyntheticLeadingComment(n, K.MultiLineCommentTrivia, `__C${this.notes.push(lead) - 1}__`, true);
        if (typeof trail === "string")
            ts.addSyntheticTrailingComment(n, K.MultiLineCommentTrivia, `__T${this.notes.push(trail) - 1}__`, false);
        return n;
    }
    tailStmt(text) {
        return F.createExpressionStatement(raw(`__TAIL${this.notes.push(text) - 1}__`));
    }
    notes = [];
    argNotes(els, f) {
        return f.args ? this.withTail(this.listNotes(els, f.args), f.args) : els;
    }
    withTail(els, f) {
        return typeof f.tail === "string" ? [...els, raw(`__TAIL${this.notes.push(f.tail) - 1}__`)] : els;
    }
    /** Per-element blank lines and comments of a list (forms blanks, leads, trails). */
    listNotes(els, f) {
        const blanks = new Set(f.blanks ?? []);
        const leads = (f.leads ?? {});
        const trails = (f.trails ?? {});
        return els.map((e, i) => this.note(blank(e, blanks.has(i)), leads[i], trails[i]));
    }
    stmt(o) {
        const f = (o.f ?? {});
        const a = o.args ?? [];
        const one = (s) => [blank(s, f.blank)];
        if (o.op === "core.gap" && this.sc.gaps?.[o.attrs.gap]?.stmt)
            return one(F.createExpressionStatement(raw(this.gapMark(o, true))));
        if (f.bound)
            return one(F.createExpressionStatement(this.ex(o)));
        if (!o.regions && ["cap.fail.catch", "cap.fail.bracket"].includes(o.op))
            return one(F.createExpressionStatement(this.ex(o)));
        const block = (ops) => F.createBlock(this.stmts(ops), true);
        const loop = (ops) => (f.bare ? this.stmts(ops)[0] : block(ops));
        switch (o.op) {
            case "core.let":
            case "cap.st.new":
            case "core.let-rec": {
                const p = o.regions[0].params[0];
                if (f.fnDecl) {
                    const clo = a[0];
                    const { params, body } = this.params(clo);
                    const cf = (clo.f ?? {});
                    const async = clo.attrs?.row?.length ? [F.createModifier(K.AsyncKeyword)] : undefined;
                    const tps = cf.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, raw(x)));
                    const fd = F.createFunctionDeclaration(async, cf.generator ? F.createToken(K.AsteriskToken) : undefined, this.name(p.uid), tps, params, cf.ret ? F.createTypeReferenceNode(raw(cf.ret)) : undefined, F.createBlock(this.stmts(body), true));
                    return [blank(fd, f.blank), ...this.stmts(o.regions[0].body)];
                }
                const isNone = "op" in a[0] && a[0].op === "core.none" && a[0].f?.uninit;
                const decl = F.createVariableDeclaration(this.name(p.uid), undefined, f.type ? F.createTypeReferenceNode(raw(f.type)) : undefined, isNone ? undefined : this.ex(a[0]));
                const s = F.createVariableStatement(undefined, F.createVariableDeclarationList([decl], o.op === "cap.st.new" ? ts.NodeFlags.Let : ts.NodeFlags.Const));
                return [blank(s, f.blank), ...this.stmts(o.regions[0].body)];
            }
            case "core.let-items":
            case "core.let-fields": {
                const s = F.createVariableStatement(undefined, F.createVariableDeclarationList([F.createVariableDeclaration(this.pattern(o), undefined, undefined, this.ex(a[0]))], ts.NodeFlags.Const));
                return [blank(s, f.blank), ...this.stmts(o.regions[0].body)];
            }
            case "core.ret": return one(F.createReturnStatement(a[0] ? this.ex(a[0]) : undefined));
            case "core.ite": {
                if (!o.regions)
                    return one(F.createExpressionStatement(this.ex(o)));
                const [then, els] = o.regions;
                const thenS = f.bare ? this.stmts(then.body)[0] : block(then.body);
                let elseS;
                if (els)
                    elseS = f.elseIf || f.bareElse ? this.stmts(els.body)[0] : block(els.body);
                if (typeof f.elseLead === "string")
                    this.chained(thenS, f.elseLead);
                if (typeof f.elseTrail === "string")
                    this.note(thenS, undefined, f.elseTrail);
                return one(F.createIfStatement(this.ex(a[0]), thenS, elseS));
            }
            case "cap.fail.raise": return one(F.createThrowStatement(this.ex(a[0])));
            case "cap.fail.catch": {
                const [body, handler] = o.regions;
                const v = handler.params[0];
                return one(F.createTryStatement(block(body.body), F.createCatchClause(v ? this.name(v.uid) : undefined, block(handler.body)), undefined));
            }
            case "cap.fail.bracket": {
                const [body, fin] = o.regions;
                if (f.merged) {
                    const inner = body.body[0];
                    const [tb, handler] = inner.regions;
                    const v = handler.params[0];
                    return one(F.createTryStatement(block(tb.body), F.createCatchClause(v ? this.name(v.uid) : undefined, block(handler.body)), block(fin.body)));
                }
                return one(F.createTryStatement(block(body.body), undefined, block(fin.body)));
            }
            case "eff.while": return one(F.createWhileStatement(this.ex(a[0]), loop(o.regions[0].body)));
            case "cap.stream.each":
            case "eff.for-each": {
                const r = o.regions[0];
                if (f.destructured) {
                    const inner = r.body[0];
                    return one(F.createForOfStatement(undefined, F.createVariableDeclarationList([F.createVariableDeclaration(this.pattern(inner))], ts.NodeFlags.Const), this.ex(a[0]), loop(inner.regions[0].body)));
                }
                return one(F.createForOfStatement(o.op === "cap.stream.each" ? F.createToken(K.AwaitKeyword) : undefined, F.createVariableDeclarationList([F.createVariableDeclaration(this.name(r.params[0].uid))], ts.NodeFlags.Const), this.ex(a[0]), loop(r.body)));
            }
            case "eff.for": {
                const r = o.regions[0];
                const step = "op" in a[2] && a[2].op === "core.unit" ? undefined : this.ex(a[2]);
                const cond = f.noCond ? undefined : this.ex(a[1]);
                return one(F.createForStatement(F.createVariableDeclarationList([F.createVariableDeclaration(this.name(r.params[0].uid), undefined, undefined, this.ex(a[0]))], ts.NodeFlags.Let), cond, step, loop(r.body)));
            }
            case "eff.break": return one(F.createBreakStatement());
            case "eff.continue": return one(F.createContinueStatement());
            case "core.block": return one(block(o.regions[0].body));
            case "core.switch": {
                let v = 1;
                const cl = (f.clauses ?? {});
                const last = o.regions.length - 1;
                const cs = o.regions.map((r, i) => {
                    // comments before the closing brace stay with the last clause
                    const body = [...this.stmts(r.body), ...(i === last && typeof cl.tail === "string" ? [this.tailStmt(cl.tail)] : [])];
                    return i === o.attrs?.default ? F.createDefaultClause(body) : F.createCaseClause(this.ex(a[v++]), body);
                });
                const notes = this.listNotes(cs, cl);
                return one(F.createSwitchStatement(this.ex(a[0]), F.createCaseBlock(notes)));
            }
            default: return one(F.createExpressionStatement(this.ex(o)));
        }
    }
    // ---------- classes ----------
    memberName(n) {
        return n.startsWith("#") ? F.createPrivateIdentifier(n) : this.propName(n);
    }
    mods(f) {
        const ms = f.mods?.map((m) => F.createModifier(ts.stringToToken(m)));
        return ms?.length ? ms : undefined;
    }
    classDecl(d, mods) {
        const o = d.body[0];
        const f = (o.f ?? {});
        const at = (o.attrs ?? {});
        const fieldTy = new Map(o.ty.fields.map((x) => [x.uid, x.ty]));
        const heritage = f.heritage?.map((h) => {
            const m = /^(extends|implements)\s+([\s\S]*)$/.exec(h);
            return F.createHeritageClause(m[1] === "extends" ? K.ExtendsKeyword : K.ImplementsKeyword, [F.createExpressionWithTypeArguments(raw(m[2]), undefined)]);
        }) ?? (at.extends ? [F.createHeritageClause(K.ExtendsKeyword, [F.createExpressionWithTypeArguments(F.createIdentifier(at.extends === "error" ? "Error" : this.name(at.extends)), undefined)])] : undefined);
        const tps = f.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, raw(x)));
        const ops = o.regions[0].body.filter((m) => !m.f?.fromParam);
        const els = ops.map((m) => {
            const mf = (m.f ?? {});
            const ma = (m.attrs ?? {});
            if (m.op === "struct.class.field") {
                const q = mf.q === "?" ? F.createToken(K.QuestionToken) : mf.q === "!" ? F.createToken(K.ExclamationToken) : undefined;
                return F.createPropertyDeclaration(this.mods(mf), this.memberName(this.name(ma.field)), q, mf.typed ? this.ty(fieldTy.get(ma.field)) : undefined, m.args?.[0] ? this.ex(m.args[0]) : undefined);
            }
            const r = m.regions[0];
            const clo = { op: "eff.clo", regions: [{ params: r.params.slice(1), body: r.body.filter((s) => !s.f?.implicit) }], f: mf };
            const { params, body } = this.params(clo);
            const block = F.createBlock(this.stmts(body), true);
            const ret = mf.ret ? F.createTypeReferenceNode(raw(mf.ret)) : undefined;
            if (m.op === "struct.class.ctor") {
                const pm = (mf.paramMods ?? {});
                const ps = params.map((p, i) => (pm[i] ? F.updateParameterDeclaration(p, pm[i].map((x) => F.createModifier(ts.stringToToken(x))), p.dotDotDotToken, p.name, p.questionToken, p.type, p.initializer) : p));
                return F.createConstructorDeclaration(this.mods(mf), ps, block);
            }
            const nm = this.memberName(this.name(m.uid));
            if (ma.kind === "getter")
                return F.createGetAccessorDeclaration(this.mods(mf), nm, params, ret, block);
            if (ma.kind === "setter")
                return F.createSetAccessorDeclaration(this.mods(mf), nm, params, block);
            const mtps = mf.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, raw(x)));
            return F.createMethodDeclaration(this.mods(mf), mf.generator ? F.createToken(K.AsteriskToken) : undefined, nm, undefined, mtps, params, ret, block);
        });
        const notes = (f.notes ?? {});
        const members = this.listNotes(els, notes);
        if (typeof notes.tail === "string")
            members.push(F.createPropertyDeclaration(undefined, `__TAIL${this.notes.push(notes.tail) - 1}__`, undefined, undefined, undefined));
        return F.createClassDeclaration(mods, this.name(d.uid), tps, heritage, members);
    }
    // ---------- declarations ----------
    decl(d, exported) {
        const mods = exported ? [F.createModifier(K.ExportKeyword)] : undefined;
        const f = (d.f ?? {});
        const name = this.name(d.uid);
        if (d.kind === "struct" && d.dialect === "struct.class") {
            const abs = d.body[0].attrs?.abstract ? [F.createModifier(K.AbstractKeyword)] : [];
            return this.classDecl(d, [...(mods ?? []), ...abs].length ? [...(mods ?? []), ...abs] : undefined);
        }
        if (d.kind === "type") {
            const ty = d.ty;
            const tps = d.params.map((p) => F.createTypeParameterDeclaration(undefined, raw(p)));
            if (ty.f?.interface) {
                const ext = ty.f.extends?.map((h) => F.createHeritageClause(K.ExtendsKeyword, [F.createExpressionWithTypeArguments(raw(h.replace(/^extends\s+/, "")), undefined)]));
                return F.createInterfaceDeclaration(mods, name, tps.length ? tps : undefined, ext, this.members(ty.fields, (ty.f ?? {}), ty.index));
            }
            return F.createTypeAliasDeclaration(mods, name, tps.length ? tps : undefined, this.ty(ty));
        }
        if (d.kind === "const") {
            const v = d.value;
            const ty = f.typed ? this.ty(d.ty) : undefined;
            return F.createVariableStatement(mods, F.createVariableDeclarationList([F.createVariableDeclaration(name, undefined, ty, this.ex(v))], ts.NodeFlags.Const));
        }
        // fn
        const clo = { op: "eff.clo", regions: [{ params: d.params, body: d.body.body }], attrs: { row: (d.row.effects.includes("cap.async") ? ["cap.async"] : []) }, f: { ...f, ret: undefined } };
        const retNode = f.ret ? this.ty(d.ret) : undefined;
        if (f.declaration) {
            const { params, body } = this.params(clo);
            const async = clo.attrs.row.length ? [F.createModifier(K.AsyncKeyword)] : [];
            const tps = f.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, raw(x)));
            return F.createFunctionDeclaration([...(mods ?? []), ...async], f.generator ? F.createToken(K.AsteriskToken) : undefined, name, tps, params, retNode, F.createBlock(this.stmts(body), true));
        }
        let e = this.closure(clo, clo.f);
        if (retNode && ts.isArrowFunction(e))
            e = F.updateArrowFunction(e, e.modifiers, e.typeParameters, e.parameters, retNode, e.equalsGreaterThanToken, e.body);
        else if (retNode && ts.isFunctionExpression(e))
            e = F.updateFunctionExpression(e, e.modifiers, e.asteriskToken, e.name, e.typeParameters, e.parameters, retNode, e.body);
        return F.createVariableStatement(mods, F.createVariableDeclarationList([F.createVariableDeclaration(name, undefined, f.declType ? F.createTypeReferenceNode(raw(f.declType)) : undefined, e)], ts.NodeFlags.Const));
    }
    module(stored) {
        const doc = merge(stored, this.sc.forms);
        const decls = doc.decls;
        const byUid = new Map(decls.map((d) => [d.uid, d]));
        const exported = new Set(this.sc.exports);
        const printer = ts.createPrinter({ newLine: ts.NewLineKind.LineFeed });
        const sf = ts.createSourceFile("x.ts", "", ts.ScriptTarget.ESNext, false, ts.ScriptKind.TS);
        const chunks = [];
        for (const t of this.sc.topLevel) {
            let text;
            if (t.kind === "header")
                text = this.sc.header[t.index];
            else if (t.kind === "gap")
                text = this.sc.gaps[t.uid].text;
            else {
                const d = byUid.get(t.uid);
                if (!d)
                    text = `// unrepresented ${this.name(t.uid)}`;
                else if (d.kind === "init")
                    text = this.stmts(d.body.body).map((s) => printer.printNode(ts.EmitHint.Unspecified, s, sf)).join("\n");
                else
                    text = printer.printNode(ts.EmitHint.Unspecified, this.decl(d, exported.has(t.uid)), sf);
            }
            chunks.push(`${t.blank ? "\n" : ""}${t.trivia ?? ""}${text}${t.trail ? ` ${t.trail}` : ""}`);
        }
        if (this.sc.eof)
            chunks.push(this.sc.eof);
        const out = `${chunks.join("\n").replace(/^[ \t]*\/\*__BLANK__\*\/\n?/gm, "\n").replace(/ ?\/\*__BLANK__\*\/\n(?=[ \t]*\/\*__C)/g, "\n\n").replace(/\/\*__BLANK__\*\/ ?/g, "")}\n`;
        const indented = (indent, text) => text.split("\n").map((l) => (l.startsWith("\u0001") ? l : l ? indent + l : "")).join("\n");
        return out
            .replace(/^([ \t]*)\/\*__C(\d+)__\*\/\n/gm, (_m, ind, i) => `${indented(ind, this.notes[Number(i)])}\n`)
            // a line break already forced before the comment is its own leading newline
            .replace(/(?:\/\*__NL__\*\/ ?)?\/\*__C(\d+)__\*\/\n/g, (_m, i) => `\n${this.notes[Number(i)]}\n`)
            .replace(/\/\*__NL__\*\/ ?/g, "\n")
            .replace(/ ?\/\*__T(\d+)__\*\/(\n?)/g, (_m, i, nl) => { const t = this.notes[Number(i)]; return ` ${t}${nl || (t.startsWith("//") ? "\n" : "")}`; })
            .replace(/ ?\/\*__K(\d+)__\*\/ ?/g, (_m, i) => `\n${this.notes[Number(i)]}\n`)
            .replace(/\/\*__O(\d+)__\*\/ ?/g, (_m, i) => `${this.notes[Number(i)]}\n`)
            .replace(/\/\*__I(\d+)__\*\//g, (_m, i) => this.notes[Number(i)])
            .replace(/\/\*__W(\d+)__\*\/ ?/g, (_m, i) => this.notes[Number(i)])
            .replace(/ ?\/\*__X(\d+)__\*\//g, (_m, i) => this.notes[Number(i)])
            .replace(/^([ \t]*)__TAIL(\d+)__[;,]?$/gm, (_m, ind, i) => indented(ind, this.notes[Number(i)]))
            .replace(/__TAIL(\d+)__/g, (_m, i) => `\n${this.notes[Number(i)]}\n`)
            .replace(/\u0001/g, "")
            .replace(/__GAP([SE])_(u-[0-9a-f]{12})__(;?)/g, (_m, k, u, semi) => this.sc.gaps[u].text + (k === "S" ? "" : semi));
    }
}
/** Optional chaining prints `?.` where the chain tests its receiver. */
const head = (at) => at.opt === "head" || at.opt === true;
function escapeTemplate(s) {
    return s.replace(/\\/g, "\\\\").replace(/`/g, "\\`").replace(/\$\{/g, "\\${");
}
