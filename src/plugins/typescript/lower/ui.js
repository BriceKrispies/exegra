// The UI lowerer: the module lowerer plus components, hooks, messages, JSX, events, classes and
// styles, back to TSX through the TypeScript printer (biome lays it out). Reads only the stored module
// and its sidecar.
import ts from "typescript5";
import { Lowerer } from "./lowerer.js";
import { PROP_OF } from "../lift/ui.js";
const F = ts.factory;
const K = ts.SyntaxKind;
const raw = (text) => F.createIdentifier(text);
const BLANK = "__BLANK__";
const REACT_ATTR = { class: "className", for: "htmlFor" };
const VIEW = new Set(["struct.ui.el", "struct.ui.use", "struct.ui.fragment"]);
const mark = (n, on) => (on ? ts.addSyntheticLeadingComment(n, K.MultiLineCommentTrivia, BLANK, true) : n);
export class UiLowerer extends Lowerer {
    /** state slot uid -> its setter's name */
    setterOf = new Map();
    // ---------- expressions ----------
    exBare(o, f) {
        const a = o.args ?? [];
        if (VIEW.has(o.op) || typeof f.jsxTag === "string")
            return this.jsx(o);
        switch (o.op) {
            case "core.none":
                if (f.node)
                    return F.createNull();
                break;
            case "core.list-distinct":
                if (f.idiom === "spread-set")
                    return F.createArrayLiteralExpression([F.createSpreadElement(F.createNewExpression(F.createIdentifier("Set"), undefined, [this.ex(a[0])]))]);
                break;
            case "cap.ui.host.target-value":
            case "cap.ui.host.target-checked":
                if (f.target)
                    return F.createPropertyAccessExpression(F.createPropertyAccessExpression(this.ex(a[0]), "target"), o.op.endsWith("value") ? "value" : "checked");
                break;
            case "struct.ui.set":
            case "struct.ui.update":
                return this.set(o, f);
            case "eff.clo":
                if (f.eta) {
                    const set = o.regions[0].body[0].args[0].args[0];
                    return F.createIdentifier(this.setterOf.get(set.ref));
                }
                break;
            case "struct.ui.slot":
                return this.ex(a[0]);
            case "struct.ui.style":
                return this.styleObject(o, f);
        }
        return super.exBare(o, f);
    }
    set(o, f) {
        const slot = o.args[0].ref;
        const setter = F.createIdentifier(this.setterOf.get(slot) ?? `__set_${slot}`);
        // update: a functional updater, its region binding the slot's current value
        if (o.op === "struct.ui.update")
            return F.createCallExpression(setter, undefined, [this.ex(this.clo(o.regions[0], [], f))]);
        return F.createCallExpression(setter, undefined, [this.ex(o.args[1])]);
    }
    styleObject(o, f) {
        const props = (o.args ?? []).map((d) => {
            if ("op" in d && (d.op === "struct.style.decl" || d.op === "struct.style.raw")) {
                const at = d.attrs;
                const key = at.property.replace(/-([a-z])/g, (_, c) => c.toUpperCase());
                const df = (d.f ?? {});
                const v = d.args?.length ? this.ex(d.args[0]) : df.num ? F.createNumericLiteral(at.value) : F.createStringLiteral(at.value);
                return F.createPropertyAssignment(key, v);
            }
            return F.createSpreadAssignment(this.ex(d));
        });
        return F.createObjectLiteralExpression(props, !!f.expanded);
    }
    /** A closure op over a region, for the forms that store a closure's region on another op. */
    clo(region, row, f) {
        return { op: "eff.clo", regions: [region], attrs: { row }, f };
    }
    // ---------- JSX ----------
    jsx(o) {
        const f = (o.f ?? {});
        const kids = this.children(o.regions?.[0]?.body ?? []);
        if (kids.length && Number(f.nl) & 1)
            kids.unshift(F.createJsxText("\n"));
        if (kids.length && Number(f.nl) & 2)
            kids.push(F.createJsxText("\n"));
        if (o.op === "struct.ui.fragment")
            return F.createJsxFragment(F.createJsxOpeningFragment(), kids, F.createJsxJsxClosingFragment());
        const at = (o.attrs ?? {});
        const tag = o.op === "struct.ui.el" ? at.tag : typeof f.jsxTag === "string" ? f.jsxTag : (f.tag ?? this.name(at.component));
        const nodes = (o.args ?? []).map((x) => this.jsxAttr(x, o.op === "struct.ui.el"));
        const attrs = F.createJsxAttributes(f.attrNotes ? this.listNotes(nodes, f.attrNotes) : nodes);
        const tn = raw(tag);
        if (!kids.length && !f.open)
            return F.createJsxSelfClosingElement(tn, undefined, attrs);
        return F.createJsxElement(F.createJsxOpeningElement(tn, undefined, attrs), kids, F.createJsxClosingElement(tn));
    }
    jsxAttr(a, el) {
        const f = (a.f ?? {});
        const at = (a.attrs ?? {});
        const attr = (name, init) => F.createJsxAttribute(F.createIdentifier(name), init);
        const expr = (e) => F.createJsxExpression(undefined, e);
        switch (a.op) {
            case "core.gap":
                return attr(this.gapMark(a, false));
            case "struct.ui.class":
                return attr("className", F.createStringLiteral(f.raw ?? at.classes.map((c) => this.name(c)).join(" ")));
            case "struct.ui.style": {
                const one = a.args?.length === 1 && !("op" in a.args[0] && a.args[0].op.startsWith("struct.style."));
                return attr("style", expr(f.literal || !one ? this.styleObject(a, f) : this.ex(a.args[0])));
            }
            case "struct.ui.on": {
                const name = el ? (f.prop ?? PROP_OF[at.event] ?? `on${at.event[0].toUpperCase()}${at.event.slice(1)}`) : this.name(at.port);
                const r = a.regions[0];
                if (f.eta)
                    return attr(name, expr(this.ex(r.body[0].args[0])));
                const row = a.ty?.row?.effects ?? [];
                return attr(name, expr(this.ex(this.clo(r, row, f))));
            }
            case "struct.ui.attr": {
                const name = el ? (REACT_ATTR[at.name] ?? at.name) : at.name;
                const v = a.args[0];
                if (f.bare)
                    return attr(name);
                if ("lit" in v && typeof v.lit === "string" && !f.braced)
                    return attr(name, F.createStringLiteral(v.lit));
                return attr(name, expr(this.ex(v)));
            }
        }
        return attr(`__unlowered_${a.op}`);
    }
    children(ops) {
        const out = [];
        for (const o of ops) {
            const f = (o.f ?? {});
            if (f.blank)
                out.push(F.createJsxText("\n\n"));
            for (const c of f.jsxLead ?? [])
                out.push(F.createJsxExpression(undefined, raw(c)));
            if (o.op === "core.none" && Array.isArray(f.jsxTail)) {
                for (const c of f.jsxTail)
                    out.push(F.createJsxExpression(undefined, raw(c)));
                continue;
            }
            out.push(this.child(o, f));
        }
        return out;
    }
    child(o, f) {
        const a = o.args ?? [];
        const expr = (e) => F.createJsxExpression(undefined, e);
        switch (o.op) {
            case "core.gap":
                return F.createJsxText(this.gapMark(o, false));
            case "struct.ui.text":
                if (f.braced || !("lit" in a[0]))
                    return expr(this.ex(a[0]));
                return F.createJsxText(`${f.nlb ? "\n" : ""}${a[0].lit}${f.nla ? "\n" : ""}`);
            case "struct.ui.slot":
                return expr(this.ex(a[0]));
            case "struct.ui.when": {
                const [then, els] = o.regions;
                const t = this.ex(then.body[0]);
                if (els)
                    return expr(F.createConditionalExpression(this.ex(a[0]), F.createToken(K.QuestionToken), t, F.createToken(K.ColonToken), this.ex(els.body[0])));
                return expr(F.createBinaryExpression(this.ex(a[0]), K.AmpersandAmpersandToken, t));
            }
            case "struct.ui.each": {
                const fn = this.ex(this.clo(o.regions[0], [], f));
                return expr(F.createCallExpression(F.createPropertyAccessExpression(this.ex(a[0]), "map"), undefined, [fn]));
            }
        }
        const e = this.ex(o);
        return ts.isJsxElement(e) || ts.isJsxSelfClosingElement(e) || ts.isJsxFragment(e) ? e : expr(e);
    }
    // ---------- statements ----------
    stmt(o) {
        const f = (o.f ?? {});
        const a = o.args ?? [];
        const constStmt = (name, init) => mark(F.createVariableStatement(undefined, F.createVariableDeclarationList([F.createVariableDeclaration(name, undefined, undefined, init)], ts.NodeFlags.Const)), f.blank);
        const hook = (name, typeArgs, args) => F.createCallExpression(f.ns ? F.createPropertyAccessExpression(F.createIdentifier(f.ns), name) : F.createIdentifier(name), typeArgs?.map((t) => F.createTypeReferenceNode(raw(t))), args);
        switch (o.op) {
            case "struct.ui.state": {
                const p = o.regions[0].params[0];
                const name = this.name(p.uid);
                const setter = f.setter ?? `set${name[0].toUpperCase()}${name.slice(1)}`;
                this.setterOf.set(p.uid, setter);
                const init = a[0] && !f.noArg ? this.ex(a[0]) : undefined;
                const arg = init && f.lazy ? F.createArrowFunction(undefined, undefined, [], undefined, F.createToken(K.EqualsGreaterThanToken), ts.isObjectLiteralExpression(init) ? F.createParenthesizedExpression(init) : init) : init;
                const pat = F.createArrayBindingPattern([F.createBindingElement(undefined, undefined, name), F.createBindingElement(undefined, undefined, setter)]);
                return [constStmt(pat, hook("useState", f.typeArgs, arg ? [arg] : [])), ...this.stmts(o.regions[0].body)];
            }
            case "struct.ui.memo": {
                const [compute, rest] = o.regions;
                const name = this.name(rest.params[0].uid);
                const fn = f.hook === "useCallback" ? this.ex(compute.body[0].args[0]) : this.ex(this.clo(compute, [], f.compute ?? {}));
                return [constStmt(F.createIdentifier(name), hook(f.hook ?? "useMemo", f.typeArgs, [fn, this.ex(a[0])])), ...this.stmts(rest.body)];
            }
            case "struct.ui.message": {
                const [upd, rest] = o.regions;
                const name = this.name(rest.params[0].uid);
                const row = o.ty?.row?.effects ?? [];
                let s;
                if (f.fnDecl) {
                    const { params, body } = this.params(this.clo(upd, row, f));
                    const tps = f.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, raw(x)));
                    s = mark(F.createFunctionDeclaration(row.length ? [F.createModifier(K.AsyncKeyword)] : undefined, f.generator ? F.createToken(K.AsteriskToken) : undefined, name, tps, params, f.ret ? F.createTypeReferenceNode(raw(f.ret)) : undefined, F.createBlock(this.stmts(body), true)), f.blank);
                }
                else {
                    const d = F.createVariableDeclaration(name, undefined, f.type ? F.createTypeReferenceNode(raw(f.type)) : undefined, this.ex(this.clo(upd, row, f)));
                    s = mark(F.createVariableStatement(undefined, F.createVariableDeclarationList([d], ts.NodeFlags.Const)), f.blank);
                }
                return [s, ...this.stmts(rest.body)];
            }
            case "struct.ui.effect": {
                const fn = this.ex(this.clo(o.regions[0], [], f));
                return [mark(F.createExpressionStatement(hook(o.attrs?.phase === "layout" ? "useLayoutEffect" : "useEffect", undefined, [fn, ...a.map((x) => this.ex(x))])), f.blank)];
            }
        }
        return super.stmt(o);
    }
    // ---------- declarations ----------
    decl(d, exported) {
        const mods = exported ? [F.createModifier(K.ExportKeyword)] : undefined;
        if (d.kind === "struct" && d.dialect === "struct.style") {
            const tok = d.body[0];
            return F.createVariableStatement(mods, F.createVariableDeclarationList([F.createVariableDeclaration(this.name(d.uid), undefined, undefined, F.createStringLiteral(tok.attrs.value))], ts.NodeFlags.Const));
        }
        if (d.kind === "struct" && d.dialect === "struct.ui") {
            const comp = d.body[0];
            const f = (comp.f ?? {});
            const name = this.name(d.uid);
            const tps = f.typeParams?.map((x) => F.createTypeParameterDeclaration(undefined, raw(x)));
            if (f.decl === "function") {
                const { params, body } = this.params(comp);
                return F.createFunctionDeclaration(mods, undefined, name, tps, params, f.ret ? F.createTypeReferenceNode(raw(f.ret)) : undefined, F.createBlock(this.stmts(body), true));
            }
            // a lone `<T>` on an arrow reads as JSX in TSX: it keeps a comma
            const tp = f.typeParams;
            const typeParams = f.decl !== "function-expr" && tp?.length === 1 && !/,$|\bextends\b/.test(tp[0]) ? [`${tp[0]},`] : tp;
            const clo = this.clo(comp.regions[0], [], { ...f, typeParams, function: f.decl === "function-expr" });
            const e = this.closure(clo, clo.f);
            return F.createVariableStatement(mods, F.createVariableDeclarationList([F.createVariableDeclaration(name, undefined, f.declType ? F.createTypeReferenceNode(raw(f.declType)) : undefined, e)], ts.NodeFlags.Const));
        }
        return super.decl(d, exported);
    }
}
