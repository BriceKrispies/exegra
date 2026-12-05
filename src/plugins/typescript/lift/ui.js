// The UI lifter on the module lifter: components and hooks as struct.ui (Spec IR 1.2, section 8.3),
// callback props as ports, local closures that update state as messages, JSX as view ops, inline styles
// as typed declarations. What it cannot raise honestly becomes gap.unraised with the reason.
import ts from "typescript5";
import { stableName, Unlifted, uidOf } from "./lifter.js";
import { generatedEntry } from "../packs.js";
import { ModuleLifter } from "./module.js";
import { originOf } from "../origin.js";
import { classUid, cssValueParses, sheetFor } from "./css.js";
const K = ts.SyntaxKind;
const PASCAL = /^[A-Z][A-Za-z0-9]*$/;
const HOOK = /^use[A-Z]/;
const DOM_KEY = /^(Document|Window|Element|HTML\w*Element|Node|EventTarget|DOMTokenList|CSSStyleDeclaration|Storage|History|Location)\.|^(document|window|localStorage|sessionStorage|history|location)$/;
/** React's onX on an element, to the host event it listens to. onChange on a text control is `input`. */
export const EVENT_OF = { onClick: "click", onSubmit: "submit", onChange: "input", onInput: "input", onKeyDown: "keydown", onBlur: "blur", onFocus: "focus" };
/** React attribute names that differ from the host's. */
export const ATTR_OF = { className: "class", htmlFor: "for" };
/** The React prop a host event is spelt with by default (`input` is onChange: React's change is the DOM input event). */
export const PROP_OF = { click: "onClick", submit: "onSubmit", input: "onChange", keydown: "onKeyDown", blur: "onBlur", focus: "onFocus" };
/** JSX text as React reads it: lines trimmed at the inner edges, blank lines dropped, joined by spaces. */
export function jsxText(raw) {
    const lines = raw.split(/\r\n|\n|\r/);
    let last = 0;
    lines.forEach((l, i) => {
        if (/[^ \t]/.test(l))
            last = i;
    });
    let out = "";
    lines.forEach((line, i) => {
        let t = line.replace(/\t/g, " ");
        if (i > 0)
            t = t.replace(/^ +/, "");
        if (i < lines.length - 1)
            t = t.replace(/ +$/, "");
        if (t)
            out += i === last ? t : `${t} `;
    });
    return out;
}
const isJsx = (n) => ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n);
const hasJsx = (n) => isJsx(n) || !!ts.forEachChild(n, (k) => (hasJsx(k) ? true : undefined));
export class UiLifter extends ModuleLifter {
    /** setter binder -> state slot uid */
    setters = new Map();
    /** binders of the current component's callback props */
    ports = new Set();
    portFields = new Set();
    styleConsts = new Set();
    findings = [];
    missingClasses = [];
    /** Components and hooks raised, and sites kept library-bound for imperative DOM access. */
    components = [];
    imperativeDom = [];
    /** Effects that key on a slot an earlier effect writes: their order is meaning the IR does not keep. */
    orderDependent = new Set();
    inComponent = false;
    cloDepth = 0;
    /** Top-level statements (by start) lifted with the UI layer off: JSX a gap, hooks plain calls. */
    off = new Set();
    ui = true;
    /** The stylesheet that defines a file's classes, when the project configures one. */
    sheet() {
        return sheetFor(this.file);
    }
    libType(origin, name) {
        const abs = (cap) => ({ k: "abstract", ref: uidOf(`abstract:${cap}`) });
        if (origin === "@types/react") {
            if (name === "ReactNode" || name === "ReactElement" || name === "JSX.Element" || name === "Element")
                return abs("ui.node");
            if (/Event$/.test(name))
                return abs("ui.event");
            return abs(`ui.react.${name}`);
        }
        return super.libType(origin, name);
    }
    hookName(c) {
        const s = this.resolved(c.expression);
        const d = s?.declarations?.[0];
        if (!d || originOf(d) !== "@types/react")
            return null;
        return s.getName();
    }
    // ---------- expressions ----------
    expr1(n) {
        if (!this.ui)
            return super.expr1(n);
        // a view that cannot be raised is a gap of its own, not of the statement around it
        if (isJsx(n))
            return this.guarded(n, () => this.jsx(n), (g) => g);
        if (ts.isArrayLiteralExpression(n) && n.elements.length === 1 && ts.isSpreadElement(n.elements[0])) {
            const inner = n.elements[0].expression;
            if (ts.isNewExpression(inner) && inner.arguments?.length === 1 && this.resolved(inner.expression)?.getName() === "Set" && isHostDecl(this.resolved(inner.expression)))
                return this.mk("core.list-distinct", { args: [this.expr(inner.arguments[0])], f: { idiom: "spread-set" } });
        }
        // e.target.value / e.target.checked on a React change event: the control's current value
        if (ts.isPropertyAccessExpression(n) && (n.name.text === "value" || n.name.text === "checked") && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "target" && !n.questionDotToken && !n.expression.questionDotToken) {
            const s = this.resolved(n.expression.name);
            const d = s?.declarations?.[0];
            if (s && d && originOf(d) === "@types/react" && this.qual(s) === "ChangeEvent.target")
                return this.mk(n.name.text === "value" ? "cap.ui.host.target-value" : "cap.ui.host.target-checked", { args: [this.expr(n.expression.expression)], f: { target: true } });
        }
        return super.expr1(n);
    }
    ident(n) {
        const d = this.resolved(n)?.valueDeclaration;
        if (d && this.setters.has(d)) {
            // a setter passed as a value is the closure v => set(slot, v); a function-typed state would make it an updater
            const st = this.checker.getTypeAtLocation(n);
            const v0 = st.getCallSignatures()[0]?.parameters[0];
            const vt = v0 && this.checker.getTypeOfSymbolAtLocation(v0, n);
            if (!vt || (vt.isUnion() ? vt.types : [vt]).filter((t) => t.getCallSignatures().length).length > 1)
                throw new Unlifted(n, "state setter passed as a value");
            const v = uidOf(`${this.declUid}/${this.counter++}:value`);
            this.names[v] = "value";
            return this.mk("eff.clo", { regions: [{ params: [{ uid: v, ty: { k: "dyn" } }], body: [this.mk("core.ret", { args: [this.mk("struct.ui.set", { args: [{ ref: this.setters.get(d) }, { ref: v }] })] })] }], attrs: { row: [] }, f: { eta: true, concise: true } });
        }
        return super.ident(n);
    }
    access(n) {
        if (this.inComponent && this.cloDepth === 0 && n.name.text === "current" && this.isRefBinder(n.expression))
            throw new Unlifted(n, "ref read during render");
        return super.access(n);
    }
    isRefBinder(e) {
        if (!ts.isIdentifier(e))
            return false;
        const d = this.resolved(e)?.valueDeclaration;
        return !!d && ts.isVariableDeclaration(d) && !!d.initializer && ts.isCallExpression(d.initializer) && this.hookName(d.initializer) === "useRef";
    }
    bindingOp(e, bargs, spelling, attrs, src) {
        const key = e.key.includes("|") ? e.key.slice(e.key.indexOf("|") + 1) : e.key;
        if (this.inComponent && DOM_KEY.test(key))
            this.imperativeDom.push(`${key} @${this.file}`);
        return super.bindingOp(e, bargs, spelling, attrs, src);
    }
    closure(n) {
        this.cloDepth++;
        try {
            return super.closure(n);
        }
        finally {
            this.cloDepth--;
        }
    }
    call(n) {
        if (!this.ui)
            return super.call(n);
        const hook = this.hookName(n);
        if (hook === "useEffect" || hook === "useLayoutEffect")
            return this.effectHook(n, hook);
        // a state setter: setX(v) or setX((prev) => v)
        if (ts.isIdentifier(n.expression)) {
            const d = this.resolved(n.expression)?.valueDeclaration;
            const slot = d && this.setters.get(d);
            if (slot) {
                if (n.arguments.length !== 1)
                    throw new Unlifted(n, "state setter arity");
                const arg = n.arguments[0];
                if ((ts.isArrowFunction(arg) || ts.isFunctionExpression(arg)) && arg.parameters.length === 1 && ts.isIdentifier(arg.parameters[0].name) && !arg.modifiers?.length && !arg.asteriskToken) {
                    // the updater's parameter is the slot's current value, which can differ from the render's
                    const clo = this.closure(arg);
                    if (clo.uid)
                        this.units = this.units.filter(([u]) => u !== clo.uid);
                    return this.mk("struct.ui.update", { args: [{ ref: slot }], regions: clo.regions, ...(clo.f ? { f: clo.f } : {}) });
                }
                if (ts.isArrowFunction(arg) || ts.isFunctionExpression(arg))
                    throw new Unlifted(n, "state updater shape");
                return this.mk("struct.ui.set", { args: [{ ref: slot }, this.expr(arg)] });
            }
        }
        return super.call(n);
    }
    // ---------- statements ----------
    varHead(s) {
        const d = s.declarationList.declarations[0];
        if (!this.ui)
            return super.varHead(s);
        if (s.declarationList.declarations.length === 1 && d && !d.type && s.declarationList.flags & ts.NodeFlags.Const) {
            if (ts.isArrayBindingPattern(d.name) && d.initializer && ts.isCallExpression(d.initializer) && this.hookName(d.initializer) === "useState")
                return this.stateHook(d, d.initializer);
            if (ts.isIdentifier(d.name) && d.initializer && ts.isCallExpression(d.initializer)) {
                const h = this.hookName(d.initializer);
                if (h === "useMemo" || h === "useCallback")
                    return this.memoHook(d, d.initializer, h);
            }
            if (ts.isIdentifier(d.name) && d.initializer && this.styleConsts.has(d))
                return this.styleLet(d);
        }
        const b = super.varHead(s);
        return (rest) => this.toMessage(b(rest));
    }
    fnHead(s, before) {
        const b = super.fnHead(s, before);
        return (rest) => this.toMessage(b(rest));
    }
    /** A local closure that updates state, calls a port or touches the host is a message. */
    toMessage(op) {
        // a recursive closure stays a let-rec: a message cannot name itself
        if (op.op !== "core.let" || !this.inComponent)
            return op;
        const clo = op.args?.[0];
        if (!clo || !("op" in clo) || clo.op !== "eff.clo" || !this.updates(clo))
            return op;
        const r = clo.regions[0];
        // the message's closure lines belong to the component, as a let's closure does not
        if (clo.uid)
            this.units = this.units.filter(([u]) => u !== clo.uid);
        const row = clo.attrs?.row ?? [];
        return this.mk("struct.ui.message", { regions: [r, op.regions[0]], ty: { k: "fn", params: r.params.map(() => ({ k: "dyn" })), ret: { k: "unit" }, row: { effects: row } }, f: { ...(clo.f ?? {}), ...(op.f ?? {}) } });
    }
    updates(o) {
        if (!("op" in o))
            return false;
        if (o.op === "struct.ui.set" || o.op === "struct.ui.update" || o.op.startsWith("cap.ui.host."))
            return true;
        if (o.op === "eff.apply" && this.isPortRef(o.args?.[0]))
            return true;
        return [...(o.args ?? []), ...(o.regions ?? []).flatMap((r) => r.body)].some((x) => this.updates(x));
    }
    isPortRef(a) {
        if (!a)
            return false;
        if ("ref" in a)
            return this.ports.has(a.ref);
        if ("op" in a && a.op === "core.get")
            return this.isPortRef(a.args?.[0]);
        return false;
    }
    /** useEffect(setup, keys): keys, phase and the setup region (which may return the release). */
    effectHook(c, hook) {
        if (this.orderDependent.has(c))
            throw new Unlifted(c, "effect-ordering dependency");
        const setup = c.arguments[0];
        if (!setup || (!ts.isArrowFunction(setup) && !ts.isFunctionExpression(setup)) || setup.parameters.length || c.arguments.length > 2)
            throw new Unlifted(c, "effect setup that is not a closure");
        if (setup.modifiers?.some((m) => m.kind === K.AsyncKeyword))
            throw new Unlifted(c, "async effect setup");
        const clo = this.closure(setup);
        const keys = c.arguments[1] ? [this.expr(c.arguments[1])] : [];
        const ns = ts.isPropertyAccessExpression(c.expression) ? { ns: c.expression.expression.getText(this.sf) } : {};
        const f = { ...(clo.f ?? {}), ...ns };
        return this.mk("struct.ui.effect", { args: keys, attrs: { phase: hook === "useLayoutEffect" ? "layout" : "passive" }, regions: clo.regions, ...(clo.uid ? { uid: clo.uid } : {}), ...(Object.keys(f).length ? { f } : {}) });
    }
    stateHook(d, c) {
        const pat = d.name;
        const els = pat.elements;
        if (els.length !== 2 || !els.every((e) => ts.isBindingElement(e) && ts.isIdentifier(e.name) && !e.initializer && !e.dotDotDotToken) || c.arguments.length > 1)
            throw new Unlifted(d, "useState pattern");
        const [vEl, sEl] = els;
        const a0 = c.arguments[0];
        const lazy = !!a0 && ts.isArrowFunction(a0) && a0.parameters.length === 0 && !ts.isBlock(a0.body);
        const init = a0 ? this.expr(lazy ? a0.body : a0) : this.mk("core.none", { f: { nil: "undefined" } });
        if (a0 && !lazy && (ts.isArrowFunction(a0) || ts.isFunctionExpression(a0)))
            throw new Unlifted(d, "useState initializer with a block body");
        const vName = vEl.name.text;
        const slot = this.bind(vEl, vName);
        const setterName = sEl.name.text;
        this.setters.set(sEl, slot);
        const ty = this.tyOfType(this.checker.getTypeAtLocation(vEl.name));
        const f = {};
        if (setterName !== `set${vName[0].toUpperCase()}${vName.slice(1)}`)
            f.setter = setterName;
        if (lazy)
            f.lazy = true;
        if (!a0)
            f.noArg = true;
        if (c.typeArguments)
            f.typeArgs = c.typeArguments.map((t) => t.getText(this.sf));
        if (ts.isPropertyAccessExpression(c.expression))
            f.ns = c.expression.expression.getText(this.sf);
        return (rest) => this.mk("struct.ui.state", { args: [init], regions: [{ params: [{ uid: slot, ty }], body: rest }], ...(Object.keys(f).length ? { f } : {}) });
    }
    memoHook(d, c, hook) {
        const fnArg = c.arguments[0];
        if (!fnArg || c.arguments.length > 2)
            throw new Unlifted(d, `${hook} arity`);
        const keys = c.arguments[1] ? this.expr(c.arguments[1]) : this.mk("core.list");
        const f = { hook };
        let body;
        if (hook === "useCallback") {
            const clo = this.expr(fnArg);
            if (!("op" in clo) || clo.op !== "eff.clo")
                throw new Unlifted(d, "useCallback of a non-closure");
            body = [this.mk("core.ret", { args: [clo] })];
        }
        else {
            if (!ts.isArrowFunction(fnArg) || fnArg.parameters.length || fnArg.modifiers?.length)
                throw new Unlifted(d, "useMemo of a non-closure");
            const compute = this.closure(fnArg);
            if (compute.uid)
                this.units = this.units.filter(([u]) => u !== compute.uid);
            if (compute.f)
                f.compute = compute.f;
            body = compute.regions[0].body;
        }
        if (c.typeArguments)
            f.typeArgs = c.typeArguments.map((t) => t.getText(this.sf));
        if (ts.isPropertyAccessExpression(c.expression))
            f.ns = c.expression.expression.getText(this.sf);
        const u = this.bind(d, d.name.text);
        const ty = this.tyOfType(this.checker.getTypeAtLocation(d.name));
        return (rest) => this.mk("struct.ui.memo", { args: [keys], regions: [{ params: [], body }, { params: [{ uid: u, ty }], body: rest }], f });
    }
    styleLet(d) {
        let init = d.initializer;
        let asConst = false;
        if (ts.isAsExpression(init) && init.type.getText(this.sf) === "const") {
            init = init.expression;
            asConst = true;
        }
        const style = this.styleOf(init);
        if (asConst)
            style.f = { ...(style.f ?? {}), asConst: true };
        const u = this.bind(d, d.name.text);
        return (rest) => this.mk("core.let", { args: [style], regions: [{ params: [{ uid: u, ty: { k: "abstract", ref: uidOf("abstract:style.map") } }], body: rest }] });
    }
    // ---------- JSX ----------
    jsx(n) {
        // a line break after the opening tag or before the closing one: the formatter keeps the children broken
        const nlOf = (cs) => {
            const first = cs[0];
            const last = cs[cs.length - 1];
            return (first && ts.isJsxText(first) && /^[ \t]*\r?\n/.test(first.text) ? 1 : 0) | (last && ts.isJsxText(last) && /\r?\n[ \t]*$/.test(last.text) ? 2 : 0);
        };
        if (ts.isJsxFragment(n)) {
            const nl = nlOf(n.children);
            return this.mk("struct.ui.fragment", { regions: [{ params: [], body: this.children(n.children) }], ...(nl ? { f: { nl } } : {}) });
        }
        const open = ts.isJsxElement(n) ? n.openingElement : n;
        if (open.typeArguments)
            throw new Unlifted(n, "JSX type arguments");
        const tag = open.tagName.getText(this.sf);
        const f = {};
        if (ts.isJsxElement(n)) {
            const nl = nlOf(n.children);
            if (nl)
                f.nl = nl;
        }
        // comments between attributes, taken before the attribute values are lifted
        const notes = this.listTrivia(open.attributes.properties, open.attributes.end);
        if (notes.tail)
            throw new Unlifted(n, "comment at the end of a JSX tag");
        delete notes.blanks;
        if (Object.keys(notes).length)
            f.attrNotes = notes;
        const done = (op, attrs, kids, at, extra = {}) => {
            if (ts.isJsxElement(n) && !kids.length)
                f.open = true;
            const ff = { ...f, ...extra };
            return this.mk(op, { args: attrs, ...(at ? { attrs: at } : {}), regions: [{ params: [], body: kids }], ...(Object.keys(ff).length ? { f: ff } : {}) });
        };
        if (/^[a-z]/.test(tag) && ts.isIdentifier(open.tagName)) {
            const attrs = this.attrs(open.attributes, "el");
            return done("struct.ui.el", attrs, ts.isJsxElement(n) ? this.children(n.children) : [], { tag });
        }
        if (!ts.isIdentifier(open.tagName) && !ts.isPropertyAccessExpression(open.tagName))
            throw new Unlifted(n, "JSX tag");
        const sym = this.resolved(ts.isPropertyAccessExpression(open.tagName) ? open.tagName.name : open.tagName);
        const d = sym?.valueDeclaration ?? sym?.declarations?.[0];
        // an import whose package has no types: a library component named by its import
        const imp = !d && ts.isIdentifier(open.tagName) ? this.importOf(open.tagName) : undefined;
        if (imp) {
            const attrs = this.attrs(open.attributes, "use");
            const kids = ts.isJsxElement(n) ? this.children(n.children) : [];
            return done(this.libOp({ ...generatedEntry(imp, tag), key: `${imp}|${tag}` }), attrs, kids, undefined, { jsxTag: tag });
        }
        if (!d) {
            this.findings.push(`unresolved JSX tag ${tag} at ${this.file}:${this.line(n)}`);
            throw new Unlifted(n, "unresolved JSX tag");
        }
        const origin = originOf(d);
        if (origin.startsWith("repo:") && (this.binderUid.has(d) || !ts.isIdentifier(open.tagName)))
            throw new Unlifted(n, "component from a local binding or member");
        const attrs = this.attrs(open.attributes, "use", sym);
        const kids = ts.isJsxElement(n) ? this.children(n.children) : [];
        if (origin.startsWith("repo:")) {
            const u = this.declUidFor(d);
            this.names[u] ??= tag;
            return done("struct.ui.use", attrs, kids, { component: u }, this.names[u] !== tag ? { tag } : {});
        }
        // a library component: a lib op of its pack, with the children as its region
        const e = this.lookup(sym, this.qual(sym));
        return done(this.libOp(e), attrs, kids, undefined, { jsxTag: tag });
    }
    /** The package an identifier is imported from, when its import does not resolve to declarations. */
    importOf(id) {
        const s = this.checker.getSymbolAtLocation(id);
        const d = s?.declarations?.[0];
        if (!d || !ts.isImportSpecifier(d))
            return undefined;
        const spec = d.parent.parent.parent.moduleSpecifier;
        if (!ts.isStringLiteral(spec) || spec.text.startsWith("."))
            return undefined;
        return spec.text.startsWith("@") ? spec.text.split("/").slice(0, 2).join("/") : spec.text.split("/")[0];
    }
    children(cs) {
        const out = [];
        let comment = [];
        // a blank line before a child is kept, as the formatter keeps it
        let blank = false;
        const lead = (op) => {
            if (comment.length || blank)
                op.f = { ...(op.f ?? {}), ...(comment.length ? { jsxLead: comment } : {}), ...(blank ? { blank: true } : {}) };
            comment = [];
            blank = false;
        };
        for (const c of cs) {
            if (ts.isJsxText(c)) {
                const t = jsxText(c.text);
                if (!t) {
                    if (out.length && /\n[ \t]*\r?\n/.test(c.text))
                        blank = true;
                    continue;
                }
                const ls = c.text.split(/\r?\n/);
                const content = ls.flatMap((l, i) => (l.trim() ? [i] : []));
                if (ls.slice(content[0], content[content.length - 1]).some((l) => !l.trim()))
                    throw new Unlifted(c, "JSX text with a blank line");
                if (out.length && /^[ \t]*\r?\n[ \t]*\r?\n/.test(c.text))
                    blank = true;
                // a line break between text and a neighbour is layout the formatter keeps
                const nlb = c !== cs[0] && !blank && /^[ \t]*\r?\n/.test(c.text);
                const nla = c !== cs[cs.length - 1] && /\r?\n[ \t]*$/.test(c.text) && !/\r?\n[ \t]*\r?\n[ \t]*$/.test(c.text);
                const op = this.mk("struct.ui.text", { args: [{ lit: t }], ...(nlb || nla ? { f: { ...(nlb ? { nlb } : {}), ...(nla ? { nla } : {}) } } : {}) });
                lead(op);
                out.push(op);
                if (/\r?\n[ \t]*\r?\n[ \t]*$/.test(c.text))
                    blank = true;
                continue;
            }
            if (ts.isJsxExpression(c) && !c.expression) {
                // {/* comment */}
                const inner = this.sf.text.slice(c.getStart(this.sf) + 1, c.getEnd() - 1).trim();
                if (inner)
                    comment.push(inner);
                continue;
            }
            const op = this.guarded(c, () => {
                if (ts.isJsxExpression(c)) {
                    if (c.dotDotDotToken)
                        throw new Unlifted(c, "JSX spread child");
                    return this.childExpr(c.expression);
                }
                return this.jsx(c);
            }, (g) => g);
            lead(op);
            if (op.op !== "core.gap")
                this.unit(op, c);
            out.push(op);
        }
        if (comment.length)
            out.push(this.mk("core.none", { f: { jsxTail: comment } }));
        return out;
    }
    childExpr(e) {
        const t = this.checker.getTypeAtLocation(e);
        const isNode = (x) => {
            const y = ts.isParenthesizedExpression(x) ? x.expression : x;
            return isJsx(y) || y.kind === K.NullKeyword;
        };
        // cond && <x/>
        if (ts.isBinaryExpression(e) && e.operatorToken.kind === K.AmpersandAmpersandToken && isNode(e.right))
            return this.mk("struct.ui.when", { args: [this.cond(e.left)], regions: [{ params: [], body: [this.nodeOf(e.right)] }] });
        // cond ? <a/> : <b/>
        if (ts.isConditionalExpression(e) && (isNode(e.whenTrue) || isNode(e.whenFalse)))
            return this.mk("struct.ui.when", { args: [this.cond(e.condition)], regions: [{ params: [], body: [this.nodeOf(e.whenTrue)] }, { params: [], body: [this.nodeOf(e.whenFalse)] }] });
        // xs.map((x) => <X key=.../>)
        if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && !(e.flags & ts.NodeFlags.OptionalChain) && e.expression.name.text === "map" && e.arguments.length === 1 && (ts.isArrowFunction(e.arguments[0]) || ts.isFunctionExpression(e.arguments[0]))) {
            const sym = this.resolved(e.expression.name);
            const key = sym ? this.qual(sym) : "";
            const cb = e.arguments[0];
            if ((key === "Array.map" || key === "ReadonlyArray.map") && cb.parameters.length === 1 && !cb.modifiers?.length && hasJsx(cb.body)) {
                const coll = this.expr(e.expression.expression);
                const clo = this.closure(cb);
                const r = clo.regions[0];
                if (!keyed(r.body))
                    this.findings.push(`each without a key at ${this.file}:${this.line(e)}`);
                return this.mk("struct.ui.each", { args: [coll], regions: [r], ...(clo.uid ? { uid: clo.uid } : {}), ...(clo.f ? { f: clo.f } : {}) });
            }
        }
        if (isNode(e))
            return this.nodeOf(e);
        if (ts.isStringLiteral(e))
            return this.mk("struct.ui.text", { args: [{ lit: e.text }], f: { braced: true } });
        const flags = t.flags;
        if (flags & ts.TypeFlags.StringLike || flags & ts.TypeFlags.NumberLike)
            return this.mk("struct.ui.text", { args: [this.toText(e)] });
        // anything else React renders as it is: a node, a list of nodes, nothing
        return this.mk("struct.ui.slot", { args: [this.expr(e)] });
    }
    nodeOf(e) {
        if (ts.getLeadingCommentRanges(this.sf.text, e.getFullStart())?.length)
            throw new Unlifted(e, "comment in a JSX branch");
        if (ts.isParenthesizedExpression(e)) {
            const inner = this.nodeOf(e.expression);
            inner.f = { ...(inner.f ?? {}), paren: true };
            return inner;
        }
        if (e.kind === K.NullKeyword)
            return this.mk("core.none", { f: { node: true } });
        if (isJsx(e))
            return this.jsx(e);
        // a branch that is not a node literal: rendered as it is
        return this.mk("struct.ui.slot", { args: [this.expr(e)] });
    }
    line(n) {
        return this.sf.getLineAndCharacterOfPosition(n.getStart(this.sf)).line + 1;
    }
    attrs(a, where, compSym) {
        return a.properties.map((p) => this.guarded(p, () => this.attr(p, where, compSym), (g) => g));
    }
    attr(p, where, compSym) {
        if (ts.isJsxSpreadAttribute(p))
            throw new Unlifted(p, "JSX spread attribute");
        const name = p.name.getText(this.sf);
        const init = p.initializer;
        if (init && !ts.isStringLiteral(init) && !(ts.isJsxExpression(init) && init.expression))
            throw new Unlifted(p, "JSX attribute value");
        const braced = !!init && ts.isJsxExpression(init) && !!init.expression && ts.isStringLiteral(init.expression);
        const f = braced ? { braced: true } : {};
        if (!init)
            f.bare = true;
        if (where === "el" && /^on[A-Z]/.test(name)) {
            const ev = EVENT_OF[name] ?? name.slice(2).toLowerCase();
            if ((PROP_OF[ev] ?? `on${ev[0].toUpperCase()}${ev.slice(1)}`) !== name)
                f.prop = name;
        }
        if (where === "el" && name === "className" && init && ts.isStringLiteral(init) && this.sheet()) {
            const cls = this.classSet(init.text);
            if (cls)
                return cls;
        }
        if (where === "el" && name === "style" && init && ts.isJsxExpression(init) && init.expression) {
            const e = init.expression;
            if (ts.isObjectLiteralExpression(e)) {
                const st = this.styleOf(e);
                // a literal holding one spread alone would read as an expression style
                if (e.properties.length === 1 && ts.isSpreadAssignment(e.properties[0]))
                    st.f = { ...(st.f ?? {}), literal: true };
                return st;
            }
            return this.mk("struct.ui.style", { args: [this.expr(e)] });
        }
        const handler = /^on[A-Z]/.test(name) && !!init && ts.isJsxExpression(init) && !!init.expression;
        if (handler) {
            const e = init.expression;
            const at = where === "el" ? { event: EVENT_OF[name] ?? name.slice(2).toLowerCase() } : { port: this.portUid(compSym, name) };
            if (where === "el" && !EVENT_OF[name])
                this.findings.push(`unmapped event ${name}`);
            if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) {
                const clo = this.closure(e);
                const row = clo.attrs?.row ?? [];
                return this.mk("struct.ui.on", { attrs: at, regions: clo.regions, ...(clo.uid ? { uid: clo.uid } : {}), ...(row.length ? { ty: { k: "fn", params: clo.regions[0].params.map(() => ({ k: "dyn" })), ret: { k: "unit" }, row: { effects: row } } } : {}), f: { ...(clo.f ?? {}), ...f } });
            }
            // onSubmit={save}: the eta-reduced handler
            const fn = this.expr(e);
            const evt = uidOf(`${this.declUid}/${this.counter++}:evt`);
            this.names[evt] = "e";
            return this.mk("struct.ui.on", { attrs: at, regions: [{ params: [{ uid: evt, ty: { k: "abstract", ref: uidOf("abstract:ui.event") } }], body: [this.mk("eff.apply", { args: [fn, { ref: evt }] })] }], f: { ...f, eta: true } });
        }
        const value = !init ? { lit: true } : ts.isStringLiteral(init) ? { lit: init.text } : this.expr(init.expression);
        return this.mk("struct.ui.attr", { args: [value], attrs: { name: where === "el" ? (ATTR_OF[name] ?? name) : name }, ...(Object.keys(f).length ? { f } : {}) });
    }
    portUid(compSym, prop) {
        const d = compSym?.valueDeclaration ?? compSym?.declarations?.[0];
        if (d && (ts.isFunctionDeclaration(d) || ts.isVariableDeclaration(d))) {
            const t = this.checker.getTypeOfSymbolAtLocation(compSym, d);
            const p = t.getCallSignatures()[0]?.parameters[0];
            const pt = p && this.checker.getTypeOfSymbolAtLocation(p, d);
            const ps = pt?.getProperty(prop);
            if (ps)
                return this.memberRef(ps, prop);
        }
        const u = uidOf(`port:${compSym?.getName()}.${prop}`);
        this.names[u] = prop;
        return u;
    }
    /** A class set when the sheet defines every class; otherwise the attribute stays a string. */
    classSet(text) {
        const names = text.split(/\s+/).filter(Boolean);
        const uids = names.map((c) => classUid(c, this.sheet()));
        if (!names.length || uids.some((u) => !u)) {
            this.missingClasses.push(...names.filter((_, i) => !uids[i]));
            return null;
        }
        names.forEach((c, i) => (this.names[uids[i]] = c));
        const normal = names.join(" ") === text;
        return this.mk("struct.ui.class", { attrs: { classes: uids }, ...(normal ? {} : { f: { raw: text } }) });
    }
    /** An inline style object: typed declarations where the grammar accepts them, raw otherwise. */
    styleOf(o) {
        const decls = [];
        for (const p of o.properties) {
            if (ts.isSpreadAssignment(p)) {
                decls.push(this.expr(p.expression));
                continue;
            }
            if (!ts.isPropertyAssignment(p) || !ts.isIdentifier(p.name))
                throw new Unlifted(p, "style member");
            const prop = p.name.text.replace(/[A-Z]/g, (c) => `-${c.toLowerCase()}`);
            const v = p.initializer;
            if (ts.isStringLiteral(v) || ts.isNumericLiteral(v)) {
                if (ts.isNumericLiteral(v) && v.getText(this.sf) !== String(Number(v.text)))
                    throw new Unlifted(p, "style number spelling");
                if (ts.isStringLiteral(v) && v.getText(this.sf).slice(1, -1) !== v.text)
                    throw new Unlifted(p, "style string escape");
                const ok = cssValueParses(prop, v.text);
                decls.push(this.mk(ok ? "struct.style.decl" : "struct.style.raw", { attrs: { property: prop, value: v.text }, ...(ts.isNumericLiteral(v) ? { f: { num: true } } : {}) }));
                continue;
            }
            // an expression value: every value it can take must parse
            const lits = this.possibleStrings(v);
            const ok = lits !== null && lits.every((x) => x === null || cssValueParses(prop, x));
            decls.push(this.mk(ok ? "struct.style.decl" : "struct.style.raw", { args: [this.expr(v)], attrs: { property: prop } }));
        }
        const f = {};
        if (o.properties.length && this.sf.text.slice(o.getStart(this.sf) + 1, o.properties[0].getStart(this.sf)).includes("\n"))
            f.expanded = true;
        if (/\/[/*]/.test(o.getText(this.sf)))
            throw new Unlifted(o, "comment in a style object");
        return this.mk("struct.ui.style", { args: decls, ...(Object.keys(f).length ? { f } : {}) });
    }
    /** The string values an expression can take, when they are all literal (null for undefined). */
    possibleStrings(e) {
        if (ts.isParenthesizedExpression(e))
            return this.possibleStrings(e.expression);
        if (ts.isStringLiteral(e))
            return [e.text];
        if (ts.isIdentifier(e)) {
            if (e.text === "undefined")
                return [null];
            const d = this.resolved(e)?.valueDeclaration;
            if (d && ts.isVariableDeclaration(d) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const)
                return this.possibleStrings(d.initializer);
            return null;
        }
        if (ts.isConditionalExpression(e)) {
            const a = this.possibleStrings(e.whenTrue);
            const b = this.possibleStrings(e.whenFalse);
            return a && b ? [...a, ...b] : null;
        }
        return null;
    }
    // ---------- declarations ----------
    /** The function a top-level statement declares as a component or hook, if it is one. */
    componentOf(st) {
        let fn;
        let name = "";
        let decl;
        let declType;
        if (ts.isFunctionDeclaration(st) && st.name && st.body && !st.asteriskToken && !st.modifiers?.some((m) => m.kind === K.DefaultKeyword || m.kind === K.DeclareKeyword)) {
            fn = st;
            name = st.name.text;
            decl = st;
        }
        else if (ts.isVariableStatement(st) && st.declarationList.declarations.length === 1 && st.declarationList.flags & ts.NodeFlags.Const && !st.modifiers?.some((m) => m.kind === K.DeclareKeyword)) {
            const d = st.declarationList.declarations[0];
            if (ts.isIdentifier(d.name) && d.initializer && (ts.isArrowFunction(d.initializer) || (ts.isFunctionExpression(d.initializer) && !d.initializer.name && !d.initializer.asteriskToken))) {
                fn = d.initializer;
                name = d.name.text;
                decl = d;
                if (d.type)
                    declType = d.type.getText(this.sf);
            }
        }
        if (!fn || !decl || fn.modifiers?.some((m) => m.kind === K.AsyncKeyword))
            return null;
        const usesHooks = (n) => (ts.isCallExpression(n) && !!this.hookName(n)?.startsWith("use")) || !!ts.forEachChild(n, (k) => (ts.isFunctionLike(k) && k !== fn ? undefined : usesHooks(k) ? true : undefined));
        const body = fn.body;
        if (HOOK.test(name) && usesHooks(body))
            return { fn, name, hook: true, decl, declType };
        if (PASCAL.test(name) && (hasJsx(body) || usesHooks(body)) && fn.parameters.length <= 1)
            return { fn, name, hook: false, decl, declType };
        return null;
    }
    liftStatement(st, decls, infos, li) {
        const push = (d, name, kind) => {
            decls.push(d);
            infos.push({ uid: d.uid, name, file: this.file, kind, ...li, gaps: [...this.gaps], casts: this.casts });
        };
        this.ui = !this.off.has(st.getStart(this.sf));
        if (!this.ui)
            return super.liftStatement(st, decls, infos, li);
        const c = this.componentOf(st);
        if (c) {
            const u = this.declUidFor(c.decl);
            this.declUid = u;
            this.names[u] = c.name;
            if (ts.isVariableDeclaration(c.decl))
                this.binderUid.set(c.decl, u);
            this.inComponent = true;
            this.ports.clear();
            this.portFields.clear();
            this.markOrderDependent(c.fn);
            try {
                const { fn } = c;
                const { params, pre, f } = this.params(fn.parameters);
                // ports: props of function type, or records of functions
                this.collectPorts(fn.parameters[0]);
                const form = { ...f, decl: ts.isFunctionDeclaration(fn) ? "function" : ts.isFunctionExpression(fn) ? "function-expr" : "arrow" };
                let body;
                if (ts.isArrowFunction(fn) && !ts.isBlock(fn.body)) {
                    body = [this.mk("core.ret", { args: [this.expr(fn.body)] })];
                    form.concise = true;
                }
                else
                    body = this.blockNode(fn.body);
                for (const p of [...pre].reverse())
                    body = p(body);
                if (fn.type)
                    form.ret = fn.type.getText(this.sf);
                if (fn.typeParameters)
                    form.typeParams = fn.typeParameters.map((t, i, all) => `${t.getText(this.sf)}${all.hasTrailingComma && i === all.length - 1 ? "," : ""}`);
                if (c.declType)
                    form.declType = c.declType;
                const comp = this.mk("struct.ui.component", { attrs: { ports: [...this.portFields] }, regions: [{ params, body }], f: form });
                push({ kind: "struct", uid: u, dialect: "struct.ui", entity: c.hook ? "component-hook" : "component", body: [comp] }, c.name, c.hook ? "hook" : "component");
                this.components.push({ name: c.name, kind: c.hook ? "hook" : "component", lines: li.lines });
            }
            finally {
                this.inComponent = false;
            }
            return;
        }
        if (ts.isVariableStatement(st) && st.declarationList.declarations.length === 1 && this.sheet()) {
            const d = st.declarationList.declarations[0];
            if (ts.isIdentifier(d.name) && d.initializer && ts.isStringLiteral(d.initializer) && !d.type && st.declarationList.flags & ts.NodeFlags.Const && this.onlyStyleUses(d) && cssValueParses("color", d.initializer.text)) {
                const u = this.declUidFor(d);
                this.declUid = u;
                this.names[u] = d.name.text;
                this.binderUid.set(d, u);
                push({ kind: "struct", uid: u, dialect: "struct.style", entity: "token", body: [this.mk("struct.style.token", { attrs: { type: "color", value: d.initializer.text } })] }, d.name.text, "token");
                return;
            }
        }
        super.liftStatement(st, decls, infos, li);
    }
    collectPorts(p) {
        if (!p)
            return;
        const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(p));
        for (const prop of t.getProperties()) {
            const pt = this.checker.getNonNullableType(this.checker.getTypeOfSymbolAtLocation(prop, p));
            const fnish = pt.getCallSignatures().length > 0 || (pt.getProperties().length > 0 && pt.getProperties().every((q) => this.checker.getTypeOfSymbolAtLocation(q, p).getCallSignatures().length > 0));
            if (!fnish)
                continue;
            this.portFields.add(this.memberRef(prop, stableName(prop.getName())));
            // the destructured binder for this prop
            if (ts.isObjectBindingPattern(p.name))
                for (const el of p.name.elements) {
                    const key = el.propertyName ? el.propertyName.getText(this.sf) : el.name.text;
                    if (key === prop.getName()) {
                        const u = this.binderUid.get(el);
                        if (u)
                            this.ports.add(u);
                    }
                }
        }
    }
    /** Effects keyed on a slot that an earlier effect in the same component writes. */
    markOrderDependent(fn) {
        this.orderDependent.clear();
        const slotOfSetter = new Map();
        const effects = [];
        const visit = (n) => {
            if (ts.isVariableDeclaration(n) && ts.isArrayBindingPattern(n.name) && n.initializer && ts.isCallExpression(n.initializer) && this.hookName(n.initializer) === "useState") {
                const [v, s] = n.name.elements;
                const vs = v && ts.isBindingElement(v) && this.checker.getSymbolAtLocation(v.name);
                const ss = s && ts.isBindingElement(s) && this.checker.getSymbolAtLocation(s.name);
                if (vs && ss)
                    slotOfSetter.set(ss, vs);
            }
            if (ts.isCallExpression(n) && (this.hookName(n) === "useEffect" || this.hookName(n) === "useLayoutEffect"))
                effects.push(n);
            ts.forEachChild(n, visit);
        };
        visit(fn);
        if (effects.length < 2)
            return;
        const written = new Set();
        for (const e of effects) {
            const keys = e.arguments[1];
            const reads = new Set();
            if (keys) {
                const r = (n) => {
                    if (ts.isIdentifier(n)) {
                        const s = this.checker.getSymbolAtLocation(n);
                        if (s)
                            reads.add(s);
                    }
                    ts.forEachChild(n, r);
                };
                r(keys);
            }
            if ([...reads].some((s) => written.has(s)))
                this.orderDependent.add(e);
            const w = (n) => {
                if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) {
                    const s = this.checker.getSymbolAtLocation(n.expression);
                    const slot = s && slotOfSetter.get(s);
                    if (slot)
                        written.add(slot);
                }
                ts.forEachChild(n, w);
            };
            if (e.arguments[0])
                w(e.arguments[0]);
        }
    }
    /** Every reference flows only into inline style values (through consts and conditionals). */
    onlyStyleUses(d) {
        const sym = this.resolved(d.name);
        let refs = 0;
        let ok = true;
        const check = (id) => {
            let x = id;
            while (ts.isParenthesizedExpression(x.parent) || (ts.isConditionalExpression(x.parent) && x.parent.condition !== x))
                x = x.parent;
            const p = x.parent;
            if (ts.isPropertyAssignment(p) && p.initializer === x && ts.isObjectLiteralExpression(p.parent)) {
                const attr = ts.findAncestor(p.parent, (y) => ts.isJsxAttribute(y));
                return !!attr && attr.name.getText(this.sf) === "style";
            }
            if (ts.isVariableDeclaration(p) && p.initializer === x && ts.isIdentifier(p.name)) {
                const s2 = this.resolved(p.name);
                const fn = ts.findAncestor(p, ts.isFunctionLike) ?? this.sf;
                let all = true;
                let any = false;
                const v = (y) => {
                    if (ts.isIdentifier(y) && y !== p.name && this.resolved(y) === s2) {
                        any = true;
                        if (!check(y))
                            all = false;
                    }
                    ts.forEachChild(y, v);
                };
                v(fn);
                return any && all;
            }
            return false;
        };
        const visit = (n) => {
            if (ts.isIdentifier(n) && n !== d.name && this.resolved(n) === sym) {
                refs++;
                if (!check(n))
                    ok = false;
            }
            ts.forEachChild(n, visit);
        };
        visit(this.sf);
        return refs > 0 && ok;
    }
    /** Style-map constants inside components: a const object whose every use is a style value. */
    markStyleConsts(sf) {
        const visit = (n) => {
            if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && ts.findAncestor(n, ts.isFunctionLike)) {
                let init = n.initializer;
                if (ts.isAsExpression(init))
                    init = init.expression;
                if (ts.isObjectLiteralExpression(init) && this.styleMapUses(n))
                    this.styleConsts.add(n);
            }
            ts.forEachChild(n, visit);
        };
        visit(sf);
    }
    styleMapUses(d) {
        const sym = this.resolved(d.name);
        const fn = ts.findAncestor(d, ts.isFunctionLike);
        let refs = 0;
        let ok = true;
        const visit = (n) => {
            if (ts.isIdentifier(n) && n !== d.name && this.resolved(n) === sym) {
                refs++;
                const p = n.parent;
                const inStyleAttr = ts.isJsxExpression(p) && ts.isJsxAttribute(p.parent) && p.parent.name.getText(this.sf) === "style";
                const spreadInStyle = ts.isSpreadAssignment(p) && !!ts.findAncestor(p, (y) => ts.isJsxAttribute(y) && y.name.getText(this.sf) === "style");
                if (!inStyleAttr && !spreadInStyle)
                    ok = false;
            }
            ts.forEachChild(n, visit);
        };
        visit(fn);
        return refs > 0 && ok;
    }
    liftFile(file, sf) {
        this.file = file;
        this.sf = sf;
        this.markStyleConsts(sf);
        return super.liftFile(file, sf);
    }
}
/** Whether an item closure's root element carries a key. */
function keyed(body) {
    for (const o of body) {
        if (o.op === "core.ret") {
            const root = o.args?.[0];
            return !!root && "op" in root && (root.args ?? []).some((a) => "op" in a && a.op === "struct.ui.attr" && a.attrs.name === "key");
        }
        if (o.regions?.length === 1 && o.op !== "core.ite" && keyed(o.regions[0].body))
            return true;
    }
    return false;
}
const isHostDecl = (s) => {
    const d = s?.declarations?.[0];
    return !!d && originOf(d).startsWith("ts-lib:");
};
