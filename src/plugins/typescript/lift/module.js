// Whole-module lifting: top-level statements to declarations, written types lifted syntax-directed
// (type-level computation keeps its written text as spelling), and line attribution per declaration.
import path from "node:path";
import ts from "typescript5";
import { codeLineSet } from "../lines.js";
import { project } from "../config.js";
import { isHost, Lifter, optOf, Unlifted, typeDecl, uidOf } from "./lifter.js";
import { originOf } from "../origin.js";
export class ModuleLifter extends Lifter {
    tyOfNode(n, fallback) {
        if (!n)
            return fallback ? this.tyOfType(this.checker.getTypeAtLocation(fallback)) : { k: "dyn" };
        return this.typeNode(n);
    }
    /** Written type -> IR type. The forms (`f`) hold only spelling; type-level computation keeps its text. */
    typeNode(n) {
        const K = ts.SyntaxKind;
        const kw = {
            [K.StringKeyword]: { k: "str" },
            [K.NumberKeyword]: { k: "f64" },
            [K.BooleanKeyword]: { k: "bool" },
            [K.UnknownKeyword]: { k: "dyn" },
            [K.AnyKeyword]: { k: "dyn", f: { any: true } },
            [K.VoidKeyword]: { k: "unit", f: { void: true } },
            [K.UndefinedKeyword]: { k: "unit", f: { undefined: true } },
            [K.NeverKeyword]: { k: "sum", variants: [] },
        };
        if (kw[n.kind])
            return structuredClone(kw[n.kind]);
        if (ts.isParenthesizedTypeNode(n)) {
            const inner = this.typeNode(n.type);
            return { ...inner, f: { ...(inner.f ?? {}), paren: true } };
        }
        if (ts.isLiteralTypeNode(n)) {
            const l = n.literal;
            if (l.kind === K.NullKeyword)
                return { k: "unit", f: { null: true } };
            if (ts.isStringLiteral(l))
                return { k: "refine", of: { k: "str" }, pred: { in: [l.text] } };
            if (ts.isNumericLiteral(l))
                return { k: "refine", of: { k: "f64" }, pred: { in: [Number(l.text)] } };
            if (l.kind === K.TrueKeyword || l.kind === K.FalseKeyword)
                return { k: "refine", of: { k: "bool" }, pred: { in: [l.kind === K.TrueKeyword] } };
        }
        if (ts.isUnionTypeNode(n) || ts.isIntersectionTypeNode(n) || ts.isTupleTypeNode(n)) {
            // a comment before a leading `|` sits in the union's leading trivia
            const lead = ts.getLeadingCommentRanges(this.sf.text, n.getFullStart())?.[0];
            const text = this.sf.text.slice(lead && /^s*[|&]/.test(n.getText(this.sf)) ? lead.pos : n.getStart(this.sf), n.end);
            if (hasComment(text))
                return { ...this.tyOfType(this.checker.getTypeFromTypeNode(n)), f: { residue: text } };
        }
        if (ts.isUnionTypeNode(n)) {
            const nil = (t) => (ts.isLiteralTypeNode(t) && t.literal.kind === K.NullKeyword ? "null" : t.kind === K.UndefinedKeyword ? "undefined" : null);
            const nils = n.types.map((t, i) => [i, nil(t)]).filter(([, k]) => k);
            const rest = n.types.filter((t) => !nil(t));
            const lits = rest.every((t) => ts.isLiteralTypeNode(t) && ts.isStringLiteral(t.literal));
            let inner;
            if (rest.length === 1)
                inner = this.typeNode(rest[0]);
            else if (lits)
                inner = { k: "refine", of: { k: "str" }, pred: { in: rest.map((t) => t.literal.text) } };
            else
                inner = { k: "sum", variants: rest.map((t, i) => ({ uid: uidOf(`${this.declUid}/sum${this.counter++}:${i}`), ty: this.typeNode(t) })) };
            if (!nils.length)
                return inner;
            const f = nils.length === 1 && nils[0][1] === "null" && nils[0][0] === n.types.length - 1 ? undefined : { nils };
            return { k: "option", of: inner, ...(f ? { f } : {}) };
        }
        if (ts.isArrayTypeNode(n))
            return { k: "list", of: this.typeNode(n.elementType) };
        if (ts.isTypeOperatorNode(n) && n.operator === K.ReadonlyKeyword) {
            const inner = this.typeNode(n.type);
            if (inner.f?.paren || inner.f?.readonly)
                return { ...this.tyOfType(this.checker.getTypeFromTypeNode(n)), f: { residue: n.getText(this.sf) } };
            return { ...inner, f: { ...(inner.f ?? {}), readonly: true } };
        }
        if (ts.isTupleTypeNode(n))
            return { k: "record", fields: n.elements.map((e, i) => ({ uid: uidOf(`${this.declUid}/tuple${this.counter++}:${i}`), ty: this.typeNode(e) })), f: { tuple: true } };
        if (ts.isTypeLiteralNode(n)) {
            const r = this.members(n.members, n.end - 1);
            if (n.members.length && this.sf.text.slice(n.getStart(this.sf) + 1, n.members[0].getStart(this.sf)).includes("\n"))
                r.f = { ...(r.f ?? {}), expanded: true };
            Object.defineProperty(r, "$pos", { value: n.getStart(this.sf), enumerable: false });
            return r;
        }
        if (ts.isFunctionTypeNode(n)) {
            // 1.1 fn types have no rest parameter: keep the written text
            if (n.parameters.some((p) => p.dotDotDotToken))
                return { ...this.tyOfType(this.checker.getTypeFromTypeNode(n)), f: { residue: n.getText(this.sf) } };
            const params = n.parameters.map((p) => {
                const u = uidOf(`${this.declUid}/fnp${this.counter++}:${p.name.getText(this.sf)}`);
                this.names[u] = p.name.getText(this.sf);
                return { uid: u, ty: p.type ? this.typeNode(p.type) : { k: "dyn" }, ...(p.questionToken ? { optional: true } : {}) };
            });
            return { k: "fn", params: params.map((p) => p.ty), ret: this.typeNode(n.type), row: { effects: [] }, f: { names: params.map((p) => p.uid), ...(params.some((p) => p.optional) ? { optional: params.map((p) => !!p.optional) } : {}), ...(n.typeParameters ? { typeParams: n.typeParameters.map((t) => t.getText(this.sf)) } : {}) } };
        }
        if (ts.isTypeReferenceNode(n)) {
            const s = this.checker.getSymbolAtLocation(n.typeName);
            const sym = s && s.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(s) : s;
            const d = typeDecl(sym);
            const name = n.typeName.getText(this.sf);
            // arguments are lifted only where kept: a discarded one would still declare its members
            let lifted;
            const keep = this.declaredMembers.size;
            const argsOf = () => (lifted ??= (n.typeArguments ?? []).map((a) => this.typeNode(a)));
            if (d && ts.isTypeParameterDeclaration(d))
                return { k: "var", name };
            if (d) {
                const origin = originOf(d);
                const host = origin.startsWith("ts-lib:") || ["@types/node", "bun-types", "undici-types"].includes(origin);
                if (host && ["ReturnType", "Omit", "Pick", "Partial", "Parameters", "Awaited", "NonNullable"].includes(name))
                    return { ...this.tyOfType(this.checker.getTypeFromTypeNode(n)), f: { residue: n.getText(this.sf) } };
                const args = argsOf();
                if (origin.startsWith("repo:")) {
                    const u = this.declUidFor(d);
                    this.names[u] ??= name;
                    return { k: "named", ref: u, ...(args.length ? { args } : {}), ...(name !== this.names[u] ? { f: { name } } : {}) };
                }
                if (host && (name === "Array" || name === "ReadonlyArray"))
                    return { k: "list", of: args[0], f: { generic: name } };
                if (host && name === "Record")
                    return { k: "map", key: args[0], value: args[1], f: { record: true } };
                if (host && name === "Promise")
                    return { k: "abstract", ref: uidOf("abstract:async.Promise"), args, f: { name } };
                if (host && (name === "Set" || name === "ReadonlySet"))
                    return { k: "set", of: args[0], f: { name } };
                if (host && name === "Map")
                    return { k: "omap", key: args[0], value: args[1], f: { name } };
                const lib = this.libType(origin, sym.getName());
                if (lib)
                    return { ...lib, ...(args.length ? { args } : {}), f: { name } };
            }
            this.dropMembers(keep);
            return { ...this.tyOfType(this.checker.getTypeFromTypeNode(n)), f: { residue: n.getText(this.sf) } };
        }
        // type-level computation (typeof, indexed access, keyof, intersections): expanded type, written text kept
        return { ...this.tyOfType(this.checker.getTypeFromTypeNode(n)), f: { residue: n.getText(this.sf) } };
    }
    members(ms, close) {
        // one plain `[k: string]: V` signature is the record's 1.2 index
        const isIndex = (m) => ts.isIndexSignatureDeclaration(m) && m.parameters.length === 1 && !m.modifiers?.length && !!m.parameters[0].type && [ts.SyntaxKind.StringKeyword, ts.SyntaxKind.NumberKeyword].includes(m.parameters[0].type.kind) && ts.isIdentifier(m.parameters[0].name);
        const idxAt = ms.findIndex(isIndex);
        const idx = idxAt >= 0 && ms.filter(isIndex).length === 1 ? ms[idxAt] : undefined;
        const fields = ms.filter((m) => m !== idx).map((m) => {
            const name = m.name ? (ts.isStringLiteral(m.name) ? m.name.text : m.name.getText(this.sf)) : "";
            const uid = this.declareMember(m, name);
            // computed keys and generic or rest method signatures have no 1.1 field form: the written member is kept
            const raw = (m.name && ts.isComputedPropertyName(m.name)) || (ts.isMethodSignature(m) && (m.typeParameters || m.parameters.some((p) => p.dotDotDotToken || p.initializer)));
            if (raw)
                return { uid, ty: { ...this.tyOfType(this.checker.getTypeAtLocation(m)), f: { residue: m.getText(this.sf) } }, f: { member: m.getText(this.sf).replace(/[;,]\s*$/, "") } };
            if (ts.isPropertySignature(m))
                return { uid, ty: m.type ? this.typeNode(m.type) : { k: "dyn" }, ...(m.questionToken ? { optional: true } : {}), ...(m.modifiers?.some((x) => x.kind === ts.SyntaxKind.ReadonlyKeyword) ? { f: { readonly: true } } : {}) };
            if (ts.isMethodSignature(m)) {
                const params = m.parameters.map((p) => {
                    const u = uidOf(`${this.declUid}/mp${this.counter++}:${p.name.getText(this.sf)}`);
                    this.names[u] = p.name.getText(this.sf);
                    return { uid: u, ty: p.type ? this.typeNode(p.type) : { k: "dyn" }, optional: !!p.questionToken };
                });
                const optional = params.some((p) => p.optional) ? { optional: params.map((p) => p.optional) } : {};
                const pn = this.paramNotes(m.parameters);
                if (pn)
                    Object.assign(optional, { paramNotes: pn });
                if (m.typeParameters || m.parameters.some((p) => p.dotDotDotToken || p.initializer))
                    throw new Unlifted(m, "generic or rest method signature");
                return { uid, ty: { k: "fn", params: params.map((p) => p.ty), ret: m.type ? this.typeNode(m.type) : { k: "unit" }, row: { effects: [] }, f: { names: params.map((p) => p.uid), ...optional } }, ...(m.questionToken ? { optional: true } : {}), f: { method: true } };
            }
            return { uid, ty: { ...this.tyOfType(this.checker.getTypeAtLocation(m)), f: { residue: m.getText(this.sf) } }, f: { member: m.getText(this.sf).replace(/[;,]\s*$/, "") } };
        });
        const trivia = this.listTrivia(ms, close);
        if (!idx)
            return { k: "record", fields, ...(Object.keys(trivia).length ? { f: trivia } : {}) };
        const p = idx.parameters[0];
        const index = { key: { k: p.type.kind === ts.SyntaxKind.StringKeyword ? "str" : "num" }, value: this.typeNode(idx.type) };
        return { k: "record", fields, index, f: { ...trivia, indexAt: idxAt, indexParam: p.name.text } };
    }
    iface(st, extra) {
        const r = this.members(st.members, st.end - 1);
        return { ...r, f: { ...(r.f ?? {}), interface: true, ...extra } };
    }
    liftFile(file, sf) {
        this.sf = sf;
        this.file = file;
        const codeSet = codeLineSet(file, sf.text);
        const lineInfo = (node) => {
            const start = sf.getLineAndCharacterOfPosition(node.getStart(sf)).line;
            const end = sf.getLineAndCharacterOfPosition(node.getEnd()).line;
            let n = 0;
            for (let l = start; l <= end; l++)
                if (codeSet.has(l))
                    n++;
            return { start: start + 1, end: end + 1, lines: n };
        };
        const modUid = uidOf(`module:${file}`);
        this.modUid = modUid;
        this.codes = codeSet;
        const topGaps = [];
        const eofComments = () => {
            const last = sf.statements[sf.statements.length - 1];
            return last ? this.commentsAt(last.end, sf.end, false) : undefined;
        };
        const decls = [];
        const infos = [];
        const header = [];
        const imports = new Map();
        const exports = [];
        const topLevel = [];
        sf.statements.forEach((st, index) => {
            let lead = st.getFullText(sf).slice(0, st.getStart(sf) - st.getFullStart());
            // a comment on the previous statement's line is that statement's trail
            if (index > 0)
                lead = lead.slice(lead.indexOf("\n") + 1);
            // with comments, only a blank line before them counts; the trivia keeps the rest
            const blank = index > 0 && (/\/[/*]/.test(lead) ? /^[ \t]*\r?\n/.test(lead) : this.blankBefore(st, false));
            const trail = this.trailOf(st);
            // the top level keeps these comments: no note inside the statement takes them again
            for (const r of ts.getLeadingCommentRanges(sf.text, st.getFullStart()) ?? [])
                this.seen.add(r.pos);
            const trivia = { ...(ts.getLeadingCommentRanges(sf.text, st.getFullStart())?.length ? { trivia: lead.replace(/^[\r\n]+/, "") } : {}), ...(trail ? { trail } : {}) };
            const li = lineInfo(st);
            if (ts.isImportDeclaration(st) || ts.isExportDeclaration(st)) {
                const spec = st.moduleSpecifier && ts.isStringLiteral(st.moduleSpecifier) ? st.moduleSpecifier.text : "";
                const libs = [];
                if (spec && !spec.startsWith(".") && !project.internalPackages.some((p) => spec.startsWith(p)))
                    libs.push(spec);
                else {
                    const target = path.relative(project.root, path.resolve(path.dirname(path.join(project.root, file)), spec)).replaceAll("\\", "/");
                    const mu = uidOf(`module:${spec.startsWith(".") ? `${target}.ts` : spec}`);
                    const names = [];
                    const clause = ts.isImportDeclaration(st) ? st.importClause : undefined;
                    const nb = clause?.namedBindings;
                    if (nb && ts.isNamedImports(nb))
                        for (const el of nb.elements) {
                            const s = this.checker.getSymbolAtLocation(el.name);
                            const real = s && s.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(s) : s;
                            const d = real?.declarations?.[0];
                            const u = d ? this.declUidFor(d) : uidOf(`${spec}#${el.name.text}`);
                            this.names[u] ??= el.name.text;
                            names.push(u);
                        }
                    imports.set(mu, [...(imports.get(mu) ?? []), ...names]);
                }
                header.push({ ...li, libs, text: st.getText(sf), kind: ts.isImportDeclaration(st) ? "import" : "reexport" });
                topLevel.push({ kind: "header", index: header.length - 1, blank, ...trivia });
                return;
            }
            this.gaps = [];
            this.casts = 0;
            this.counter = 0;
            const exported = !!(ts.canHaveModifiers(st) && ts.getModifiers(st)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword));
            const before = decls.length;
            const marks = [this.gapList.length, this.units.length];
            const members = this.declaredMembers.size;
            try {
                this.liftStatement(st, decls, infos, li);
            }
            catch (e) {
                if (!(e instanceof Unlifted))
                    throw e;
                this.dropMembers(members);
                decls.length = before;
                infos.length = Math.min(infos.length, before);
                this.gapList.length = marks[0];
                this.units.length = marks[1];
                this.topGap(st, e.what, topGaps, topLevel, blank, trivia);
                return;
            }
            if (decls.length === before) {
                this.topGap(st, `top-level ${ts.SyntaxKind[st.kind]}`, topGaps, topLevel, blank, trivia);
                return;
            }
            for (let i = before; i < decls.length; i++) {
                if (exported)
                    exports.push(decls[i].uid);
                topLevel.push({ kind: "decl", uid: decls[i].uid, index: i, blank, ...(i === before ? trivia : {}) });
            }
        });
        return {
            file,
            ...(eofComments() ? { eof: eofComments() } : {}),
            topGaps,
            gapList: this.gapList,
            units: this.units,
            unitRanges: this.unitRanges,
            shared: this.shared,
            declaredMembers: [...this.declaredMembers],
            memberRefs: Object.fromEntries(this.memberRefs),
            module: { ir: "1.2.0", uid: modUid, path: file.replace(/\.ts$/, ""), dialects: {}, imports: [...imports].map(([module, names]) => ({ module, names: [...new Set(names)] })), decls },
            infos,
            header,
            names: this.names,
            exports,
            entrySpelling: this.entrySpelling,
            defaultVia: this.defaultVia,
            usedPacks: Object.fromEntries([...this.usedPacks].map(([k, v]) => [k, [...v]])),
            topLevel,
        };
    }
    liftStatement(st, decls, infos, li) {
        const push = (d, name, kind) => {
            decls.push(d);
            infos.push({ uid: d.uid, name, file: this.file, kind, ...li, gaps: [...this.gaps], casts: this.casts });
        };
        if (ts.isTypeAliasDeclaration(st) || ts.isInterfaceDeclaration(st)) {
            const u = this.declUidFor(st);
            this.declUid = u;
            this.names[u] = st.name.text;
            const ty = ts.isTypeAliasDeclaration(st) ? this.typeNode(st.type) : this.iface(st, { ...(st.heritageClauses ? { extends: st.heritageClauses.map((h) => h.getText(this.sf)) } : {}) });
            push({ kind: "type", uid: u, params: (st.typeParameters ?? []).map((t) => t.getText(this.sf)), ty: ty }, st.name.text, "type");
            return;
        }
        if (ts.isFunctionDeclaration(st)) {
            if (!st.name || !st.body)
                throw new Unlifted(st, "overload or anonymous function declaration");
            if (st.modifiers?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword || m.kind === ts.SyntaxKind.DeclareKeyword))
                throw new Unlifted(st, "default or declared function");
            const u = this.declUidFor(st);
            this.declUid = u;
            this.names[u] = st.name.text;
            const clo = this.closure(st);
            if (clo.uid)
                this.units = this.units.filter(([x]) => x !== clo.uid);
            const region = clo.regions[0];
            const async = (clo.attrs?.row).length > 0;
            const ret = st.type ? this.typeNode(st.type) : this.tyOfType(this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(st)));
            push({ kind: "fn", uid: u, params: region.params, ret, row: { effects: async ? ["cap.async"] : [] }, body: { params: [], body: region.body }, f: { ...(clo.f ?? {}), declaration: true } }, st.name.text, "fn");
            return;
        }
        if (ts.isClassDeclaration(st) && st.name) {
            const u = this.declUidFor(st);
            this.declUid = u;
            this.names[u] = st.name.text;
            push({ kind: "struct", uid: u, dialect: "struct.class", entity: "class", body: [this.classDecl(st)] }, st.name.text, "class");
            return;
        }
        if (ts.isVariableStatement(st) && st.declarationList.declarations.length === 1) {
            const d = st.declarationList.declarations[0];
            if (!ts.isIdentifier(d.name))
                throw new Unlifted(st, "top-level destructuring");
            if (st.modifiers?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword))
                throw new Unlifted(st, "ambient declaration");
            if (!(st.declarationList.flags & ts.NodeFlags.Const))
                throw new Unlifted(st, "top-level let or var");
            if (d.exclamationToken)
                throw new Unlifted(st, "definite assignment");
            const u = this.declUidFor(d);
            this.declUid = u;
            this.names[u] = d.name.text;
            this.binderUid.set(d, u);
            const init = d.initializer;
            if (init && (ts.isArrowFunction(init) || ts.isFunctionExpression(init))) {
                const clo = this.closure(init);
                if (clo.uid)
                    this.units = this.units.filter(([x]) => x !== clo.uid);
                const region = clo.regions[0];
                const async = (clo.attrs?.row).length > 0;
                const ret = init.type ? this.typeNode(init.type) : this.tyOfType(this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(init)));
                const row = { effects: async ? ["cap.async"] : [] };
                if (async)
                    this.use("cap.async.x");
                const decl = { kind: "fn", uid: u, params: region.params, ret, row, body: { params: [], body: region.body }, f: { ...(clo.f ?? {}), ...(d.type ? { declType: d.type.getText(this.sf) } : {}) } };
                push(decl, d.name.text, "fn");
                return;
            }
            const ty = d.type ? this.typeNode(d.type) : this.tyOfType(this.checker.getTypeAtLocation(d.name));
            const value = init ? this.expr(init) : this.mk("core.none");
            push({ kind: "const", uid: u, ty, value: "op" in value ? value : this.mk("core.id", { args: [value] }), ...(d.type ? { f: { typed: true } } : {}) }, d.name.text, "const");
            return;
        }
        // module side effects (container 1.2): an init declaration run once at load, in order
        if (ts.isExpressionStatement(st) || ts.isIfStatement(st) || ts.isForOfStatement(st) || ts.isForStatement(st) || ts.isWhileStatement(st) || ts.isTryStatement(st) || ts.isSwitchStatement(st) || ts.isBlock(st) || ts.isThrowStatement(st)) {
            const u = uidOf(`${this.modUid}/init:${st.getStart(this.sf)}`);
            this.declUid = u;
            const body = this.stmt(st);
            const awaits = !!ts.forEachChild(st, function seek(n) {
                if (ts.isFunctionLike(n))
                    return undefined;
                return ts.isAwaitExpression(n) || ts.isForOfStatement(n) && !!n.awaitModifier ? true : ts.forEachChild(n, seek);
            });
            push({ kind: "init", uid: u, row: { effects: awaits ? ["cap.async"] : [] }, body: { params: [], body } }, "init", "init");
        }
    }
    // ---------- classes (struct.class, cap.obj) ----------
    /** The member being lifted and its self binder: `this` is a ref to it. */
    selfStack = [];
    /** A repository class member a name resolves to: its uid, and whether it is a method. */
    classMember(name) {
        const sym = this.resolved(name);
        const d = sym?.declarations?.[0];
        if (!d || !originOf(d).startsWith("repo:"))
            return null;
        const own = (ts.isPropertyDeclaration(d) || ts.isMethodDeclaration(d) || ts.isGetAccessorDeclaration(d) || ts.isSetAccessorDeclaration(d)) && ts.isClassDeclaration(d.parent);
        const prop = ts.isParameter(d) && !!d.modifiers?.length && ts.isConstructorDeclaration(d.parent);
        if (!own && !prop)
            return null;
        return { uid: this.memberRef(sym, name.text), method: ts.isMethodDeclaration(d) };
    }
    selfRef(n) {
        const top = this.selfStack[this.selfStack.length - 1];
        let p = n.parent;
        while (p && !(ts.isFunctionLike(p) && !ts.isArrowFunction(p)) && !ts.isClassLike(p) && !ts.isPropertyDeclaration(p))
            p = p.parent;
        if (!top || p !== top.node)
            throw new Unlifted(n, "this outside a class member");
        return { ref: top.uid };
    }
    expr1(n) {
        if (n.kind === ts.SyntaxKind.ThisKeyword)
            return this.selfRef(n);
        return super.expr1(n);
    }
    access(n) {
        const m = this.classMember(n.name);
        if (m && n.expression.kind !== ts.SyntaxKind.SuperKeyword) {
            if (m.method)
                throw new Unlifted(n, "method used as a value");
            return this.mk("cap.obj.get", { args: [this.expr(n.expression)], attrs: { member: m.uid, ...(optOf(n) ?? {}) } });
        }
        return super.access(n);
    }
    call(n) {
        const callee = n.expression;
        const spread = n.arguments.some(ts.isSpreadElement);
        if (callee.kind === ts.SyntaxKind.SuperKeyword) {
            const top = this.selfStack[this.selfStack.length - 1];
            if (spread || !top || !ts.isConstructorDeclaration(top.node))
                throw new Unlifted(n, "super call");
            return this.mk("cap.obj.super", { args: [this.selfRef(n), ...n.arguments.map((a) => this.expr(a))], attrs: { member: this.superCtor(top.cls) }, f: { ctor: true } });
        }
        if (ts.isPropertyAccessExpression(callee)) {
            const m = this.classMember(callee.name);
            if (m?.method) {
                if (spread || n.questionDotToken)
                    throw new Unlifted(n, "method call shape");
                const sup = callee.expression.kind === ts.SyntaxKind.SuperKeyword;
                const recv = sup ? this.selfRef(callee.expression) : this.expr(callee.expression);
                const opt = callee.questionDotToken ? { opt: "head" } : callee.flags & ts.NodeFlags.OptionalChain ? { opt: "link" } : {};
                const f = { ...this.typeArgs(n), ...this.chainLead(callee) };
                return this.mk(sup ? "cap.obj.super" : "cap.obj.invoke", { args: [recv, ...n.arguments.map((a) => this.expr(a))], attrs: { member: m.uid, ...(sup ? {} : opt) }, ...(Object.keys(f).length ? { f } : {}) });
            }
        }
        return super.call(n);
    }
    /** The superclass constructor a `super(...)` runs. */
    superCtor(cls) {
        const h = cls.heritageClauses?.find((c) => c.token === ts.SyntaxKind.ExtendsKeyword)?.types[0];
        const sym = h && this.resolved(h.expression);
        const d = sym?.valueDeclaration ?? sym?.declarations?.[0];
        if (!d || !originOf(d).startsWith("repo:"))
            return uidOf("builtin:error#constructor");
        const ctor = ts.isClassDeclaration(d) ? d.members.find(ts.isConstructorDeclaration) : undefined;
        return ctor ? this.memberUidOf(ctor) : this.declUidFor(d);
    }
    newExpr(n) {
        const sym = this.resolved(n.expression);
        const d = sym?.valueDeclaration ?? sym?.declarations?.[0];
        if (d && ts.isClassDeclaration(d) && originOf(d).startsWith("repo:") && ts.isIdentifier(n.expression) && !n.arguments?.some(ts.isSpreadElement)) {
            const u = this.declUidFor(d);
            this.names[u] ??= n.expression.text;
            const f = { ...this.typeArgs(n), ...(n.arguments ? {} : { noParens: true }), ...(this.names[u] !== n.expression.text ? { name: n.expression.text } : {}) };
            return this.mk("cap.obj.new", { args: (n.arguments ?? []).map((a) => this.expr(a)), attrs: { class: u }, ...(Object.keys(f).length ? { f } : {}) });
        }
        return super.newExpr(n);
    }
    place(t, n) {
        if (ts.isPropertyAccessExpression(t) && !t.questionDotToken) {
            const m = this.classMember(t.name);
            if (m && !m.method) {
                const obj = this.expr(t.expression);
                const read = () => {
                    if (t.expression.kind !== ts.SyntaxKind.ThisKeyword && !ts.isIdentifier(t.expression))
                        throw new Unlifted(n, "compound assignment to an impure target");
                    return this.expr(t);
                };
                return { read, write: (v, f) => this.mk("cap.obj.set", { args: [obj, v], attrs: { member: m.uid }, ...(f ? { f } : {}) }) };
            }
            // a member of the built-in error base (`this.name = ...`)
            const sym = this.resolved(t.name);
            const d = sym?.declarations?.[0];
            if (t.expression.kind === ts.SyntaxKind.ThisKeyword && d && isHost(originOf(d)) && ts.isInterfaceDeclaration(d.parent) && d.parent.name.text === "Error") {
                const obj = this.expr(t.expression);
                const member = this.memberRef(sym, t.name.text);
                return { read: () => this.expr(t), write: (v, f) => this.mk("cap.obj.set", { args: [obj, v], attrs: { member }, ...(f ? { f } : {}) }) };
            }
        }
        return super.place(t, n);
    }
    /** A class: a struct.class declaration whose `ty` declares its fields. */
    classDecl(st) {
        const K = ts.SyntaxKind;
        if (!st.name)
            throw new Unlifted(st, "anonymous class");
        if (ts.getDecorators(st)?.length || st.modifiers?.some((m) => m.kind === K.DefaultKeyword || m.kind === K.DeclareKeyword))
            throw new Unlifted(st, "decorated, default or declared class");
        const u = this.declUidFor(st);
        const attrs = {};
        const f = {};
        const ext = st.heritageClauses?.find((c) => c.token === K.ExtendsKeyword)?.types[0];
        if (ext) {
            const sym = ts.isIdentifier(ext.expression) ? this.resolved(ext.expression) : undefined;
            const d = sym?.valueDeclaration ?? sym?.declarations?.[0];
            if (d && originOf(d).startsWith("repo:") && ts.isClassDeclaration(d))
                attrs.extends = this.declUidFor(d);
            else if (d && isHost(originOf(d)) && sym.getName() === "Error")
                attrs.extends = "error";
            else
                throw new Unlifted(st, "class extending a library class");
        }
        if (st.heritageClauses)
            f.heritage = st.heritageClauses.map((h) => h.getText(this.sf));
        if (st.modifiers?.some((m) => m.kind === K.AbstractKeyword))
            attrs.abstract = true;
        if (st.typeParameters)
            f.typeParams = st.typeParameters.map((t) => t.getText(this.sf));
        const fields = [];
        const body = [];
        const late = [];
        const selfTy = { k: "named", ref: u };
        const mods = (m) => (ts.canHaveModifiers(m) ? (ts.getModifiers(m) ?? []).map((x) => x.getText(this.sf)) : []);
        const flags = (m) => {
            const ks = ts.canHaveModifiers(m) ? (ts.getModifiers(m) ?? []).map((x) => x.kind) : [];
            return { ...(ks.includes(K.StaticKeyword) ? { static: true } : {}), ...(ks.includes(K.PrivateKeyword) || (m.name && ts.isPrivateIdentifier(m.name)) ? { private: true } : {}) };
        };
        const nameOf = (m) => {
            if (!m.name || !(ts.isIdentifier(m.name) || ts.isPrivateIdentifier(m.name)))
                throw new Unlifted(m, "computed class member name");
            return m.name.text;
        };
        // a ctor or method region: self first, then the written parameters
        const member = (m) => {
            if (!m.body)
                throw new Unlifted(m, "class member without a body");
            if (ts.getDecorators(m)?.length)
                throw new Unlifted(m, "decorated class member");
            const self = uidOf(`${u}/${this.counter++}:this`);
            this.names[self] = "this";
            this.selfStack.push({ uid: self, node: m, cls: st });
            try {
                const clo = this.closure(m);
                if (clo.uid)
                    this.units = this.units.filter(([x]) => x !== clo.uid);
                const r = clo.regions[0];
                return { region: { params: [{ uid: self, ty: selfTy }, ...r.params], body: r.body }, f: clo.f ?? {}, async: (clo.attrs?.row ?? []).length > 0 };
            }
            finally {
                this.selfStack.pop();
            }
        };
        const asUnit = (op, uid, n) => {
            op.uid = uid;
            this.units.push([uid, this.linesOf(n)]);
            this.unitRanges[uid] = [n.getStart(this.sf), n.getEnd()];
            return op;
        };
        for (const m of st.members) {
            const fm = { ...(mods(m).length ? { mods: mods(m) } : {}) };
            if (ts.isPropertyDeclaration(m)) {
                if (ts.getDecorators(m)?.length)
                    throw new Unlifted(m, "decorated class member");
                const name = nameOf(m);
                const fu = this.declareMember(m, name);
                fields.push({ uid: fu, ty: m.type ? this.typeNode(m.type) : this.tyOfType(this.checker.getTypeAtLocation(m)), ...(m.questionToken ? { optional: true } : {}) });
                const init = m.initializer ? [this.expr(m.initializer)] : [];
                const ff = { ...fm, ...(m.type ? { typed: true } : {}), ...(m.questionToken ? { q: "?" } : m.exclamationToken ? { q: "!" } : {}) };
                body.push(this.mk("struct.class.field", { args: init, attrs: { field: fu, ...flags(m) }, ...(Object.keys(ff).length ? { f: ff } : {}) }));
                continue;
            }
            if (ts.isConstructorDeclaration(m)) {
                const props = [];
                this.paramProps = props;
                let r;
                try {
                    r = member(m);
                }
                finally {
                    this.paramProps = null;
                }
                // a parameter property is a field, written by the constructor after any super call
                const sets = [];
                for (const p of props) {
                    const name = p.name.text;
                    const fu = this.declareMember(p, name);
                    fields.push({ uid: fu, ty: p.type ? this.typeNode(p.type) : this.tyOfType(this.checker.getTypeAtLocation(p)) });
                    late.push(this.mk("struct.class.field", { attrs: { field: fu, ...(p.modifiers.some((x) => x.kind === K.PrivateKeyword) ? { private: true } : {}) }, f: { fromParam: true } }));
                    sets.push(this.mk("cap.obj.set", { args: [{ ref: r.region.params[0].uid }, { ref: this.binderUid.get(p) }], attrs: { member: fu }, f: { implicit: true } }));
                }
                if (sets.length) {
                    const b = r.region.body;
                    const first = b[0];
                    const at = first && first.op === "cap.obj.super" && first.f?.ctor ? 1 : 0;
                    b.splice(at, 0, ...sets);
                }
                body.push(asUnit(this.mk("struct.class.ctor", { regions: [r.region], f: { ...r.f, ...fm } }), this.memberUidOf(m), m));
                this.names[this.memberUidOf(m)] = "constructor";
                continue;
            }
            if (ts.isMethodDeclaration(m) || ts.isGetAccessorDeclaration(m) || ts.isSetAccessorDeclaration(m)) {
                const name = nameOf(m);
                if (ts.isMethodDeclaration(m) && m.questionToken)
                    throw new Unlifted(m, "optional method");
                const mu = this.declareMember(m, name);
                const r = member(m);
                const kind = ts.isGetAccessorDeclaration(m) ? { kind: "getter" } : ts.isSetAccessorDeclaration(m) ? { kind: "setter" } : {};
                body.push(asUnit(this.mk("struct.class.method", { regions: [r.region], attrs: { ...flags(m), ...kind }, f: { ...r.f, ...fm } }), mu, m));
                continue;
            }
            throw new Unlifted(m, `class member ${K[m.kind]}`);
        }
        const notes = this.listTrivia(st.members, st.end - 1);
        if (Object.keys(notes).length)
            f.notes = notes;
        return this.mk("struct.class.class", { attrs, ty: { k: "record", fields }, regions: [{ params: [], body: [...body, ...late] }], ...(Object.keys(f).length ? { f } : {}) });
    }
    topGap(st, what, topGaps, topLevel, blank, trivia) {
        const sf = this.sf;
        const start = sf.getLineAndCharacterOfPosition(st.getStart(sf)).line + 1;
        const end = sf.getLineAndCharacterOfPosition(st.getEnd()).line + 1;
        const uid = uidOf(`${this.modUid}/gap:${st.getStart(sf)}:${st.getEnd()}`);
        topGaps.push({ uid, construct: what, start, end, lines: this.linesOf(st), text: st.getText(sf), top: true });
        topLevel.push({ kind: "gap", uid, index: topGaps.length - 1, blank, ...trivia });
    }
}
/** Whether type text holds a comment (outside string literals). */
function hasComment(t) {
    return /\/\/|\/\*/.test(t.replace(/"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'/g, '""'));
}
