// Sparse sidecars: compress a full spelling sidecar to what deviates from the profile (module-level
// overrides first, then sites), and expand it back to the full forms the lowerer reads.
import { DEAD_KEYS, decode, derivedParamUid, encode, ENTRY_KEYS, FIXPOINT_KEYS, FORMATTER_KEYS, featuresOf, groupOf, indexRules, lowerNorm, Miner, predict, printed, sites, vacuous, } from "./profile.js";
const SKIP = new Set([...DEAD_KEYS, ...FORMATTER_KEYS, ...FIXPOINT_KEYS, "names"]);
const same = (k, s, a, b) => JSON.stringify(lowerNorm(k, s, a)) === JSON.stringify(lowerNorm(k, s, b));
/** Top-level sites: one per statement, with the kinds either side of it as context. */
export function topSites(top, decls) {
    const kind = (t) => (!t ? "start" : t.kind === "header" ? "import" : (decls.find((d) => d.uid === t.uid)?.kind ?? "gap"));
    return top.map((t, i) => ({ path: `top/${i}`, node: t, cls: "top", role: `${kind(top[i - 1])}|${kind(t)}`, inAsync: false }));
}
/** A binding op's call-shape spelling, and the forms left once it is taken out. */
function splitBinding(s, f, entry, via0) {
    const via = f.via ?? via0[s.cls];
    if (!via || !s.node.op)
        return { via: undefined, spell: {}, rest: f };
    const full = { ...(entry[via] ?? {}), ...f };
    const spell = {};
    for (const k of ENTRY_KEYS)
        if (full[k] !== undefined && full[k] !== null)
            spell[k] = full[k];
    const rest = {};
    for (const [k, v] of Object.entries(f))
        if (!ENTRY_KEYS.includes(k) && k !== "via" && k !== "chain")
            rest[k] = v;
    if (full.shape === "schema" && full.chain)
        rest.chain = true;
    return { via, spell, rest };
}
const entryDevs = (spell, base) => ENTRY_KEYS.filter((k) => JSON.stringify(spell[k] ?? null) !== JSON.stringify(base?.[k] ?? null));
const rulesByClass = (rules) => {
    const m = new Map();
    for (const r of rules)
        m.set(r.cls, [...(m.get(r.cls) ?? []), r]);
    return m;
};
export function mine(mods) {
    const m = new Miner();
    const keysOf = new Map();
    for (const r of mods)
        for (const s of sites(r.module))
            for (const k of Object.keys(splitBinding(s, s.node.f ?? {}, r.entrySpelling, r.defaultVia).rest))
                if (!SKIP.has(k))
                    keysOf.set(s.cls, (keysOf.get(s.cls) ?? new Set()).add(k));
    for (const r of mods) {
        const ss = sites(r.module);
        const byPath = new Map(ss.map((s) => [s.path, s.node]));
        const c = { names: r.names, exports: new Set(r.exports ?? []), fx: (s) => s.node.f ?? {}, fp: (p) => byPath.get(p)?.f ?? {} };
        for (const s of ss) {
            if (!printed(s, c))
                continue;
            const { via, spell, rest } = splitBinding(s, s.node.f ?? {}, r.entrySpelling, r.defaultVia);
            if (via) {
                const vm = m.via.get(s.cls) ?? new Map();
                m.via.set(s.cls, vm.set(via, (vm.get(via) ?? 0) + 1));
                const em = m.entry.get(via) ?? new Map();
                m.entry.set(via, em);
                for (const k of ENTRY_KEYS) {
                    const km = em.get(k) ?? new Map();
                    const v = JSON.stringify(spell[k] ?? null);
                    em.set(k, km.set(v, (km.get(v) ?? 0) + 1));
                }
            }
            for (const k of keysOf.get(s.cls) ?? [])
                if (!vacuous(k, s, c))
                    m.add(s.cls, k, featuresOf(k, s, c), encode(k, s, c, rest[k]));
        }
        for (const s of topSites(r.topLevel, r.module.decls))
            m.add("top", "topBlank", [s.role], encode("topBlank", s, c, s.node.blank));
    }
    const top = (vm) => [...vm].sort((a, b) => b[1] - a[1])[0][0];
    const defaultVia = Object.fromEntries([...m.via].map(([op, vm]) => [op, top(vm)]));
    const entrySpelling = {};
    for (const [via, em] of m.entry) {
        const e = {};
        for (const [k, km] of em) {
            const v = JSON.parse(top(km));
            if (v !== null)
                e[k] = v;
        }
        entrySpelling[via] = e;
    }
    return { rules: m.rules(), entrySpelling, defaultVia };
}
export function compress(stored, full, p) {
    const names = { ...full.names };
    const c = { names, exports: new Set(full.exports), fx: (s) => (s.cls === "top" ? {} : (full.forms[s.path] ?? {})), fp: (p) => full.forms[p] ?? {} };
    const idx = indexRules(p);
    const byCls = rulesByClass(p.rules);
    const all = sites(stored);
    const live = all.filter((s) => printed(s, c));
    const parts = new Map(live.map((s) => [s.path, splitBinding(s, full.forms[s.path] ?? {}, full.entrySpelling, full.defaultVia)]));
    // every key a class carries anywhere in the module is weighed at every site of that class
    const classKeys = new Map();
    for (const s of live) {
        const ks = classKeys.get(s.cls) ?? new Set((byCls.get(s.cls) ?? []).map((r) => r.key));
        for (const k of Object.keys(parts.get(s.path).rest))
            ks.add(k);
        classKeys.set(s.cls, ks);
    }
    const keysAt = (s) => new Set([...classKeys.get(s.cls)].filter((k) => !SKIP.has(k)));
    const tops = topSites(full.topLevel, stored.decls);
    // module-level rule overrides: one fact each, kept where they save more than they cost
    const groups = new Map();
    for (const s of live)
        for (const k of keysAt(s)) {
            const g = groupOf(k, s, c);
            groups.set(g, [...(groups.get(g) ?? []), { s, k, actual: parts.get(s.path).rest[k] }]);
        }
    tops.forEach((s) => {
        const g = groupOf("topBlank", s, c);
        groups.set(g, [...(groups.get(g) ?? []), { s, k: "topBlank", actual: s.node.blank }]);
    });
    const rules = {};
    for (const [g, xs] of groups) {
        const miss = (v) => xs.filter((x) => !same(x.k, x.s, decode(x.k, x.s, c, v(x), x.actual), x.actual)).length;
        const base = miss((x) => predict(idx, x.k, x.s, c));
        if (base < 2)
            continue;
        const votes = new Map();
        for (const x of xs)
            if (!vacuous(x.k, x.s, c))
                votes.set(encode(x.k, x.s, c, x.actual), (votes.get(encode(x.k, x.s, c, x.actual)) ?? 0) + 1);
        const best = [...votes].sort((a, b) => b[1] - a[1])[0]?.[0];
        if (best !== undefined && 1 + miss(() => best) < base)
            rules[g] = best;
    }
    // module-level binding entries: which entry an op uses here, and spellings the profile lacks
    const via = {};
    const entries = {};
    const spellOf = (v) => p.entrySpelling[v] ?? entries[v];
    const bindingSites = live.filter((s) => parts.get(s.path).via);
    const siteCost = (s, baseVia) => {
        const { via: v, spell } = parts.get(s.path);
        const a = entryDevs(spell, spellOf(baseVia)).length;
        if (!a || v === baseVia)
            return { cost: a, useVia: false };
        const b = 1 + entryDevs(spell, spellOf(v)).length;
        return b < a ? { cost: b, useVia: true } : { cost: a, useVia: false };
    };
    for (const s of bindingSites) {
        const v = parts.get(s.path).via;
        if (!p.entrySpelling[v])
            entries[v] = full.entrySpelling[v] ?? {};
    }
    for (const op of new Set(bindingSites.map((s) => s.cls))) {
        const xs = bindingSites.filter((s) => s.cls === op);
        const def = p.defaultVia[op];
        const cost = (b) => (b ? xs.reduce((n, s) => n + siteCost(s, b).cost, 0) : xs.length * ENTRY_KEYS.length);
        let best = def;
        let bestCost = cost(def);
        for (const v of new Set(xs.map((s) => parts.get(s.path).via)))
            if (v !== def && 1 + cost(v) < bestCost)
                (best = v), (bestCost = 1 + cost(v));
        if (best && best !== def)
            via[op] = best;
    }
    const forms = {};
    const placed = new Set(all.map((s) => s.path));
    const usedEntries = new Set();
    for (const s of live) {
        const { via: v, spell, rest } = parts.get(s.path);
        const out = {};
        if (v) {
            const baseVia = via[s.cls] ?? p.defaultVia[s.cls] ?? v;
            const { useVia } = siteCost(s, baseVia);
            const eff = useVia ? v : baseVia;
            if (useVia)
                out.via = v;
            usedEntries.add(eff);
            for (const k of entryDevs(spell, spellOf(eff)))
                out[k] = spell[k] ?? null;
        }
        for (const k of keysAt(s)) {
            const pred = predict(idx, k, s, c, rules);
            if (!same(k, s, decode(k, s, c, pred, rest[k]), rest[k]))
                out[k] = rest[k] ?? null;
        }
        if (Object.keys(out).length)
            forms[s.path] = out;
    }
    for (const v of Object.keys(entries))
        if (!usedEntries.has(v))
            delete entries[v];
    for (const s of all) {
        const f = full.forms[s.path] ?? {};
        if (s.cls === "ty:fn" && Array.isArray(f.names))
            f.names.forEach((u, i) => {
                const d = derivedParamUid(s.path, i);
                if (u in names)
                    names[d] = names[u];
                if (u !== d)
                    delete names[u];
            });
    }
    for (const [path, f] of Object.entries(full.forms))
        if (!placed.has(path))
            forms[path] = f; // no site: kept whole
    const topLevel = full.topLevel.map((t, i) => {
        const { blank, ...rest } = t;
        const pred = predict(idx, "topBlank", tops[i], c, rules);
        return same("topBlank", tops[i], decode("topBlank", tops[i], c, pred), blank) ? rest : { ...rest, blank };
    });
    return { names, exports: full.exports, module: { rules, via, entries }, forms, header: full.header, topLevel };
}
export function expand(stored, sp, p) {
    const forms = {};
    const c = { names: sp.names, exports: new Set(sp.exports), fx: (s) => (s.cls === "top" ? {} : (forms[s.path] ?? sp.forms[s.path] ?? {})), fp: (p) => forms[p] ?? sp.forms[p] ?? {} };
    const idx = indexRules(p);
    const byCls = rulesByClass(p.rules);
    const all = sites(stored);
    const modKeys = new Map();
    for (const g of Object.keys(sp.module.rules)) {
        const [cls, key] = g.split("\t");
        modKeys.set(cls, (modKeys.get(cls) ?? new Set()).add(key));
    }
    for (const s of all) {
        if (!printed(s, c))
            continue;
        const dev = (sp.forms[s.path] ?? {});
        const f = {};
        for (const key of new Set([...(byCls.get(s.cls) ?? []).map((r) => r.key), ...(modKeys.get(s.cls) ?? [])])) {
            const v = decode(key, s, c, predict(idx, key, s, c, sp.module.rules));
            if (v !== undefined)
                f[key] = v;
        }
        for (const [k, v] of Object.entries(dev)) {
            if (v === null && !ENTRY_KEYS.includes(k))
                delete f[k];
            else
                f[k] = v;
        }
        // a record with blank lines between members is laid out expanded
        if ((s.cls === "core.record" || s.cls === "core.record-extend") && Array.isArray(f.blanks) && f.blanks.length && f.expanded !== null)
            f.expanded = true;
        if (f.expanded === null)
            delete f.expanded;
        if (s.cls === "ty:fn")
            f.names = s.node.params.map((_, i) => derivedParamUid(s.path, i));
        if (Object.keys(f).length)
            forms[s.path] = f;
    }
    const placed = new Set(all.map((s) => s.path));
    for (const [path, f] of Object.entries(sp.forms))
        if (!placed.has(path))
            forms[path] = f;
    const tops = topSites(sp.topLevel, stored.decls);
    const topLevel = sp.topLevel.map((t, i) => ({ ...t, blank: t.blank ?? !!decode("topBlank", tops[i], c, predict(idx, "topBlank", tops[i], c, sp.module.rules)) }));
    return { names: sp.names, exports: sp.exports, forms, entrySpelling: { ...p.entrySpelling, ...sp.module.entries }, defaultVia: { ...p.defaultVia, ...sp.module.via }, header: sp.header, topLevel };
}
/** One fact per stored key; top-level blank deviations, trivia and module overrides added. */
export function countFacts(forms, topLevel, sparse, module) {
    const by = new Map();
    const add = (k, n = 1) => by.set(k, (by.get(k) ?? 0) + n);
    for (const f of Object.values(forms))
        for (const k of Object.keys(f))
            add(k);
    for (const t of topLevel) {
        if (sparse ? t.blank !== undefined : t.blank)
            add("topBlank");
        if (t.trivia)
            add("trivia");
    }
    if (module) {
        for (const g of Object.keys(module.rules))
            add(`module:${g.split("\t")[1]}`);
        if (Object.keys(module.via).length)
            add("module:via", Object.keys(module.via).length);
        if (Object.keys(module.entries).length)
            add("module:entry", Object.keys(module.entries).length);
    }
    return by;
}
