// Binding packs as data (Exegra docs/spec-ir.md 9.3): the loaded entries (bindings.js) with their
// `means`, plus a generated entry without `means` for every other library symbol the lift meets.
import { createHash } from "node:crypto";
import { HOST, PACKAGE_OF, PACKAGES, PRELOADED, packOf } from "./bindings.js";
import { standardRegistry } from "./catalogue.js";
const generated = new Map(); // key -> entry
const origins = new Map(); // pack -> package name
/** Forget the generated entries (a new run), keeping those the loaded packs already name. */
export function resetGenerated() {
    generated.clear();
    origins.clear();
    for (const [symbol, { pack, op }] of PRELOADED) {
        generated.set(symbol, { pack, op, generated: true });
        origins.set(pack, symbol.slice(0, symbol.indexOf("|")));
    }
}
const kebab = (s) => {
    const k = s.replace(/([a-z0-9])([A-Z])/g, "$1-$2").replace(/[^A-Za-z0-9]+/g, "-").toLowerCase().replace(/^-+|-+$/g, "");
    return /^[a-z]/.test(k) ? k : `x-${k || "value"}`;
};
/** A generated, unbacked entry for a library symbol no hand-written entry covers. */
export function generatedEntry(origin, key) {
    const full = `${origin}|${key}`;
    const hit = generated.get(full);
    if (hit)
        return hit;
    const pack = packOf(origin);
    origins.set(pack, origin);
    let op = kebab(key);
    const taken = [...generated.values(), ...Object.values(HOST), ...Object.values(PACKAGES)].some((x) => x.pack === pack && x.op === op);
    if (taken)
        op = `${op}-${createHash("sha256").update(full).digest("hex").slice(0, 6)}`;
    const e = { pack, op, generated: true };
    generated.set(full, e);
    return e;
}
/** The packs, as data. `strict` drops `means` whose op is outside the published 1.1 catalogue. */
export function packs(meantOps = standardRegistry()) {
    const byPack = new Map();
    const add = (symbol, e) => {
        const m = byPack.get(e.pack) ?? new Map();
        byPack.set(e.pack, m);
        if (m.has(e.op))
            return;
        const d = e.means ? e.means.slice(0, e.means.lastIndexOf(".")) : "";
        const sig = e.means ? meantOps.get(d)?.ops?.get(e.means.slice(d.length + 1)) : undefined;
        const used = new Set([...(e.region !== undefined ? [e.region] : []), ...Object.values(e.attrs ?? {}).flat(), ...(e.drop ?? [])]);
        const args = e.args ?? Array.from({ length: sig?.min ?? 0 }, (_, i) => i).filter((i) => !used.has(i));
        const means = sig ? { op: e.means, fidelity: e.fidelity ?? "exact", ...(e.domain ? { domain: e.domain } : {}), args } : undefined;
        m.set(e.op, { sig: `${e.op}/0+ {*} @*`, symbol: symbol, ...(means ? { means } : {}) });
    };
    for (const [k, e] of Object.entries(HOST))
        add(k, e);
    for (const [k, e] of Object.entries(PACKAGES))
        add(k, e);
    for (const [k, e] of generated)
        add(k, e);
    return [...byPack].map(([pack, entries]) => ({
        pack,
        version: "1.1.0",
        plugin: "ts",
        package: PACKAGE_OF[pack] ?? { name: origins.get(pack) ?? pack.slice(7), range: "*" },
        entries: [...entries.values()],
    }));
}
/** How many generated entries exist: packs change when this does. */
export const generatedCount = () => generated.size;
export const PACK_VERSION = "1.1.0";
