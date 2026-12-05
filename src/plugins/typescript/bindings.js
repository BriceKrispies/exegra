// Binding entries, loaded from binding packs held as data (docs/plugins/typescript.md, "Binding packs").
// A pack maps library symbols to entries: the op inside the pack and, where one is written, the `means`
// it lifts to. Every other library symbol gets a generated entry without `means` (packs.js).
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript5";

/** The packs the plugin ships: ECMAScript, web and runtime built-ins, and public libraries. */
export const DEFAULT_PACKS_DIR = path.join(path.dirname(fileURLToPath(import.meta.url)), "packs");

/** Host runtime symbols (ECMAScript, web platform, Node and Bun globals), keyed by qualified name. */
export const HOST = {};
/** Third-party package symbols, keyed by `${package}|${qualified name}`. */
export const PACKAGES = {};
/** Qualified names the checker reports differently from a pack's spelling of the same entry. */
export const ALIASES = {};
/** Package origins whose symbols are host runtime symbols (keyed without a package prefix). */
export const HOST_ORIGINS = [];
/** Pack -> the library its entries were written for, for packs that name one. */
export const PACKAGE_OF = {};
/** Generated entries a project's packs already name (`ext["ts:generated"]`): symbol -> {pack, op}. */
export const PRELOADED = new Map();
/** Opaque ops the lift may emit, [dialect, signature]; a plugin document replaces them. */
export const OPAQUE = [
    ["cap.persist.rel", "raw-fragment/0+ @parts:any : dyn"],
    ["cap.persist.rel", "raw-join/1-2 : dyn"],
];
const DEFAULT_OPAQUE = OPAQUE.map((o) => [...o]);
const ORIGIN_PACK = []; // [origin or prefix, pack]

const GUARDS = {
    "string-arg": (i) => (args, c) => !!args[i] && !!(c.getTypeAtLocation(args[i]).flags & ts.TypeFlags.StringLike),
    "regex-arg": (i) => (args) => args[i]?.kind === ts.SyntaxKind.RegularExpressionLiteral,
    "literal-arg": ([i, v]) => (args) => !!args[i] && args[i].text === v && args[i].kind === ts.SyntaxKind.StringLiteral,
    "only-string-arg": (i) => (args, c) => args.length === 1 && GUARDS["string-arg"](i)(args, c),
};

/** A domain guard from its data form: `{"string-arg": 0}`, or `{kind, arg?, value?, count?, of?}`. */
export function guardOf(spec) {
    if (typeof spec.kind === "string") {
        if (spec.kind === "arg-count") return (args) => args.length === spec.count;
        if (spec.kind === "all") {
            const fs_ = spec.of.map(guardOf);
            return (args, c) => fs_.every((g) => g(args, c));
        }
        const make = GUARDS[spec.kind];
        if (!make) throw new Error(`unknown binding guard ${JSON.stringify(spec)}`);
        return make(spec.kind === "literal-arg" ? [spec.arg, spec.value] : spec.arg);
    }
    const [kind, arg] = Object.entries(spec)[0] ?? [];
    const make = GUARDS[kind];
    if (!make) throw new Error(`unknown binding guard ${JSON.stringify(spec)}`);
    return make(arg);
}

/** The pack files of the directories, each directory's files in name order; later directories win. */
export function packFiles(dirs) {
    const out = [];
    for (const d of dirs) {
        if (!d || !fs.existsSync(d)) continue;
        for (const f of fs.readdirSync(d).filter((x) => x.endsWith(".json")).sort()) out.push(path.join(d, f));
    }
    return out;
}

const isPluginDoc = (d) => d && d.plugin === "ts" && typeof d.pack !== "string";
const isRegistryPack = (d) => d && typeof d.pack === "string" && Array.isArray(d.entries);

/**
 * Replace the loaded entries with those of the pack documents, in order. Two forms are read: the plugin's
 * source form (`entries` keyed by symbol), and Exegra binding pack documents whose `ext["ts:bindings"]` hold
 * the entries (`[{symbol, op, ...}]`) and `ext["ts:generated"]` the generated entries already named. A plugin
 * document (`{plugin: "ts", aliases, opaque}`) marks a complete set: the entries, aliases and opaque ops before
 * it are dropped, and only the origin routing of earlier packs is kept. `loadPackDirs` applies a directory's plugin document first.
 */
export function loadPacks(docs) {
    for (const t of [HOST, PACKAGES, ALIASES, PACKAGE_OF]) for (const k of Object.keys(t)) delete t[k];
    HOST_ORIGINS.length = 0;
    ORIGIN_PACK.length = 0;
    PRELOADED.clear();
    OPAQUE.splice(0, OPAQUE.length, ...DEFAULT_OPAQUE.map((o) => [...o]));
    for (const doc of docs) {
        if (isPluginDoc(doc)) {
            for (const t of [HOST, PACKAGES, ALIASES]) for (const k of Object.keys(t)) delete t[k];
            PRELOADED.clear();
            Object.assign(ALIASES, doc.aliases ?? {});
            OPAQUE.splice(0, OPAQUE.length, ...(doc.opaque ?? []));
            continue;
        }
        if (isRegistryPack(doc)) {
            for (const { symbol, guard, ...rest } of doc.ext?.["ts:bindings"] ?? [])
                (symbol.includes("|") ? PACKAGES : HOST)[symbol] = { pack: doc.pack, ...rest, ...(guard ? { guard: guardOf(guard) } : {}) };
            for (const { symbol, op } of doc.ext?.["ts:generated"] ?? []) PRELOADED.set(symbol, { pack: doc.pack, op });
            continue;
        }
        if (!doc || typeof doc.pack !== "string" || typeof doc.entries !== "object") continue;
        const table = doc.host ? HOST : PACKAGES;
        if (doc.host) HOST_ORIGINS.push(...(doc.origins ?? []));
        for (const o of doc.origins ?? []) ORIGIN_PACK.push([o, doc.pack]);
        if (doc.package) PACKAGE_OF[doc.pack] = doc.package;
        Object.assign(ALIASES, doc.aliases ?? {});
        for (const [key, raw] of Object.entries(doc.entries)) {
            const { guard, ...rest } = raw;
            table[key] = { pack: doc.pack, ...rest, ...(guard ? { guard: guardOf(guard) } : {}) };
        }
    }
}

/** Load the default packs, then the packs of `dirs`. */
export function loadPackDirs(dirs = []) {
    // a directory's plugin document applies before its packs, whatever the file names
    const docs = [DEFAULT_PACKS_DIR, ...dirs].flatMap((d) => {
        const ds = packFiles([d]).map((f) => JSON.parse(fs.readFileSync(f, "utf8")));
        return [...ds.filter(isPluginDoc), ...ds.filter((x) => !isPluginDoc(x))];
    });
    loadPacks(docs);
}

/** The pack a library origin's generated entries go to. */
export function packOf(origin) {
    if (origin.startsWith("ts-lib:"))
        return /lib\.(dom|webworker)/.test(origin) ? "lib.ts.web" : "lib.ts.es";
    for (const [o, pack] of ORIGIN_PACK)
        if (o.endsWith("/") ? origin.startsWith(o) : origin === o)
            return pack;
    const slug = origin.replace(/^@/, "").replace(/[^a-z0-9]+/gi, "-").toLowerCase().replace(/^-|-$/g, "");
    return `lib.ts.${slug}`;
}

loadPackDirs();
