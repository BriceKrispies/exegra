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
const ORIGIN_PACK = []; // [origin or prefix, pack]

const GUARDS = {
    "string-arg": (i) => (args, c) => !!args[i] && !!(c.getTypeAtLocation(args[i]).flags & ts.TypeFlags.StringLike),
    "regex-arg": (i) => (args) => args[i]?.kind === ts.SyntaxKind.RegularExpressionLiteral,
    "literal-arg": ([i, v]) => (args) => !!args[i] && args[i].text === v && args[i].kind === ts.SyntaxKind.StringLiteral,
    "only-string-arg": (i) => (args, c) => args.length === 1 && GUARDS["string-arg"](i)(args, c),
};

/** A domain guard from its data form, e.g. `{"string-arg": 0}`. */
export function guardOf(spec) {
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

/** Replace the loaded entries with those of the pack documents, in order. */
export function loadPacks(docs) {
    for (const t of [HOST, PACKAGES, ALIASES, PACKAGE_OF]) for (const k of Object.keys(t)) delete t[k];
    HOST_ORIGINS.length = 0;
    ORIGIN_PACK.length = 0;
    for (const doc of docs) {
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
    loadPacks(packFiles([DEFAULT_PACKS_DIR, ...dirs]).map((f) => JSON.parse(fs.readFileSync(f, "utf8"))));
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
