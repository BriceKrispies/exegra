// Mining a spelling profile from a corpus of lifted modules: the rules, binding entries and entry spellings
// most of the corpus agrees on. The corpus and the profile belong to the project; this only computes.
import { DEAD_KEYS, FIXPOINT_KEYS, FORMATTER_KEYS } from "./profile.js";
import { mine } from "./sidecar.js";

/** One corpus record from a lifter's result (the private module, before the stored form is split out). */
export function corpusRecord(file, lifted) {
    return { file, module: lifted.module, topLevel: lifted.topLevel, names: lifted.names, exports: lifted.exports, infos: lifted.infos, entrySpelling: lifted.entrySpelling, defaultVia: lifted.defaultVia };
}

/** A profile mined from corpus records, in the compressor's form. */
export function mineProfile(mods, formatter = { tool: "biome" }) {
    const lines = mods.reduce((n, r) => n + r.infos.filter((i) => !i.member).reduce((m, i) => m + i.lines, 0), 0);
    return { corpus: { files: mods.length, lines }, formatter: { ...formatter, decides: [...FORMATTER_KEYS, ...FIXPOINT_KEYS] }, dead: DEAD_KEYS, ...mine(mods) };
}
