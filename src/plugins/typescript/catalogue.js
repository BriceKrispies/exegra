// Registries for validation and tiers: Exegra's standard 1.2 catalogue plus the binding packs (as data) and the
// opaque ops this plugin adds. `extendedRegistry` adds what this lift still needs beyond 1.2 (PROPOSED): the true
// gaps. Strict 1.2 validation tells which units 1.2 as published can represent.
import * as exegra from "../../core/spec-ir.js";
export { exegra };
export const { standardRegistry, validateModule, classifyUnits, registerPack, addOpaqueOp, parseSig, SPEC_IR_VERSION, desugar } = exegra;
/** Opaque ops added to capabilities (Exegra addOpaqueOp): SQL text the IR does not parse. */
export const OPAQUE = [
    ["cap.persist.rel", "raw-fragment/0+ @parts:any : dyn"],
    ["cap.persist.rel", "raw-join/1-2 : dyn"],
];
/** Ops and attributes the lift needs that 1.2 lacks, by dialect: the remaining Exegra gaps, each with its reason. */
export const PROPOSED = {};
/** Attributes 1.2 ops lack, added in the extended registry: [dialect, op, attribute, reason]. */
export const PROPOSED_ATTRS = [];
export const PROPOSED_VERSION = "1.3.0";
function withPacks(reg, packs) {
    for (const [d, sig] of OPAQUE)
        addOpaqueOp(reg, d, sig);
    const findings = packs.flatMap((p) => registerPack(reg, p));
    if (findings.length)
        throw new Error(`binding packs do not validate: ${JSON.stringify(findings.slice(0, 5))}`);
    return reg;
}
/** Exegra 1.2 as published, plus packs and opaque ops through its own APIs. */
export function strictRegistry(packs) {
    return withPacks(standardRegistry(), packs);
}
/** 1.2 plus the proposed ops and attributes. */
export function extendedRegistry(packs) {
    const reg = standardRegistry();
    for (const [d, sigs] of Object.entries(PROPOSED)) {
        const r = reg.get(d);
        r.version = PROPOSED_VERSION;
        for (const [text] of sigs) {
            const s = parseSig(text, PROPOSED_VERSION);
            if (!s)
                throw new Error(`bad proposed signature ${text}`);
            r.ops.set(s.name, s);
        }
    }
    for (const [d, op, attr] of PROPOSED_ATTRS) {
        const r = reg.get(d);
        const s = r.ops.get(op);
        const extra = parseSig(`x/0 ${attr}`);
        r.ops.set(op, { ...s, attrs: { ...s.attrs, ...extra.attrs } });
        r.version = PROPOSED_VERSION;
    }
    return withPacks(reg, packs);
}
let base;
/** The signature of a non-binding op in the extended catalogue. */
export function opSig(op) {
    base ??= extendedRegistry([]);
    const d = op.slice(0, op.lastIndexOf("."));
    return base.get(d)?.ops?.get(op.slice(d.length + 1));
}
/** Whether an op (name and attributes) is outside 1.2: a proposed op, or a 1.2 op using a proposed attribute. */
export function proposedUse(op, attrs) {
    const d = op.slice(0, op.lastIndexOf("."));
    const n = op.slice(d.length + 1);
    if (PROPOSED[d]?.some(([s]) => s.startsWith(`${n}/`)))
        return op;
    for (const [pd, po, pa] of PROPOSED_ATTRS) {
        const name = /^@([a-z-]+)/.exec(pa)[1];
        if (pd === d && po === n && attrs?.[name] !== undefined)
            return `${op}@${name}`;
    }
    return null;
}
