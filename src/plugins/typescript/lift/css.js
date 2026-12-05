// The style layer's checks: class uids resolved against the sheet that defines them, and a small CSS value
// grammar that decides whether an inline declaration is typed or raw.
import { readFileSync } from "node:fs";
import path from "node:path";
import { project } from "../config.js";
import { uidOf } from "./lifter.js";
const classes = new Map(); // sheet -> class names it defines
function sheetClasses(sheet) {
    const hit = classes.get(sheet);
    if (hit)
        return hit;
    const text = readFileSync(path.join(project.root, sheet), "utf8").replace(/\/\*[\s\S]*?\*\//g, "");
    const set = new Set([...text.matchAll(/\.(-?[_a-zA-Z][_a-zA-Z0-9-]*)/g)].map((m) => m[1]));
    classes.set(sheet, set);
    return set;
}
/** Forget the sheets read so far (a new run). */
export function resetSheets() {
    classes.clear();
}
/** The sheet configured for a source file, or null. */
export function sheetFor(file) {
    return project.sheets.find((s) => new RegExp(s.files).test(file))?.sheet ?? null;
}
/** The uid of a class the sheet defines, or null when no rule names it. */
export function classUid(name, sheet) {
    return sheet && sheetClasses(sheet).has(name) ? uidOf(`css:${sheet}#.${name}`) : null;
}
const LENGTH = /^-?(\d+|\d*\.\d+)(px|rem|em|%|vh|vw|ch)$|^0$/;
const NUMBER = /^-?(\d+|\d*\.\d+)$/;
const COLOR = /^(#[0-9a-fA-F]{3,8}|rgba?\(\s*\d{1,3}\s*,\s*\d{1,3}\s*,\s*\d{1,3}\s*(,\s*(\d*\.)?\d+\s*)?\)|transparent|currentColor|[a-z]+)$/;
const KEYWORDS = {
    display: ["block", "inline", "inline-block", "flex", "grid", "none", "contents"],
    cursor: ["pointer", "default", "text", "not-allowed"],
    "table-layout": ["auto", "fixed"],
    "vertical-align": ["top", "middle", "bottom", "baseline"],
    "max-width": ["none"],
    "border-bottom": ["none"],
    "border-top": ["none"],
    "font-weight": ["normal", "bold"],
};
const LINE_STYLE = ["none", "solid", "dashed", "dotted", "double"];
/** Whether `value` parses for `property` under this grammar (lengths, numbers, colours, keywords). */
export function cssValueParses(property, value) {
    const v = value.trim();
    if ((KEYWORDS[property] ?? []).includes(v))
        return true;
    const parts = v.match(/rgba?\([^)]*\)|\S+/g) ?? [];
    switch (property) {
        case "width":
        case "max-width":
        case "margin-top":
        case "margin-bottom":
            return parts.length === 1 && LENGTH.test(parts[0]);
        case "padding":
        case "margin":
            return parts.length >= 1 && parts.length <= 4 && parts.every((p) => LENGTH.test(p));
        case "font-weight":
            return NUMBER.test(v);
        case "border-top":
        case "border-bottom":
        case "border":
            // width style colour, in any order, each at most once
            return parts.length >= 1 && parts.length <= 3 && parts.every((p) => LENGTH.test(p) || LINE_STYLE.includes(p) || COLOR.test(p));
        case "background":
        case "background-color":
        case "color":
            return parts.length === 1 && COLOR.test(parts[0]);
        default:
            return false;
    }
}
