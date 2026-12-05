// Source files grouped by the tsconfig that types them, and a type-checked program per group.
import { existsSync } from "node:fs";
import path from "node:path";
import ts from "typescript5";
import { project } from "./config.js";

/** The nearest tsconfig.json above a source file (a path relative to the project root), or null. */
export function tsconfigOf(file) {
    let d = path.dirname(path.join(project.root, file));
    for (;;) {
        if (existsSync(path.join(d, "tsconfig.json")))
            return path.join(d, "tsconfig.json");
        const up = path.dirname(d);
        if (up === d)
            return null;
        d = up;
    }
}

/** Files grouped by tsconfig, groups in a stable order. */
export function groups(files) {
    const g = new Map();
    for (const f of files)
        g.set(tsconfigOf(f) ?? "", [...(g.get(tsconfigOf(f) ?? "") ?? []), f]);
    return [...g].sort(([a], [b]) => a.localeCompare(b));
}

/** A program over the files with the compiler options of `cfgPath` (defaults when there is none). */
export function programFor(cfgPath, files) {
    let options = { strict: true, target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler, jsx: ts.JsxEmit.ReactJSX, skipLibCheck: true };
    if (cfgPath) {
        const cfg = ts.readConfigFile(cfgPath, ts.sys.readFile);
        options = ts.parseJsonConfigFileContent(cfg.config, ts.sys, path.dirname(cfgPath)).options;
    }
    const all = { ...options, noEmit: true, composite: false, incremental: false, declaration: false };
    // tsc finds default type roots from the directory it runs in; fix that directory so a lift does not depend on cwd
    const from = project.typeRootsFrom != null ? path.resolve(project.root, project.typeRootsFrom) : cfgPath ? path.dirname(cfgPath) : project.root;
    const host = ts.createCompilerHost(all);
    host.getCurrentDirectory = () => from;
    return ts.createProgram(files.map((f) => path.join(project.root, f)), all, host);
}
