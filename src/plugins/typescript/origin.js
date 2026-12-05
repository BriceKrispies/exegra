import path from "node:path";
import { project } from "./config.js";
/** Where a symbol is declared: an npm package, a TypeScript/Bun lib, or a repository path. */
export function originOf(decl) {
    const f = decl.getSourceFile().fileName.replaceAll("\\", "/");
    const nm = f.lastIndexOf("/node_modules/");
    if (nm >= 0) {
        const rest = f.slice(nm + 14).split("/");
        const pkg = rest[0].startsWith("@") ? `${rest[0]}/${rest[1]}` : rest[0];
        if (pkg === "typescript" || pkg === "typescript5")
            return `ts-lib:${path.basename(f)}`;
        return pkg;
    }
    return `repo:${path.relative(project.root, f).replaceAll("\\", "/")}`;
}
