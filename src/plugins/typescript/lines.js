// The counting rule for code lines: lines holding at least one token of the TypeScript parser (comments and
// JSDoc are trivia, blank lines do not count).
import ts from "typescript5";
/** Lines holding at least one token, from the parser's leaf tokens (comments and JSDoc are trivia). */
export function codeLinesTs(file, text) {
    return codeLineSet(file, text).size;
}
/** The 0-based line numbers that count, for attributing lines to declarations. */
export function codeLineSet(file, text) {
    const kind = /\.tsx$/.test(file)
        ? ts.ScriptKind.TSX
        : /\.m?js$/.test(file)
            ? ts.ScriptKind.JS
            : ts.ScriptKind.TS;
    const sf = ts.createSourceFile(file, text, ts.ScriptTarget.ESNext, true, kind);
    const src = text.split("\n");
    const hit = new Set();
    const leaf = (n) => {
        if (n.kind === ts.SyntaxKind.EndOfFileToken)
            return;
        const s = sf.getLineAndCharacterOfPosition(n.getStart(sf)).line;
        const e = sf.getLineAndCharacterOfPosition(n.getEnd()).line;
        for (let l = s; l <= e; l++)
            if (src[l]?.trim())
                hit.add(l);
    };
    const visit = (n) => {
        if (ts.isJSDoc(n) || n.kind === ts.SyntaxKind.JSDocComment)
            return;
        const kids = n.getChildren(sf).filter((k) => !ts.isJSDoc(k));
        if (kids.length === 0)
            leaf(n);
        else
            for (const k of kids)
                visit(k);
    };
    visit(sf);
    return hit;
}
