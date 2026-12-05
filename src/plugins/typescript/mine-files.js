// `ts mine`: lift files with the module lifter (the UI lifter for UI files) and mine a profile document from them.
import path from "node:path";
import ts from "typescript5";
import { loadPackDirs } from "./bindings.js";
import { configure } from "./config.js";
import { UiLifter } from "./lift/ui.js";
import { ModuleLifter } from "./lift/module.js";
import { resetGenerated } from "./packs.js";
import { profileDocument } from "./profile-dir.js";
import { groups, programFor } from "./project.js";
import { corpusRecord, mineProfile } from "./spelling/mine.js";

const isUi = (file, sf) => file.endsWith(".tsx") || sf.statements.some((s) => ts.isImportDeclaration(s) && ts.isStringLiteral(s.moduleSpecifier) && s.moduleSpecifier.text === "react");

export function mineFiles({ root, files, packsDir, id = "project", project }) {
  loadPackDirs(packsDir ? [packsDir] : []);
  configure({ root, ...(project ?? {}) });
  resetGenerated();
  const mods = [];
  for (const [cfg, fs] of groups(files)) {
    const program = programFor(cfg || null, fs);
    for (const file of fs) {
      const sf = program.getSourceFile(path.join(root, file));
      if (!sf) continue;
      const lifted = new (isUi(file, sf) ? UiLifter : ModuleLifter)(program).liftFile(file, sf);
      mods.push(corpusRecord(file, lifted));
    }
  }
  const { corpus, formatter, dead, rules, entrySpelling, defaultVia } = mineProfile(mods);
  return profileDocument({ id, compressor: { corpus, decides: formatter.decides, dead, rules, entrySpelling, defaultVia }, project });
}
