// Per-run project settings: the source root and what the project's profile says about its own code.
// Set once by the driver before lifting; every path the lifter records is relative to `root`.
export const project = {
  root: process.cwd(),
  /** Package specifiers that name the project's own code (workspace packages), by prefix. */
  internalPackages: /** @type {string[]} */ ([]),
  /** Stylesheets that define class names, each for the source files whose path matches `files`. */
  sheets: /** @type {Array<{files: string, sheet: string}>} */ ([]),
  /** Where TypeScript's own lib files are named in uids, relative to `root`; null names them where they are installed. */
  typescriptLib: /** @type {string | null} */ (null),
  /** The directory default type roots are found from, relative to `root`; null uses each tsconfig's own directory. */
  typeRootsFrom: /** @type {string | null} */ (null),
};

/** @param {Partial<typeof project>} settings */
export function configure(settings) {
  if (settings.root !== undefined) project.root = settings.root;
  if (settings.internalPackages !== undefined) project.internalPackages = settings.internalPackages;
  if (settings.sheets !== undefined) project.sheets = settings.sheets;
  if (settings.typescriptLib !== undefined) project.typescriptLib = settings.typescriptLib;
  if (settings.typeRootsFrom !== undefined) project.typeRootsFrom = settings.typeRootsFrom;
}
