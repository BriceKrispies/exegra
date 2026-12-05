// Per-run project settings: the source root and what the project's profile says about its own code.
// Set once by the driver before lifting; every path the lifter records is relative to `root`.
export const project = {
  root: process.cwd(),
  /** Package specifiers that name the project's own code (workspace packages), by prefix. */
  internalPackages: /** @type {string[]} */ ([]),
  /** Stylesheets that define class names, each for the source files whose path matches `files`. */
  sheets: /** @type {Array<{files: string, sheet: string}>} */ ([]),
};

/** @param {Partial<typeof project>} settings */
export function configure(settings) {
  if (settings.root !== undefined) project.root = settings.root;
  if (settings.internalPackages !== undefined) project.internalPackages = settings.internalPackages;
  if (settings.sheets !== undefined) project.sheets = settings.sheets;
}
