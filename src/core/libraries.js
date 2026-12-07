// Model libraries: specifications a specification imports (WG-6420, docs/model-libraries.md).
//
// A library is a JSONC file, libraries/<id>/library.jsonc in the Exegra repository, with a "library"
// header and sections of entities, like a specification restricted to what a model of a part of the
// world needs: components, relationships, events, behaviours, faults, scenarios, assumptions, failure
// modes, fault models and claims.
//
//   { "library": { "id": "sqlite", "name": "SQLite", "version": "1.0.0" },
//     "components": [ { "id": "sqlite__database", ... } ], "behaviors": [ ... ], "claims": [ ... ] }
//
// A specification imports it with an entity of its `imports` section:
//
//   { "id": "use-sqlite", "library": "sqlite", "versions": { "min": "1.0.0", "below": "2.0.0" },
//     "bind": [ { "element": "sqlite__database", "to": "tenant-store" },
//               { "event": "sqlite__commit-requested", "to": "store-commit-requested" } ] }
//
// Composition is the kernel's (docs/composition.md): the library's entities are spliced into the
// importing text at the end of their sections (the importing text is kept byte for byte), and the
// ordinary analysis reads the combined text. A scenario that lists a library behaviour beside the
// importer's own runs them in one engine input; there is no second engine and nothing of the library
// is interpreted here. Every location the analysis reports is mapped back to its file (`loc.file`
// names the library file; a location without `file` is in the importing specification), and the
// rules of imports are added:
//
//   import.unknown            no library file declares the imported library
//   import.collision          two imports with one namespace (one library imported twice without distinct aliases,
//                             or an alias equal to another import's namespace), or an id both the importer and a
//                             library declare
//   import.alias-invalid      an alias ("as") that is not a lowercase name without "__"
//   import.version-mismatch   the library's version is outside the import's range, or it states none
//   import.versions-invalid   the import's range is malformed
//   import.bind-unknown       a binding names a library element or event the library does not declare
//   import.bind-invalid       a binding whose target is not the importer's own component (element) or event (event),
//                             or a bound element that is not a top-level component of the library
//   library.syntax            the library file is not JSONC
//   library.header-missing, library.header-invalid   the "library" header is absent or malformed
//   library.section-invalid   a section a library may not declare, or one that is not an array
//   library.import-forbidden  a library that imports another library (a library is self-contained)
//   library.breaking-change   a library version that removes or renames an entity, or changes an event's payload,
//                             that a released version of the same major version had (libraries/<id>/released.json)
//   library.namespace-missing an entity of the library whose id is not in the namespace <id>__
//   library.reference-outside a library entity that refers to an entity the library does not declare, by a reference
//                             or by an expression that reads another machine (a library is self-contained; only
//                             the importer's bindings point out of it)
//
// Instances: an import may give the library an alias, {"library": "sqlite", "as": "primary"}; every id of that
// instance is then in the namespace primary__ instead of sqlite__ (the library's own names are rewritten wherever
// they occur, expressions included), so one model may hold several instances of one library, each with its own
// bindings. Bindings name the library's entities by their names in the library file (sqlite__database).
//
// Libraries are read only from the libraries/ directory of the Exegra repository (decided, WG-6420): there is no
// search path and no import from another repository.
//
// Bindings are applied to the library text before splicing: an element binding writes `"parent": "<to>"`
// into the library component, an event binding drops the library's declaration of the event and writes
// the importer's event id wherever the library names it. Neither adds a line, so a location in a library
// keeps its line; its column may move on a line a binding rewrote.

import { parseTree, getNodeValue } from 'jsonc-parser';
import metamodel from './metamodel.json' with { type: 'json' };
import { analyzeSpec } from './analyze.js';
import { spliceLayers, lineIndex, locOf, versionRangeProblems, versionInRange } from './layers.js';
import { parseExpr, exprRefs } from './expr.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */
/** @typedef {import('./types.js').Loc} Loc */
/** @typedef {import('jsonc-parser').Node} JsonNode */

/** The header key of a library file. */
export const LIBRARY_HEADER = 'library';

/** The separator between a library's id and the rest of an entity id: sqlite__database. */
export const LIBRARY_NAMESPACE_SEPARATOR = '__';

/** The sections a library may declare, in splicing order. */
export const LIBRARY_SECTIONS = Object.freeze(['components', 'relationships', 'events', 'behaviors', 'faults', 'failureModes', 'faultModels', 'scenarios', 'assumptions', 'claims']);

const HEADER_KEYS = new Set(['id', 'name', 'version', 'description', 'models', 'doesNotModel']);
const JSONC = { allowTrailingComma: true, disallowComments: false };
const ID_RE = new RegExp(metamodel.idPattern);
const ALIAS_RE = /^[a-z][a-z0-9]*(-[a-z0-9]+)*$/;
const isVersion = (/** @type {any} */ v) => typeof v === 'string' && /^[0-9]{1,9}\.[0-9]{1,9}\.[0-9]{1,9}$/.test(v);

/**
 * A library file as a reader found it: `file` is the path to show (relative to the Exegra repository), `text` its
 * content. A reader returns null for a library no file declares.
 * `released`, when present, is libraries/<id>/released.json: what each released version declared.
 * @typedef {{file: string, text: string, released?: {file: string, text: string}}} LibraryFile
 */

/** @type {((library: string) => LibraryFile|null)|null} */
let reader = null;

/**
 * Set how library files are read (the CLI reads libraries/<id>/library.jsonc of the repository; the application
 * the texts the development server sent with the project). Null: no library can be read.
 * @param {((library: string) => LibraryFile|null)|null} read
 */
export function setLibraryReader(read) { reader = read; }

/** A reader over texts already read: {library: {file, text}}. @param {Record<string, LibraryFile>|null|undefined} files */
export function libraryReaderOf(files) {
  const map = new Map(Object.entries(files ?? {}));
  return (/** @type {string} */ library) => map.get(library) ?? null;
}

/** @param {JsonNode|undefined} node @param {string} key @returns {JsonNode|undefined} */
function prop(node, key) {
  if (!node || node.type !== 'object') return undefined;
  for (const p of node.children ?? []) {
    const [k, v] = /** @type {[JsonNode, JsonNode]} */ (p.children);
    if (k.value === key) return v;
  }
  return undefined;
}

/**
 * The imports a specification text declares, read without analysing it: each sound entry of its `imports` section
 * with the node of its `library` string. Entries without a string `library` are left to validation.
 * @param {string} text
 * @returns {{id: string|null, library: string, versions: any, bind: any[], node: JsonNode, libraryNode: JsonNode, alias: any, aliasNode: JsonNode|null}[]}
 */
export function importsOf(text) {
  if (!text.includes('"imports"')) return [];
  const root = parseTree(text, [], JSONC);
  const section = prop(root, 'imports');
  if (!section || section.type !== 'array') return [];
  /** @type {ReturnType<typeof importsOf>} */
  const out = [];
  for (const item of section.children ?? []) {
    const libraryNode = prop(item, 'library');
    if (!libraryNode || typeof libraryNode.value !== 'string') continue;
    const id = prop(item, 'id');
    const versions = prop(item, 'versions');
    const bind = prop(item, 'bind');
    const alias = prop(item, 'as');
    out.push({
      id: typeof id?.value === 'string' ? id.value : null,
      library: libraryNode.value,
      versions: versions ? getNodeValue(versions) : undefined,
      bind: bind && bind.type === 'array' ? (bind.children ?? []).map((b) => ({ value: getNodeValue(b), node: b })) : [],
      node: item,
      libraryNode,
      alias: alias === undefined ? null : alias.value,
      aliasNode: alias ?? null,
    });
  }
  return out;
}

/** The library ids a specification text imports, without repeats. @param {string} text */
export function importedLibraries(text) {
  return [...new Set(importsOf(text).map((i) => i.library))];
}

/**
 * @typedef {Object} LibraryState
 * @property {string} library
 * @property {string} namespace                     the alias of the import, or the library id
 * @property {string|null} alias
 * @property {any} imp                              the import this instance comes from
 * @property {LibraryFile} source
 * @property {{text: string, file: string}} layer   the library text with the bindings applied
 * @property {number[]} starts
 * @property {{section: string, node: JsonNode, id: string|null}[]} items
 * @property {string|null} version
 * @property {Set<string>} boundTargets            importer ids the bindings point at
 * @property {string[]} declared                    ids the library's own items declare (bound events excluded)
 */

/**
 * Parse and validate a specification together with the libraries it imports. Without imports this is `analyze(text)`.
 * `analyze` is the analysis of a whole text (analyzeSpec, or analyzeLayers with the project's product files).
 * The result is that analysis of the combined text, with locations in their own files and the import rules added,
 * and `libraries`: what each imported library contributed.
 * @template {{model: Model|null, diagnostics: Diagnostic[], errorCount: number}} A
 * @param {string} text
 * @param {(text: string) => A} [analyze]
 * @returns {A & {libraries?: {library: string, namespace: string, alias: string|null, file: string, version: string|null, entities: string[]}[]}}
 */
export function analyzeImports(text, analyze = /** @type {any} */ (analyzeSpec)) {
  const imports = importsOf(text);
  if (!imports.length) return analyze(text);
  const starts = lineIndex(text);
  /** @type {Diagnostic[]} */
  const extra = [];
  /** @param {string} code @param {string} message @param {JsonNode} node @param {string|null} [entityId] */
  const atImport = (code, message, node, entityId) => extra.push({ code, severity: 'error', message, loc: locOf(starts, node.offset, node.length), ...(entityId ? { entityId } : {}) });

  /** @type {LibraryState[]} */
  const states = [];
  /** @type {Map<string, typeof imports[number]>} */
  const seen = new Map();
  for (const imp of imports) {
    if (imp.aliasNode && (typeof imp.alias !== 'string' || !ALIAS_RE.test(imp.alias))) {
      atImport('import.alias-invalid', `The alias of import "${imp.id}" must be a lowercase name of letters, digits and single hyphens, starting with a letter (such as "primary"); it becomes the namespace <alias>${LIBRARY_NAMESPACE_SEPARATOR} of this instance's ids.`, imp.aliasNode, imp.id);
      continue;
    }
    const namespace = typeof imp.alias === 'string' ? imp.alias : imp.library;
    const first = seen.get(namespace);
    if (first) {
      atImport('import.collision', first.library === imp.library && first.alias === imp.alias
        ? `Import "${imp.id}" imports library "${imp.library}" in namespace ${namespace}${LIBRARY_NAMESPACE_SEPARATOR}, which import "${first.id}" already uses (line ${locOf(starts, first.node.offset, 0).line}). To hold two instances of the library, give each import its own alias ("as": "primary", "as": "replica"); otherwise remove one of the two imports.`
        : `Import "${imp.id}" puts library "${imp.library}" in namespace ${namespace}${LIBRARY_NAMESPACE_SEPARATOR}, which import "${first.id}" (library "${first.library}", line ${locOf(starts, first.node.offset, 0).line}) already uses. Every import needs a namespace of its own: choose another alias.`, imp.aliasNode ?? imp.libraryNode, imp.id);
      continue;
    }
    seen.set(namespace, imp);
    if (imp.versions !== undefined) {
      const problems = versionRangeProblems(`"versions" of import "${imp.id}"`, imp.versions);
      for (const p of problems) atImport('import.versions-invalid', p, imp.node, imp.id);
    }
    const source = ID_RE.test(imp.library) && reader ? reader(imp.library) : null;
    if (!source) {
      atImport('import.unknown', `Import "${imp.id}" names library "${imp.library}", which no library file declares (libraries/${imp.library}/library.jsonc in the Exegra repository). Correct the library id, or add the library.`, imp.libraryNode, imp.id);
      continue;
    }
    const st = readLibrary(imp, source, extra, atImport, namespace);
    if (st) states.push(st);
  }

  if (!states.length) {
    const a = analyze(text);
    return withExtra(a, extra);
  }

  const root = /** @type {JsonNode} */ (parseTree(text, [], JSONC));
  if (!root || root.type !== 'object') return analyze(text);
  const splice = spliceLayers(text, root, starts, states, [...LIBRARY_SECTIONS]);
  const merged = analyze(splice.text);

  /** @param {Loc|undefined} loc @returns {Loc|undefined} */
  const remapLoc = (loc) => {
    if (!loc || loc.file !== undefined) return loc;
    const s = splice.map(loc.offset);
    const e = loc.length > 0 ? splice.map(loc.offset + loc.length - 1) : s;
    const length = e.file === s.file && e.offset >= s.offset ? e.offset - s.offset + (loc.length > 0 ? 1 : 0) : 1;
    if (s.file < 0) return locOf(starts, s.offset, length);
    return { ...locOf(states[s.file].starts, s.offset, length), file: states[s.file].layer.file };
  };
  /** @param {(string|number)[]|undefined} p @param {Loc|undefined} loc */
  const remapPath = (p, loc) => (p && loc?.file !== undefined && states.some((s) => s.layer.file === loc.file) ? splice.productPath(p) : p);

  const model = merged.model;
  if (model) {
    for (const e of model.entities.values()) { const l = remapLoc(e.loc); e.path = /** @type {any} */ (remapPath(e.path, l)); e.loc = /** @type {Loc} */ (l); }
    for (const r of model.refs) { const l = remapLoc(r.loc); r.path = /** @type {any} */ (remapPath(r.path, l)); r.loc = /** @type {Loc} */ (l); }
    for (const x of model.exprs) { const l = remapLoc(x.loc); x.path = /** @type {any} */ (remapPath(x.path, l)); x.loc = /** @type {Loc} */ (l); }
  }
  /** @type {Map<string, LibraryState[]>} */
  const libraryFiles = new Map();
  for (const st of states) libraryFiles.set(st.layer.file, [...(libraryFiles.get(st.layer.file) ?? []), st]);
  const ownerOf = (/** @type {string} */ id) => states.find((s) => s.declared.includes(id)) ?? null;

  /** @type {Diagnostic[]} */
  const diagnostics = [];
  for (const d of merged.diagnostics) {
    const loc = remapLoc(d.loc);
    /** @type {Diagnostic} */
    const out = { ...d, ...(loc ? { loc } : {}) };
    if (d.path) out.path = remapPath(d.path, loc);
    const inLibrary = loc?.file !== undefined && libraryFiles.has(loc.file);
    // A library's claims are the library's evidence, verified in its own check specification under its own assumptions
    // (docs/model-libraries.md): the importer does not report them as its gaps, however many fault models it declares.
    if (d.code === 'gap.no-fault-model' && inLibrary) continue;
    if (d.code === 'id.duplicate' && d.entityId) {
      const owner = ownerOf(d.entityId);
      if (owner) {
        out.code = 'import.collision';
        out.message = `"${d.entityId}" is declared both by this specification and by library "${owner.library}" (${owner.layer.file}). An imported library's ids are its own; rename this specification's entity (an id outside the namespace ${owner.library}${LIBRARY_NAMESPACE_SEPARATOR}).`;
      } else {
        // The kernel names the line of the first declaration in the combined text; name it in its own file.
        const first = model?.entities.get(d.entityId);
        if (first) out.message = `Id "${d.entityId}" is already used by a ${first.kind} declared at ${first.loc?.file ?? 'the specification'}, line ${first.loc?.line}.`;
      }
    } else if (d.code === 'ref.unresolved' && inLibrary) {
      const st = /** @type {LibraryState} */ (instanceOf(libraryFiles, loc?.file, d.entityId));
      out.code = 'library.reference-outside';
      out.message = `${d.entityId ? `"${d.entityId}"` : 'An entity'} in library "${st.library}" refers to an id the library does not declare (${d.message.replace(/\.$/, '')}). A library is self-contained: declare the entity in the library.`;
    }
    diagnostics.push(out);
  }
  diagnostics.push(...extra);
  if (model) diagnostics.push(...libraryRules(model, states, imports, starts, libraryFiles));

  const rank = { error: 0, warning: 1, info: 2 };
  diagnostics.sort((a, b) => rank[a.severity] - rank[b.severity] || ((a.loc?.file ?? '') < (b.loc?.file ?? '') ? -1 : (a.loc?.file ?? '') > (b.loc?.file ?? '') ? 1 : 0) || (a.loc?.offset ?? 0) - (b.loc?.offset ?? 0) || (a.code < b.code ? -1 : a.code > b.code ? 1 : 0));
  return {
    ...merged,
    diagnostics,
    errorCount: diagnostics.filter((d) => d.severity === 'error' && d.code !== 'integrity.violated').length,
    libraries: states.map((s) => ({ library: s.library, namespace: s.namespace, alias: s.alias, file: s.layer.file, version: s.version, entities: s.declared })),
  };
}

/** @template {{diagnostics: Diagnostic[], errorCount: number}} A @param {A} a @param {Diagnostic[]} extra @returns {A} */
function withExtra(a, extra) {
  if (!extra.length) return a;
  const diagnostics = [...extra, ...a.diagnostics];
  return { ...a, diagnostics, errorCount: diagnostics.filter((d) => d.severity === 'error' && d.code !== 'integrity.violated').length };
}

/**
 * Read one imported library: syntax, header, version against the import's range, sections, and the bindings applied
 * to its text. Null when nothing of it can be spliced.
 * @param {ReturnType<typeof importsOf>[number]} imp @param {LibraryFile} source @param {Diagnostic[]} out
 * @param {(code: string, message: string, node: JsonNode, entityId?: string|null) => void} atImport
 * @param {string} namespace the import's alias, or the library id
 * @returns {LibraryState|null}
 */
function readLibrary(imp, source, out, atImport, namespace) {
  const lib = imp.library;
  const sourceStarts = lineIndex(source.text);
  /** @param {string} code @param {string} message @param {JsonNode|null} node @param {string} [entityId] */
  const report = (code, message, node, entityId) => out.push({ code, severity: 'error', message, loc: { ...locOf(sourceStarts, node?.offset ?? 0, node?.length ?? 0), file: source.file }, ...(entityId ? { entityId } : {}) });
  /** @type {import('jsonc-parser').ParseError[]} */
  const errors = [];
  const root = parseTree(source.text, errors, JSONC);
  if (errors.length || !root || root.type !== 'object') {
    const e = errors[0];
    report('library.syntax', `Library file ${source.file} is not a JSONC object${e ? ` (error ${e.error} at offset ${e.offset})` : ''}; correct it.`, e ? /** @type {any} */ ({ offset: e.offset, length: e.length }) : null);
    return null;
  }
  const header = prop(root, LIBRARY_HEADER);
  if (!header) {
    report('library.header-missing', `Library file ${source.file} has no "${LIBRARY_HEADER}" header; begin it with {"library": {"id": "${lib}", "name": "...", "version": "1.0.0"}, ...}.`, root);
    return null;
  }
  const h = getNodeValue(header);
  let headerOk = true;
  if (h === null || typeof h !== 'object' || Array.isArray(h)) {
    report('library.header-invalid', `The "${LIBRARY_HEADER}" header of ${source.file} must be an object with id, name and version.`, header);
    return null;
  }
  for (const key of Object.keys(h)) if (!HEADER_KEYS.has(key)) { report('library.header-invalid', `The header of ${source.file} has "${key}", which a library header does not take (${[...HEADER_KEYS].join(', ')}). Remove it.`, prop(header, key) ?? header); headerOk = false; }
  if (h.id !== lib) { report('library.header-invalid', `${source.file} declares library id ${JSON.stringify(h.id)}, but it is the file of library "${lib}"; its header id must be "${lib}".`, prop(header, 'id') ?? header); headerOk = false; }
  if (typeof h.name !== 'string' || !h.name) { report('library.header-invalid', `The header of ${source.file} needs a "name".`, header); headerOk = false; }
  const version = isVersion(h.version) ? h.version : null;
  if (h.version !== undefined && version === null) { report('library.header-invalid', `The version of ${source.file} must be three whole numbers joined by dots, such as "1.0.0".`, prop(header, 'version') ?? header); headerOk = false; }
  if (!headerOk) return null;

  // The version against the import's range.
  if (imp.versions !== undefined && !versionRangeProblems('x', imp.versions).length) {
    if (version === null) atImport('import.version-mismatch', `Import "${imp.id}" accepts versions ${rangeText(imp.versions)} of library "${lib}", but ${source.file} states no version. Give the library a version, or remove the range.`, prop(imp.node, 'versions') ?? imp.node, imp.id);
    else if (!versionInRange(version, imp.versions)) atImport('import.version-mismatch', `Import "${imp.id}" accepts versions ${rangeText(imp.versions)} of library "${lib}", but ${source.file} is version ${version}. Change the range to accept it (after checking what changed), or use a library version inside it.`, prop(imp.node, 'versions') ?? imp.node, imp.id);
  }

  // Sections.
  /** @type {Map<string, JsonNode>} */
  const sections = new Map();
  for (const p of root.children ?? []) {
    const [k, v] = /** @type {[JsonNode, JsonNode]} */ (p.children);
    const key = String(k.value);
    if (key === LIBRARY_HEADER) continue;
    if (key === 'imports') { report('library.import-forbidden', `${source.file} imports other libraries, which a library may not do: a library is self-contained, and only a specification imports libraries. Import both libraries in the importing specification and bind them there.`, k); continue; }
    if (!LIBRARY_SECTIONS.includes(key)) { report('library.section-invalid', `${source.file} declares section "${key}", which a library may not declare. A library holds ${LIBRARY_SECTIONS.join(', ')}; the system, its vocabulary and further imports belong to the importing specification.`, k); continue; }
    if (v.type !== 'array') { report('library.section-invalid', `Section "${key}" of ${source.file} must be an array.`, v); continue; }
    sections.set(key, v);
  }
  if (source.released) out.push(...releasedProblems(lib, version, root, source.released, prop(header, 'version') ?? header, source.file, sourceStarts));

  // Bindings: which library events are replaced by the importer's, which components get a parent.
  /** @type {Map<string, string>} */
  const eventTo = new Map();
  /** @type {Map<string, string>} */
  const elementTo = new Map();
  /** @type {Set<string>} */
  const boundTargets = new Set();
  const libEvents = new Map((sections.get('events')?.children ?? []).map((n) => [prop(n, 'id')?.value, n]));
  const libComponents = new Map((sections.get('components')?.children ?? []).map((n) => [prop(n, 'id')?.value, n]));
  for (const { value: b, node } of imp.bind) {
    if (!b || typeof b !== 'object' || typeof b.to !== 'string') continue; // shape: validation reports it
    const hasElement = typeof b.element === 'string', hasEvent = typeof b.event === 'string';
    if (hasElement === hasEvent) { atImport('import.bind-invalid', `A binding of import "${imp.id}" must name exactly one of "element" (a component of library "${lib}") and "event" (an event of it), with "to".`, node, imp.id); continue; }
    if (hasEvent) {
      if (!libEvents.has(b.event)) { atImport('import.bind-unknown', `Import "${imp.id}" binds event "${b.event}", which library "${lib}" does not declare${libEvents.size ? ` (its events: ${[...libEvents.keys()].slice(0, 8).join(', ')}${libEvents.size > 8 ? ', ...' : ''})` : ''}.`, node, imp.id); continue; }
      if (eventTo.has(b.event)) { atImport('import.bind-invalid', `Import "${imp.id}" binds event "${b.event}" twice.`, node, imp.id); continue; }
      eventTo.set(b.event, b.to);
    } else {
      const c = libComponents.get(b.element);
      if (!c) { atImport('import.bind-unknown', `Import "${imp.id}" binds element "${b.element}", which library "${lib}" does not declare as a component.`, node, imp.id); continue; }
      if (prop(c, 'parent') !== undefined) { atImport('import.bind-invalid', `Import "${imp.id}" binds element "${b.element}", which is not a top-level component of library "${lib}" (it has a parent). Bind the library's top-level component.`, node, imp.id); continue; }
      if (elementTo.has(b.element)) { atImport('import.bind-invalid', `Import "${imp.id}" binds element "${b.element}" twice.`, node, imp.id); continue; }
      elementTo.set(b.element, b.to);
    }
    boundTargets.add(b.to);
  }

  // Apply the bindings to the text: no edit adds a line.
  /** @type {{at: number, end: number, text: string}[]} */
  const edits = [];
  const dropped = new Set([...eventTo.keys()].map((id) => libEvents.get(id)).filter((n) => n !== undefined));
  const insideDropped = (/** @type {JsonNode} */ n) => [...dropped].some((d) => n.offset >= d.offset && n.offset < d.offset + d.length);
  // A string naming a bound event names the importer's event; with an alias, every name of the library's namespace
  // (in an id, a reference or an expression) moves to the alias's namespace.
  const own = new RegExp(`(^|[^A-Za-z0-9_-])${lib}${LIBRARY_NAMESPACE_SEPARATOR}`, 'g');
  const rename = (/** @type {string} */ v) => (eventTo.has(v) ? /** @type {string} */ (eventTo.get(v)) : namespace === lib ? v : v.replace(own, `$1${namespace}${LIBRARY_NAMESPACE_SEPARATOR}`));
  const walk = (/** @type {JsonNode} */ n) => {
    if (n.type === 'string' && !insideDropped(n)) { const to = rename(n.value); if (to !== n.value) edits.push({ at: n.offset, end: n.offset + n.length, text: JSON.stringify(to) }); }
    for (const c of n.children ?? []) walk(c);
  };
  for (const v of sections.values()) walk(v);
  for (const [id, to] of elementTo) {
    const c = /** @type {JsonNode} */ (libComponents.get(id));
    edits.push({ at: c.offset + 1, end: c.offset + 1, text: ` "parent": ${JSON.stringify(to)},` });
  }
  edits.sort((a, b) => b.at - a.at);
  let text = source.text;
  for (const e of edits) text = text.slice(0, e.at) + e.text + text.slice(e.end);
  const bound = edits.length ? /** @type {JsonNode} */ (parseTree(text, [], JSONC)) : root;

  /** @type {LibraryState['items']} */
  const items = [];
  /** @type {string[]} */
  const declared = [];
  for (const key of LIBRARY_SECTIONS) {
    const v = prop(bound, key);
    if (!v || v.type !== 'array' || !sections.has(key)) continue;
    for (const n of v.children ?? []) {
      const idNode = prop(n, 'id');
      const id = typeof idNode?.value === 'string' ? idNode.value : null;
      if (key === 'events' && id !== null && eventTo.has(id)) continue;
      items.push({ section: key, node: n, id });
      if (id !== null) declared.push(id);
    }
  }
  return { library: lib, namespace, alias: namespace === lib && imp.alias === null ? null : namespace, imp, source, layer: { text, file: source.file }, starts: lineIndex(text), items, version, boundTargets, declared };
}

/** @param {{min: string, below?: string}} r */
const rangeText = (r) => (r.below ? `from ${r.min} below ${r.below}` : `from ${r.min}`);

/**
 * The rules that need the combined model: namespaces, references out of a library, and the targets of bindings.
 * @param {Model} model @param {LibraryState[]} states @param {ReturnType<typeof importsOf>} imports @param {number[]} starts
 * @param {Map<string, LibraryState[]>} libraryFiles
 * @returns {Diagnostic[]}
 */
function libraryRules(model, states, imports, starts, libraryFiles) {
  /** @type {Diagnostic[]} */
  const out = [];
  for (const e of model.entities.values()) {
    const st = instanceOf(libraryFiles, e.loc?.file, e.id);
    if (!st) continue;
    const prefix = `${st.namespace}${LIBRARY_NAMESPACE_SEPARATOR}`;
    if (!e.id.startsWith(prefix)) out.push({ code: 'library.namespace-missing', severity: 'error', message: `${e.kind} "${e.id}" of library "${st.library}" is not in the library's namespace: every id a library declares, nested states and transitions included, begins with "${st.library}${LIBRARY_NAMESPACE_SEPARATOR}". Rename it to "${st.library}${LIBRARY_NAMESPACE_SEPARATOR}${e.id}".`, entityId: e.id, loc: e.loc, path: e.path });
  }
  for (const r of model.refs) {
    const st = instanceOf(libraryFiles, r.loc?.file, r.from);
    if (!st) continue;
    const target = model.entities.get(r.target);
    if (!target) continue; // unresolved: reported by the analysis, restated above
    if (inInstance(st, target)) continue;
    if (st.boundTargets.has(r.target)) continue;
    out.push({ code: 'library.reference-outside', severity: 'error', message: `"${r.from}" in library "${st.library}" refers to ${target.kind} "${r.target}", which the library does not declare${target.loc?.file === undefined ? ' (the importing specification does)' : ` (${target.loc.file} does)`}. A library is self-contained: only the importer's bindings point out of it.`, entityId: r.from, loc: r.loc, path: r.path });
  }
  // An expression of a library reads only its own instance's machines (or the event, or the machine's own variables).
  // A reference of one name is the machine's own variable (or time), never another entity, so only a reference of
  // two or more names (<machine>.<variable>) can read outside: an importer entity that happens to share a variable's
  // name (a state "queued" beside a lock machine's variable queued) is no reference out of the library.
  for (const x of model.exprs) {
    const st = instanceOf(libraryFiles, x.loc?.file, x.owner);
    if (!st || typeof x.src !== 'string') continue;
    const parsed = parseExpr(x.src);
    if (!parsed.ok) continue; // reported by validation
    for (const head of new Set(exprRefs(parsed.ast).filter((path) => path.length > 1 && path[0] !== 'event').map((path) => path[0]))) {
      const target = model.entities.get(head);
      if (!target || inInstance(st, target) || st.boundTargets.has(head)) continue;
      out.push({ code: 'library.reference-outside', severity: 'error', message: `The expression ${JSON.stringify(x.src)} of "${x.owner}" in library "${st.library}" reads ${target.kind} "${head}", which the library does not declare${target.loc?.file === undefined ? ' (the importing specification does)' : ` (${target.loc.file} does)`}. A library is self-contained: its expressions read its own machines only.`, entityId: x.owner, loc: x.loc, path: x.path });
    }
  }
  for (const imp of imports) {
    const st = states.find((s) => s.imp === imp);
    if (!st) continue;
    for (const { value: b, node } of imp.bind) {
      if (!b || typeof b !== 'object' || typeof b.to !== 'string') continue;
      const target = model.entities.get(b.to);
      if (!target || target.loc?.file !== undefined) {
        if (target) out.push({ code: 'import.bind-invalid', severity: 'error', message: `A binding of import "${imp.id}" targets "${b.to}", which is not declared by this specification (${target.loc.file} declares it). Bind the library to an entity of the importing specification.`, entityId: imp.id ?? undefined, loc: locOf(starts, node.offset, node.length) });
        continue; // an unknown target is ref.unresolved
      }
      const want = typeof b.event === 'string' ? 'event' : 'component';
      if (target.kind !== want) out.push({ code: 'import.bind-invalid', severity: 'error', message: `A binding of import "${imp.id}" binds ${want === 'event' ? `event "${b.event}"` : `element "${b.element}"`} to ${target.kind} "${b.to}"; an ${want === 'event' ? 'event binds to an event' : 'element binds to a component'} of this specification.`, entityId: imp.id ?? undefined, loc: locOf(starts, node.offset, node.length) });
    }
  }
  return out;
}

/**
 * The instance of a library a declaration at `file` with id `id` belongs to: the only instance read from that file,
 * or, with several instances of one library, the one whose namespace the id is in.
 * @param {Map<string, LibraryState[]>} files @param {string|undefined} file @param {string|null|undefined} id
 * @returns {LibraryState|undefined}
 */
function instanceOf(files, file, id) {
  const list = file !== undefined ? files.get(file) : undefined;
  if (!list) return undefined;
  if (list.length === 1 || typeof id !== 'string') return list[0];
  return list.find((s) => id.startsWith(`${s.namespace}${LIBRARY_NAMESPACE_SEPARATOR}`)) ?? list[0];
}

/** Whether an entity is declared by one instance of a library. @param {LibraryState} st @param {{id: string, loc?: Loc}} e */
const inInstance = (st, e) => e.loc?.file === st.layer.file && e.id.startsWith(`${st.namespace}${LIBRARY_NAMESPACE_SEPARATOR}`);

/**
 * What a library file declares, for the record of a released version: the ids of its top-level entities and the
 * payload of each event (its fields as name:type, in order).
 * @param {string} text the library file
 * @returns {{entities: string[], payloads: Record<string, string>}|null} null when the text is not a JSONC object
 */
export function releaseEntry(text) {
  const root = parseTree(text, [], JSONC);
  return root && root.type === 'object' ? entryOf(root) : null;
}

/** @param {JsonNode} root */
function entryOf(root) {
  /** @type {string[]} */
  const entities = [];
  /** @type {Record<string, string>} */
  const payloads = {};
  for (const key of LIBRARY_SECTIONS) {
    const v = prop(root, key);
    if (!v || v.type !== 'array') continue;
    for (const n of v.children ?? []) {
      const id = prop(n, 'id')?.value;
      if (typeof id !== 'string') continue;
      entities.push(id);
      if (key === 'events') {
        const payload = getNodeValue(prop(n, 'payload') ?? /** @type {any} */ ({ type: 'array', children: [] }));
        payloads[id] = (Array.isArray(payload) ? payload : []).map((f) => `${f?.name}:${f?.type}`).join(',');
      }
    }
  }
  return { entities, payloads };
}

/** @param {string} v */
const versionParts = (v) => v.split('.').map(Number);
/** @param {string} a @param {string} b */
const compareVersions = (a, b) => { const x = versionParts(a), y = versionParts(b); for (let i = 0; i < 3; i++) if (x[i] !== y[i]) return x[i] - y[i]; return 0; };

/**
 * The bump policy (decided, WG-6420): a version that removes or renames an entity, or changes an event's payload,
 * that a released version of the same major version declared, needs a new major version. Each released version is
 * recorded in libraries/<id>/released.json ({"versions": {"1.0.0": {entities, payloads}}}, written by
 * tools/library-versions.js --record).
 * @param {string} lib @param {string|null} version @param {JsonNode} root @param {{file: string, text: string}} released
 * @param {JsonNode} at @param {string} file @param {number[]} starts
 * @returns {Diagnostic[]}
 */
function releasedProblems(lib, version, root, released, at, file, starts) {
  /** @type {Diagnostic[]} */
  const out = [];
  const loc = { ...locOf(starts, at.offset, at.length), file };
  let record;
  try { record = JSON.parse(released.text); } catch { record = null; }
  if (!record || typeof record.versions !== 'object' || record.versions === null) {
    return [{ code: 'library.breaking-change', severity: 'error', message: `${released.file} is not a record of released versions ({"versions": {"<version>": {"entities": [...], "payloads": {...}}}}); write it with node tools/library-versions.js --record ${lib}.`, loc }];
  }
  if (version === null) return out;
  const now = entryOf(root);
  const have = new Set(now.entities);
  for (const [v, entry] of Object.entries(record.versions)) {
    if (!isVersion(v) || versionParts(v)[0] !== versionParts(version)[0] || compareVersions(v, version) > 0) continue;
    const e = /** @type {any} */ (entry);
    const gone = (Array.isArray(e?.entities) ? e.entities : []).filter((/** @type {string} */ id) => !have.has(id));
    const changed = Object.entries(e?.payloads ?? {}).filter(([id, sig]) => have.has(id) && now.payloads[id] !== undefined && now.payloads[id] !== sig).map(([id]) => id);
    if (!gone.length && !changed.length) continue;
    out.push({ code: 'library.breaking-change', severity: 'error', message: `Version ${version} of library "${lib}" ${[gone.length ? `no longer declares ${gone.slice(0, 6).join(', ')}${gone.length > 6 ? ', ...' : ''}` : '', changed.length ? `changes the payload of ${changed.slice(0, 6).join(', ')}` : ''].filter(Boolean).join(' and ')}, which released version ${v} declared (${released.file}). Renaming or removing an entity, or changing an event's payload, needs a new major version: make it ${versionParts(version)[0] + 1}.0.0, or keep what ${v} declared.`, loc });
  }
  return out;
}
