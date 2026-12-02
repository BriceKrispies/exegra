// Operation declarations: the facts a service framework declares for each served contract beyond its types and
// auth (EX-35): the input that carries the tenant (tenantInput), the agent-tool name (binding.tool), idempotency,
// the message namespace, and stable error codes. EX-38 adds where a tenant comes from without an input of its own
// (tenantFrom), the surfaces a contract is offered on (surfaces), the rows a caller may read (rowAccess) and the
// principal a call acts for (actsFor). The consistency rules are errors, always on; the readiness rules apply only
// when system.generation sets target typescript and storage postgres.
// docs/model-and-format.md#operation-declarations. Pure and deterministic.

import { isTypescriptPostgres, policyUseProblems, rowPolicyKinds } from './relational-storage.js';
import { recordFields } from './data-model.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */
/** @typedef {{code: string, severity: 'error' | 'info', message: string, entityId: string}} Gap */

/** An agent tool name, as MCP allows it. */
const TOOL_RE = /^[A-Za-z0-9_-]{1,64}$/;
/** A catalog id: dotted segments. */
const CATALOG_RE = /^[A-Za-z0-9_-]+(.[A-Za-z0-9_-]+)*$/;

/** Where a tenant comes from without an input of its own, or by a lookup from another input. */
export const TENANT_SOURCES = Object.freeze(['session', 'route', 'lookup']);

/** The surfaces a contract is offered on: an HTTP route and an agent tool. */
export const SURFACES = Object.freeze(['http', 'tool']);

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const list = (v) => (Array.isArray(v) ? v : []);
/** @param {any} v */
const nonEmpty = (v) => typeof v === 'string' && v.trim() !== '';

/** @param {Entity} c @returns {Set<string>} */
const inputNames = (c) => new Set(list(c.data.inputs).filter(isObj).map((i) => i.name));

/**
 * True when a component serves the contract on a route: it names implementedBy, is neither a facade nor a target,
 * and is not local.
 * @param {Entity} c
 */
export function isServedOperation(c) {
  return c.data.implementedBy !== undefined && c.data.realisation !== 'facade' && c.data.realisation !== 'target' && c.data.exposure !== 'local';
}

/**
 * True when a contract says where the tenant of its request comes from: the input that carries it (tenantInput),
 * an input the route or session supplies (binding.suppliedBy), or a source without an input (tenantFrom).
 * @param {Entity} c
 */
export function hasTenantSource(c) {
  const d = c.data;
  return d.tenantInput !== undefined || d.tenantFrom !== undefined || (isObj(d.binding) && isObj(d.binding.suppliedBy) && Object.keys(d.binding.suppliedBy).length > 0);
}

/**
 * Which surfaces a contract is bound on: http with a method and a path, tool with an agent tool name.
 * @param {Entity} c @returns {Set<string>}
 */
export function boundSurfaces(c) {
  const b = isObj(c.data.binding) ? c.data.binding : {};
  /** @type {Set<string>} */
  const out = new Set();
  if (nonEmpty(b.method) && nonEmpty(b.path)) out.add('http');
  if (nonEmpty(b.tool)) out.add('tool');
  return out;
}

/** A type text without option<...> around it. @param {any} t */
const bare = (t) => (typeof t === 'string' ? t.trim().replace(/^option<(.+)>$/, '$1').trim() : t);

/**
 * The consistency rules of operation declarations.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkOperationDeclarations(model) {
  /** @type {Diagnostic[]} */
  const out = [];
  /** @param {string} code @param {Entity} e @param {string} message @param {(string|number)[]} [sub] @param {'error'|'warning'} [severity] */
  const err = (code, e, message, sub = [], severity = 'error') => out.push({ code, severity, message, entityId: e.id, loc: e.loc, path: [...e.path, ...sub] });
  /** @type {Map<string, Entity>} */
  const tools = new Map();
  /** @type {Map<string, Entity>} */
  const catalog = new Map();
  for (const c of model.byKind.contract ?? []) {
    const d = c.data;
    const inputs = inputNames(c);

    // A tenant input is the request's tenant (request) or the tenant a platform operation acts on (platform).
    if (d.tenantInput !== undefined) {
      if (!inputs.has(d.tenantInput)) err('contract.tenant-input', c, `Contract "${c.id}" says input ${JSON.stringify(d.tenantInput)} carries the tenant, but has no input of that name.`, ['tenantInput']);
      if (d.tenantScope !== 'request' && d.tenantScope !== 'platform') err('contract.tenant-input', c, `Contract "${c.id}" names a tenantInput but its tenantScope is ${d.tenantScope === undefined ? 'not stated' : `"${d.tenantScope}"`}; only a contract scoped to the request's tenant (request), or a platform operation on one tenant (platform), takes one.`, ['tenantInput']);
    }
    if (d.tenantFrom !== undefined) checkTenantFrom(model, c, inputs, err);
    if (d.surfaces !== undefined) checkSurfaces(c, err);
    if (d.rowAccess !== undefined) checkRowAccess(model, c, err);
    if (d.actsFor !== undefined) {
      const a = d.actsFor;
      const reqs = isObj(a) ? a.onBehalfRequires : undefined;
      if (!isObj(a) || !nonEmpty(a.input) || !inputs.has(a.input)) err('contract.acts-for', c, `The actsFor of contract "${c.id}" names the input that holds the principal the call acts for ("input"), an input of the contract; found ${JSON.stringify(isObj(a) ? a.input : a)}.`, ['actsFor']);
      else if (!(Array.isArray(reqs) && reqs.length && reqs.every(nonEmpty))) err('contract.acts-for', c, `The actsFor of contract "${c.id}" names in onBehalfRequires the capabilities a caller needs to act for a principal other than itself, a non-empty list.`, ['actsFor', 'onBehalfRequires']);
      else if (Object.keys(a).some((k) => k !== 'input' && k !== 'onBehalfRequires')) err('contract.acts-for', c, `The actsFor of contract "${c.id}" is {input, onBehalfRequires}.`, ['actsFor']);
    }

    const tool = isObj(d.binding) ? d.binding.tool : undefined;
    if (tool !== undefined) {
      if (typeof tool !== 'string' || !TOOL_RE.test(tool)) err('contract.binding-tool', c, `The agent tool name of contract "${c.id}" is ${JSON.stringify(tool)}; it is 1 to 64 letters, digits, _ or -.`, ['binding', 'tool']);
      else if (tools.has(tool)) err('contract.binding-tool', c, `Contract "${c.id}" is offered as agent tool "${tool}", which contract "${tools.get(tool)?.id}" is offered as too.`, ['binding', 'tool']);
      else tools.set(tool, c);
    }

    const cid = isObj(d.binding) ? d.binding.catalogId : undefined;
    if (cid !== undefined) {
      if (typeof cid !== 'string' || !CATALOG_RE.test(cid)) err('contract.catalog-id', c, `The catalog id of contract "${c.id}" is ${JSON.stringify(cid)}; it is dotted segments of letters, digits, _ or -, such as orders.lines.list.`, ['binding', 'catalogId']);
      else if (catalog.has(cid)) err('contract.catalog-id', c, `Contract "${c.id}" has catalog id "${cid}", which contract "${catalog.get(cid)?.id}" has too.`, ['binding', 'catalogId']);
      else catalog.set(cid, c);
    }

    const idem = d.idempotency;
    if (isObj(idem) && idem.key !== undefined) {
      if (idem.mode !== 'required') err('contract.idempotency', c, `The idempotency of contract "${c.id}" names a key input but its mode is ${JSON.stringify(idem.mode)}; only mode required takes a key.`, ['idempotency', 'key']);
      else if (!inputs.has(idem.key)) err('contract.idempotency', c, `The idempotency key of contract "${c.id}" is input ${JSON.stringify(idem.key)}, which it does not have.`, ['idempotency', 'key']);
    }

    /** @type {Map<string, string>} */
    const codes = new Map();
    const contractNamespace = isObj(d.messages) && nonEmpty(d.messages.namespace);
    list(d.errors).forEach((e, i) => {
      if (!isObj(e)) return;
      if (e.messageNamespace !== undefined && e.messageKey === undefined) err('contract.error-message', c, `Error "${e.name}" of contract "${c.id}" states a messageNamespace but no messageKey.`, ['errors', i, 'messageNamespace']);
      if (e.messageKey !== undefined && !nonEmpty(e.messageKey)) err('contract.error-message', c, `The messageKey of error "${e.name}" of contract "${c.id}" is a non-empty text.`, ['errors', i, 'messageKey']);
      else if (e.messageKey !== undefined && !nonEmpty(e.messageNamespace) && !contractNamespace) err('contract.error-message', c, `Error "${e.name}" of contract "${c.id}" names messageKey "${e.messageKey}" but neither it (messageNamespace) nor the contract (messages.namespace) says which namespace the key is in.`, ['errors', i, 'messageKey']);
      if (e.code === undefined) return;
      if (!nonEmpty(e.code)) err('contract.error-code', c, `The code of error "${e.name}" of contract "${c.id}" is ${JSON.stringify(e.code)}; it is a non-empty text.`, ['errors', i, 'code']);
      else if (codes.has(e.code)) err('contract.error-code', c, `Errors "${codes.get(e.code)}" and "${e.name}" of contract "${c.id}" share the code "${e.code}"; a client tells them apart by it.`, ['errors', i, 'code']);
      else codes.set(e.code, String(e.name));
    });
  }
  // A wire case of its own is for a type whose fields are written: a struct or a union.
  for (const ty of model.byKind.type ?? []) {
    if (ty.data.wireCase !== undefined && ty.data.kind !== 'struct' && ty.data.kind !== 'union') err('type.wire-case', ty, `Type "${ty.id}" is ${ty.data.kind === 'enum' || ty.data.kind === 'id' ? 'an' : 'a'} ${ty.data.kind}; only a struct or a union has field names to write in a wire case of its own.`, ['wireCase']);
  }
  return out;
}

/**
 * The tenant source of a contract without an input of its own (tenantFrom): {source: session | route} or
 * {source: lookup, input, record, field, by?}, the tenant of the record row the input identifies.
 * @param {Model} model @param {Entity} c @param {Set<string>} inputs @param {(code: string, e: Entity, message: string, sub?: (string|number)[]) => void} err
 */
function checkTenantFrom(model, c, inputs, err) {
  const d = c.data;
  const t = d.tenantFrom;
  const bad = (/** @type {string} */ message, /** @type {(string|number)[]} */ sub = []) => err('contract.tenant-from', c, `The tenantFrom of contract "${c.id}" ${message}`, ['tenantFrom', ...sub]);
  if (!isObj(t) || !TENANT_SOURCES.includes(t.source)) { bad(`is {source, ...} with source one of ${TENANT_SOURCES.join(', ')}.`); return; }
  if (d.tenantInput !== undefined) { bad('sits beside tenantInput; a tenant comes from one place.'); return; }
  const allowed = t.source === 'lookup' ? ['source', 'input', 'record', 'field', 'by'] : ['source'];
  const extra = Object.keys(t).filter((k) => !allowed.includes(k));
  if (extra.length) { bad(`with source ${t.source} takes no ${extra.map((k) => `"${k}"`).join(', ')}.`); return; }
  if (t.source === 'lookup') {
    if (d.tenantScope !== 'request' && d.tenantScope !== 'platform') { bad(`looks the tenant up, but the contract's tenantScope is ${d.tenantScope === undefined ? 'not stated' : `"${d.tenantScope}"`}; only request or platform has a tenant.`); return; }
    if (!nonEmpty(t.input) || !inputs.has(t.input)) { bad(`looks the tenant up from input ${JSON.stringify(t.input)}, which the contract does not have.`, ['input']); return; }
    const r = typeof t.record === 'string' ? model.entities.get(t.record) : undefined;
    if (r?.kind !== 'record') { bad(`looks the tenant up in ${JSON.stringify(t.record)}, which is not a record.`, ['record']); return; }
    const fields = new Map(recordFields(r).map(({ field }) => [field.name, field]));
    if (!fields.has(t.field)) { bad(`reads the tenant from field ${JSON.stringify(t.field)}, which record "${r.id}" does not have.`, ['field']); return; }
    const key = Array.isArray(r.data.key) ? r.data.key : [];
    const by = t.by ?? (key.length === 1 ? key[0] : undefined);
    if (by === undefined) { bad(`names no "by" field and record "${r.id}" has no single-field key to match input "${t.input}" against.`); return; }
    if (!fields.has(by)) { bad(`matches input "${t.input}" against field ${JSON.stringify(by)}, which record "${r.id}" does not have.`, ['by']); return; }
    const inputType = (Array.isArray(d.inputs) ? d.inputs : []).find((/** @type {any} */ i) => isObj(i) && i.name === t.input)?.type;
    const byType = fields.get(by)?.type;
    if (typeof inputType === 'string' && typeof byType === 'string' && bare(inputType) !== bare(byType)) bad(`matches input "${t.input}" (${inputType}) against field "${by}" of record "${r.id}" (${byType}); their types differ.`, ['input']);
    return;
  }
  if (d.tenantScope !== 'request') { bad(`takes the tenant from the ${t.source}, which is the request's tenant, but the contract's tenantScope is ${d.tenantScope === undefined ? 'not stated' : `"${d.tenantScope}"`}, not request.`); return; }
  // The session's tenant needs every admission to present a signed-in session.
  if (t.source === 'session') {
    const auth = d.auth;
    const alts = isObj(auth) ? (Array.isArray(auth.anyOf) ? auth.anyOf : [auth]) : [];
    const without = alts.filter(isObj).map((a) => a.scheme).filter((x) => x !== 'session' && x !== 'delegation');
    if (without.length) bad(`takes the tenant from the session, but an admission of scheme ${without[0]} has no session.`);
  }
}

/**
 * The surfaces a contract is offered on: {kinds, paired?, transitional?}. Every listed surface is bound and every
 * bound one is listed; paired needs both; a transitional contract may still lack a listed surface (a warning).
 * @param {Entity} c @param {(code: string, e: Entity, message: string, sub?: (string|number)[], severity?: 'error'|'warning') => void} err
 */
function checkSurfaces(c, err) {
  const sf = c.data.surfaces;
  const bad = (/** @type {string} */ message, /** @type {(string|number)[]} */ sub = []) => err('contract.surfaces', c, `The surfaces of contract "${c.id}" ${message}`, ['surfaces', ...sub]);
  const kinds = isObj(sf) && Array.isArray(sf.kinds) ? sf.kinds : undefined;
  if (!kinds || !kinds.length || !kinds.every((k) => SURFACES.includes(k)) || new Set(kinds).size !== kinds.length) { bad(`list in "kinds" the distinct surfaces it is offered on, of ${SURFACES.join(', ')}.`, ['kinds']); return; }
  for (const k of ['paired', 'transitional']) if (sf[k] !== undefined && typeof sf[k] !== 'boolean') { bad(`state "${k}" as true or false.`, [k]); return; }
  if (sf.paired === true && kinds.length < 2) { bad(`are paired, which takes both ${SURFACES.join(' and ')} in "kinds".`, ['paired']); return; }
  if (sf.transitional === true && sf.paired !== true) { bad('are transitional, which is a state of a pairing still being completed; state paired true.', ['transitional']); return; }
  const bound = boundSurfaces(c);
  for (const k of bound) if (!kinds.includes(k)) bad(`do not list ${k}, but the contract is bound as ${k === 'http' ? 'a route (binding.method and binding.path)' : 'an agent tool (binding.tool)'}.`, ['kinds']);
  for (const k of kinds) {
    if (bound.has(k)) continue;
    const what = `list ${k}, but the contract is not bound as ${k === 'http' ? 'a route (binding.method and binding.path)' : 'an agent tool (binding.tool)'}`;
    if (sf.transitional === true) err('contract.surfaces-transitional', c, `The surfaces of contract "${c.id}" ${what}; the pairing is transitional, so this is not yet an error.`, ['surfaces', 'kinds'], 'warning');
    else bad(`${what}.`, ['kinds']);
  }
}

/**
 * The rows a caller may read: [{record, kind, field?, params?}], each a use of a declared row policy kind on a
 * record, which the handler applies to what it reads.
 * @param {Model} model @param {Entity} c @param {(code: string, e: Entity, message: string, sub?: (string|number)[]) => void} err
 */
function checkRowAccess(model, c, err) {
  const ra = c.data.rowAccess;
  if (!Array.isArray(ra) || !ra.length) { err('contract.row-access', c, `The rowAccess of contract "${c.id}" is a non-empty list of {record, kind, field?, params?}.`, ['rowAccess']); return; }
  const kinds = rowPolicyKinds(model);
  ra.forEach((u, i) => {
    const at = ['rowAccess', i];
    if (!isObj(u)) { err('contract.row-access', c, `Entry ${i + 1} of the rowAccess of contract "${c.id}" is not an object {record, kind, field?, params?}.`, at); return; }
    const r = typeof u.record === 'string' ? model.entities.get(u.record) : undefined;
    if (r?.kind !== 'record') { err('contract.row-access', c, `Entry ${i + 1} of the rowAccess of contract "${c.id}" governs ${JSON.stringify(u.record)}, which is not a record.`, [...at, 'record']); return; }
    const names = new Set(recordFields(r).map(({ field }) => String(field.name)));
    for (const pr of policyUseProblems(kinds, u, names)) err('contract.row-access', c, `Entry ${i + 1} of the rowAccess of contract "${c.id}" (record "${r.id}") ${pr.message}.`, [...at, ...pr.at]);
  });
}

/**
 * The readiness rules of operation declarations, for a specification that generates TypeScript over Postgres:
 * every served contract states its HTTP method and path, its messages, its idempotency and, when scoped to the
 * request's tenant, where the tenant comes from. (That every capability a contract requires is conferred by a role
 * is capability.unreachable with delegation.exceeds, always on.) Empty for any other target.
 * @param {Model} model @returns {Gap[]}
 */
export function operationReadiness(model) {
  if (!isTypescriptPostgres(model)) return [];
  /** @type {Gap[]} */
  const out = [];
  /** @param {Entity} e @param {string} code @param {string} message */
  const gap = (e, code, message) => out.push({ code, severity: 'error', message, entityId: e.id });
  for (const c of model.byKind.contract ?? []) {
    const d = c.data;
    if (!isServedOperation(c)) continue;
    const b = isObj(d.binding) ? d.binding : {};
    if (!nonEmpty(b.method) || !nonEmpty(b.path)) gap(c, 'ready.binding-missing', `Served contract "${c.id}" states no ${[nonEmpty(b.method) ? '' : 'binding.method', nonEmpty(b.path) ? '' : 'binding.path'].filter(Boolean).join(' and ')}, so no route is generated for it.`);
    if (!isObj(d.messages)) gap(c, 'ready.messages-missing', `Served contract "${c.id}" states no messages ({namespace, keyPrefix}): where its texts are kept for translation.`);
    if (!isObj(d.idempotency)) gap(c, 'ready.idempotency-missing', `Served contract "${c.id}" states no idempotency ({mode: required | deferred | not-applicable}).`);
    if (d.tenantScope === 'request' && !hasTenantSource(c)) gap(c, 'ready.tenant-source-missing', `Served contract "${c.id}" is scoped to the request's tenant but says neither which input carries it (tenantInput), what the route or session supplies (binding.suppliedBy), nor where it comes from without an input (tenantFrom).`);
  }
  return out;
}
