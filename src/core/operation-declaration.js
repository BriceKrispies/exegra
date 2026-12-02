// Operation declarations: the facts a service framework declares for each served contract beyond its types and
// auth (EX-35): the input that carries the tenant (tenantInput), the agent-tool name (binding.tool), idempotency,
// the message namespace, and stable error codes. The consistency rules are errors, always on; the readiness rules
// apply only when system.generation sets target typescript and storage postgres.
// docs/model-and-format.md#operation-declarations. Pure and deterministic.

import { isTypescriptPostgres } from './relational-storage.js';

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */
/** @typedef {import('./types.js').Diagnostic} Diagnostic */
/** @typedef {{code: string, severity: 'error' | 'info', message: string, entityId: string}} Gap */

/** An agent tool name, as MCP allows it. */
const TOOL_RE = /^[A-Za-z0-9_-]{1,64}$/;
/** A catalog id: dotted segments. */
const CATALOG_RE = /^[A-Za-z0-9_-]+(.[A-Za-z0-9_-]+)*$/;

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
 * True when a contract says where the tenant of its request comes from: the input that carries it (tenantInput) or
 * an input the route or session supplies (binding.suppliedBy).
 * @param {Entity} c
 */
export function hasTenantSource(c) {
  const d = c.data;
  return d.tenantInput !== undefined || (isObj(d.binding) && isObj(d.binding.suppliedBy) && Object.keys(d.binding.suppliedBy).length > 0);
}

/**
 * The consistency rules of operation declarations.
 * @param {Model} model @returns {Diagnostic[]}
 */
export function checkOperationDeclarations(model) {
  /** @type {Diagnostic[]} */
  const out = [];
  /** @param {string} code @param {Entity} e @param {string} message @param {(string|number)[]} [sub] */
  const err = (code, e, message, sub = []) => out.push({ code, severity: 'error', message, entityId: e.id, loc: e.loc, path: [...e.path, ...sub] });
  /** @type {Map<string, Entity>} */
  const tools = new Map();
  /** @type {Map<string, Entity>} */
  const catalog = new Map();
  for (const c of model.byKind.contract ?? []) {
    const d = c.data;
    const inputs = inputNames(c);

    if (d.tenantInput !== undefined) {
      if (!inputs.has(d.tenantInput)) err('contract.tenant-input', c, `Contract "${c.id}" says input ${JSON.stringify(d.tenantInput)} carries the tenant, but has no input of that name.`, ['tenantInput']);
      if (d.tenantScope !== 'request') err('contract.tenant-input', c, `Contract "${c.id}" names a tenantInput but its tenantScope is ${d.tenantScope === undefined ? 'not stated' : `"${d.tenantScope}"`}; only a contract scoped to the request's tenant (request) takes one.`, ['tenantInput']);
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
    if (d.tenantScope === 'request' && !hasTenantSource(c)) gap(c, 'ready.tenant-source-missing', `Served contract "${c.id}" is scoped to the request's tenant but says neither which input carries it (tenantInput) nor what the route or session supplies (binding.suppliedBy).`);
  }
  return out;
}
