// Fixtures of relational storage and operation declarations (EX-35): a small shop generated as TypeScript over
// Postgres, with tables in two partitions, row policies, column overrides and served operations, and for each rule
// a mutation that breaks exactly that rule once.

const v1 = { schemaVersion: 1, changes: [{ version: 1, description: 'First shape.' }] };
const tenantPolicy = [{ name: 'tenant_scope', kind: 'tenant-scope', field: 'tenant-id' }];

/**
 * The shop. `generation: 'rust'` keeps every storage convention but targets rust without storage, so the readiness
 * rules of relational storage and operation declarations do not apply.
 * @param {(d: any) => void} [mutate] @param {{generation?: 'typescript' | 'rust'}} [opts]
 */
export function spec(mutate = () => {}, { generation = 'typescript' } = {}) {
  const d = {
    exegra: '0.1',
    system: {
      id: 'shop', name: 'Shop',
      generation: {
        target: generation === 'typescript' ? 'typescript' : 'rust', ...(generation === 'typescript' ? { storage: 'postgres' } : {}),
        gateway: { prefix: '/api' }, errorKinds: { invalid: 422, not_found: 404 }, errorKind: 'invalid',
        storageNaming: { table: 'snake', column: 'snake', index: '{table}_{columns}_idx' },
        storageTypes: { uuid: 'uuid', string: 'text', timestamp: 'timestamptz', bool: 'boolean', i32: 'integer', i64: 'bigint', json: 'jsonb', bytes: 'bytea' },
        partitions: [{ name: 'tenant', perTenant: true }, { name: 'control' }],
        rowPolicyKinds: [
          { name: 'tenant-scope', using: "{column} = current_setting('app.tenant_id')::uuid" },
          { name: 'flag-or-setting', using: '{column} or current_setting({setting})::boolean', params: ['setting'] },
        ],
      },
    },
    components: [
      { id: 'orders', name: 'Orders', category: 'computational' },
      { id: 'db', name: 'Database', category: 'storage' },
    ],
    types: [
      { id: 'tenant-id', name: 'Tenant id', kind: 'id', repr: 'uuid' },
      { id: 'order-id', name: 'Order id', kind: 'id', repr: 'uuid' },
      { id: 'order-line-id', name: 'Order line id', kind: 'id', repr: 'uuid' },
      { id: 'money', name: 'Money', kind: 'scalar', repr: 'string', codeName: 'MoneyAmount' },
      // An untagged union in a contract input (EX-38): an exact price or a range, written without a tag.
      { id: 'price-filter', name: 'Price filter', kind: 'union', encoding: { tag: 'untagged' },
        variants: [{ name: 'Exact', newtype: true, fields: [{ name: 'price', type: 'money' }] }, { name: 'Range', fields: [{ name: 'min', type: 'money' }, { name: 'max', type: 'money' }] }] },
      { id: 'order-line-status', name: 'Order line status', kind: 'enum', values: ['open', 'void'] },
      { id: 'line-summary', name: 'Line summary', kind: 'struct', wireCase: 'camelCase', fields: [{ name: 'line-id', type: 'order-line-id' }, { name: 'unit-price', type: 'money' }] },
    ],
    records: [
      { id: 'tenant', name: 'Tenant', owner: 'db', key: ['id'], ...v1,
        storage: { table: 'tenants', namespace: 'control', partition: 'control' },
        fields: [{ name: 'id', type: 'tenant-id' }, { name: 'name', type: 'string' }] },
      { id: 'order', name: 'Order', owner: 'db', key: ['id'], ...v1,
        storage: { namespace: 'orders', partition: 'tenant', rowPolicies: structuredClone(tenantPolicy) },
        fields: [
          { name: 'id', type: 'order-id' },
          { name: 'tenant-id', type: 'tenant-id', refersTo: 'tenant', onDelete: 'no-action' },
          { name: 'created-at', type: 'timestamp', column: { default: { kind: 'now' } } },
        ],
        unique: [['tenant-id', 'id']],
        indexes: [{ fields: ['tenant-id', { field: 'created-at', order: 'desc' }] }] },
      { id: 'order-line', name: 'Order line', owner: 'db', key: ['id'], ...v1,
        storage: {
          table: 'order_lines', namespace: 'orders', partition: 'tenant', rowPolicies: structuredClone(tenantPolicy),
          checks: [{ name: 'order_lines_qty_check', expression: 'qty > 0' }, { field: 'price', expression: "price ~ '^[0-9]+[.][0-9]{2}$'" }],
          uniqueNames: { 'tenant-id,id': 'order_lines_tenant_key' },
        },
        fields: [
          { name: 'id', type: 'order-line-id', column: { default: { kind: 'random-uuid' } } },
          { name: 'tenant-id', type: 'tenant-id', refersTo: 'tenant', onDelete: 'restrict' },
          { name: 'order-id', type: 'order-id', refersTo: 'order', referenceScope: ['tenant-id'], onDelete: 'cascade', column: { foreignKeyName: 'order_lines_order_fk' } },
          { name: 'qty', type: 'i32', constraints: { min: 1, max: 1000 }, column: { default: { kind: 'literal', value: 1 } } },
          { name: 'price', type: 'money', column: { type: 'numeric(18,2)' } },
          { name: 'status', type: 'order-line-status' },
          { name: 'note', type: 'string', optional: true, constraints: { trimmed: true, minLength: 1, maxLength: 200 }, column: { name: 'note_text' } },
          { name: 'tags', type: 'list<string>' },
          { name: 'product-sku', type: 'string', refersTo: 'product', referenceScope: ['tenant-id'], refersToFields: ['tenant-id', 'sku'], onDelete: 'restrict', onUpdate: 'cascade' },
        ],
        unique: [['tenant-id', 'id']],
        indexes: [{ name: 'order_lines_open_idx', fields: ['order-id'], where: "status <> 'void'" }] },
      // Identity, generated and array columns, a gin and an expression index, and a parameterised restrictive policy
      // for one database role (EX-38).
      { id: 'product', name: 'Product', owner: 'db', key: ['id'], ...v1,
        storage: { namespace: 'orders', partition: 'tenant', rowPolicies: [
          ...structuredClone(tenantPolicy),
          { name: 'visible_only', kind: 'flag-or-setting', field: 'visible', params: { setting: "'app.show_hidden'" }, mode: 'restrictive', roles: ['app_user'], for: 'select' },
        ] },
        fields: [
          { name: 'id', type: 'i64', column: { identity: 'by-default' } },
          { name: 'tenant-id', type: 'tenant-id', refersTo: 'tenant', onDelete: 'restrict' },
          { name: 'sku', type: 'string' },
          { name: 'name', type: 'string' },
          { name: 'visible', type: 'bool' },
          { name: 'search-name', type: 'string', column: { generated: { sql: 'lower(name)' } } },
          { name: 'labels', type: 'list<string>', column: { array: true } },
          { name: 'grid', type: 'list<list<i64>>', column: { array: true } },
        ],
        unique: [['tenant-id', 'sku']],
        indexes: [{ name: 'product_name_lower_idx', fields: [{ expression: 'lower(name)' }] }, { fields: ['labels'], method: 'gin' }] },
      { id: 'audit-entry', name: 'Audit entry', owner: 'db', key: ['id'], ...v1,
        storage: { namespace: 'control', partition: 'control' },
        codeName: 'AuditRecord',
        fields: [{ name: 'id', type: 'i64' }, { name: 'line-id', type: 'order-line-id' }, { name: 'at', type: 'timestamp' }, { name: 'digest', type: 'bytes', optional: true }] },
    ],
    capabilities: [
      { id: 'orders-read', name: 'Read orders', core: true },
      { id: 'orders-write', name: 'Write orders', core: true },
      { id: 'orders-for-others', name: 'Place orders for others', core: true },
      { id: 'tenants-suspend', name: 'Suspend a tenant', core: true },
      { id: 'tenants-admin', name: 'Administer tenants', core: true },
    ],
    roles: [
      { id: 'clerk', name: 'Clerk', level: 'tenant', holders: ['person', 'agent'], capabilities: ['orders-read', 'orders-write', 'orders-for-others'] },
      { id: 'platform-service', name: 'Platform service', level: 'platform', holders: ['service'], capabilities: ['orders-read', 'orders-write', 'tenants-suspend', 'tenants-admin'] },
    ],
    contracts: [
      { id: 'list-order-lines', name: 'List order lines', realisation: 'hand', ref: 'H-12', implementedBy: 'orders',
        postconditions: ['Returns the lines of the order in the request tenant.'],
        readOnly: true, exposure: 'public', tenantScope: 'request', tenantInput: 'tenant-id',
        binding: { protocol: 'http', method: 'GET', path: '/api/orders/:order-id/lines', operation: 'listOrderLines', catalogId: 'orders.lines.list', tags: ['orders'], tool: 'list_order_lines', suppliedBy: { 'tenant-id': 'route' } },
        surfaces: { kinds: ['http', 'tool'], paired: true },
        idempotency: { mode: 'not-applicable' },
        messages: { namespace: 'operations/orders', keyPrefix: 'listOrderLines' },
        auth: { anyOf: [{ scheme: 'session', requires: ['orders-read'] }, { scheme: 'delegation', requires: ['orders-read'] }], description: 'A signed-in clerk or an agent acting for one.' },
        inputs: [{ name: 'tenant-id', type: 'tenant-id' }, { name: 'order-id', type: 'order-id' }, { name: 'price', type: 'option<price-filter>' }],
        outputs: [{ name: 'lines', type: 'list<line-summary>' }],
        errors: [{ name: 'order-not-found', kind: 'not_found', code: 'ORDERS_NOT_FOUND' }, { name: 'cursor-invalid', kind: 'invalid', code: 'ORDERS_CURSOR_INVALID', messageKey: 'errors.cursorInvalid' }] },
      { id: 'add-order-line', name: 'Add an order line', realisation: 'generated', implementedBy: 'orders',
        exposure: 'internal', tenantScope: 'request',
        binding: { protocol: 'http', method: 'POST', path: '/internal/order-lines', operation: 'addOrderLine', catalogId: 'orders.lines.add', tool: 'add_order_line', suppliedBy: { 'tenant-id': 'session' } },
        idempotency: { mode: 'required', key: 'request-key' },
        messages: { namespace: 'operations/orders', keyPrefix: 'addOrderLine' },
        auth: { anyOf: [{ scheme: 'session', requires: ['orders-write'] }, { scheme: 'service', requires: ['orders-write'] }] },
        inputs: [{ name: 'tenant-id', type: 'tenant-id' }, { name: 'order-id', type: 'order-id' }, { name: 'qty', type: 'i32' }, { name: 'request-key', type: 'string' }],
        outputs: [{ name: 'line-id', type: 'order-line-id' }],
        errors: [{ name: 'qty-invalid', code: 'ORDERS_QTY_INVALID' }] },
      // Admitted by membership alone (EX-38): any signed-in principal, and any member of the request's tenant.
      { id: 'current-principal', name: 'Who am I', realisation: 'generated', implementedBy: 'orders',
        readOnly: true, exposure: 'public', tenantScope: 'none',
        binding: { protocol: 'http', method: 'GET', path: '/api/me', operation: 'currentPrincipal' },
        surfaces: { kinds: ['http'] },
        idempotency: { mode: 'not-applicable' }, messages: { namespace: 'operations/orders', keyPrefix: 'currentPrincipal' },
        auth: { scheme: 'session', membership: 'authenticated' },
        outputs: [{ name: 'principal-id', type: 'string' }] },
      { id: 'count-open-lines', name: 'Count open lines', realisation: 'generated', implementedBy: 'orders',
        readOnly: true, exposure: 'public', tenantScope: 'request', tenantInput: 'tenant-id',
        binding: { protocol: 'http', method: 'GET', path: '/api/orders/open-count', operation: 'countOpenLines', suppliedBy: { 'tenant-id': 'session' } },
        idempotency: { mode: 'not-applicable' }, messages: { namespace: 'operations/orders', keyPrefix: 'countOpenLines' },
        auth: { anyOf: [{ scheme: 'session', membership: 'tenant' }, { scheme: 'delegation', membership: 'tenant', requires: ['orders-read'] }] },
        inputs: [{ name: 'tenant-id', type: 'tenant-id' }], outputs: [{ name: 'count', type: 'i64' }] },
      // A token-only public write with no principal; a tenant from the session with a row read policy; a tenant
      // looked up from another input; acting for another principal; a platform operation on one tenant admitted by
      // either of two service capabilities (EX-38).
      { id: 'accept-invitation', name: 'Accept an invitation', realisation: 'generated', implementedBy: 'orders',
        exposure: 'public', tenantScope: 'none',
        binding: { protocol: 'http', method: 'POST', path: '/api/invitations/accept', operation: 'acceptInvitation' },
        idempotency: { mode: 'not-applicable' }, messages: { namespace: 'operations/orders', keyPrefix: 'acceptInvitation' },
        auth: { scheme: 'anonymous', membership: 'none', tokenInput: 'token', justification: 'The one-time invitation token is the credential.' },
        inputs: [{ name: 'token', type: 'string' }], outputs: [{ name: 'accepted', type: 'bool' }] },
      { id: 'list-products', name: 'List products', realisation: 'generated', implementedBy: 'orders',
        readOnly: true, exposure: 'public', tenantScope: 'request', tenantFrom: { source: 'session' },
        binding: { protocol: 'http', method: 'GET', path: '/api/products', operation: 'listProducts' },
        idempotency: { mode: 'not-applicable' }, messages: { namespace: 'operations/orders', keyPrefix: 'listProducts' },
        auth: { scheme: 'session', membership: 'tenant' },
        rowAccess: [{ record: 'product', kind: 'flag-or-setting', field: 'visible', params: { setting: "'app.show_hidden'" } }],
        outputs: [{ name: 'skus', type: 'list<string>' }] },
      { id: 'void-order-line', name: 'Void an order line', realisation: 'generated', implementedBy: 'orders',
        exposure: 'internal', tenantScope: 'request', tenantFrom: { source: 'lookup', input: 'line-id', record: 'order-line', field: 'tenant-id' },
        binding: { protocol: 'http', method: 'POST', path: '/internal/order-lines/void', operation: 'voidOrderLine' },
        idempotency: { mode: 'deferred' }, messages: { namespace: 'operations/orders', keyPrefix: 'voidOrderLine' },
        auth: { scheme: 'service', requires: ['orders-write'] },
        inputs: [{ name: 'line-id', type: 'order-line-id' }] },
      { id: 'place-order', name: 'Place an order', realisation: 'generated', implementedBy: 'orders',
        exposure: 'internal', tenantScope: 'request', tenantInput: 'tenant-id',
        binding: { protocol: 'http', method: 'POST', path: '/internal/orders', operation: 'placeOrder', suppliedBy: { 'tenant-id': 'session' } },
        idempotency: { mode: 'required' }, messages: { namespace: 'operations/orders', keyPrefix: 'placeOrder' },
        auth: { scheme: 'session', requires: ['orders-write'] },
        actsFor: { input: 'owner-id', onBehalfRequires: ['orders-for-others'] },
        inputs: [{ name: 'tenant-id', type: 'tenant-id' }, { name: 'owner-id', type: 'option<uuid>' }], outputs: [{ name: 'order-id', type: 'order-id' }] },
      { id: 'suspend-tenant', name: 'Suspend a tenant', realisation: 'generated', implementedBy: 'orders',
        exposure: 'internal', tenantScope: 'platform', tenantInput: 'tenant-id',
        binding: { protocol: 'http', method: 'POST', path: '/internal/tenants/suspend', operation: 'suspendTenant' },
        idempotency: { mode: 'not-applicable' }, messages: { namespace: 'operations/orders', keyPrefix: 'suspendTenant' },
        auth: { anyOf: [{ scheme: 'service', requires: ['tenants-suspend'] }, { scheme: 'service', requires: ['tenants-admin'] }] },
        inputs: [{ name: 'tenant-id', type: 'tenant-id' }] },
      { id: 'price-line', name: 'Price a line', realisation: 'generated', implementedBy: 'orders', exposure: 'local',
        auth: { scheme: 'in-process' }, inputs: [{ name: 'qty', type: 'i32' }], outputs: [{ name: 'price', type: 'money' }] },
    ],
    quotas: [{ id: 'q-accept', scope: 'source-address', contract: 'accept-invitation', limit: 10, window: '1 min', onExceed: 'throttle', heldBy: 'orders' }],
    audits: [
      { id: 'order-line-added', action: 'order.line.added', contract: 'add-order-line', record: 'audit-entry', immutability: 'append-only',
        capture: [{ field: 'line-id', from: 'response.line-id' }, { field: 'at', from: 'time' }] },
    ],
  };
  mutate(d);
  return JSON.stringify(d, null, 2);
}

/** @param {any[]} list @param {string} id */
export const get = (list, id) => list.find((e) => e.id === id);
/** @param {any} d @param {string} id */
const rec = (d, id) => get(d.records, id);
/** @param {any} d @param {string} id */
const con = (d, id) => get(d.contracts, id);
/** @param {any} d @param {string} id @param {string} name */
const field = (d, id, name) => rec(d, id).fields.find((/** @type {any} */ f) => f.name === name);

/**
 * Each consistency rule, a mutation that breaks it exactly once, and the code it reports. They apply with or
 * without the generation switch.
 * @type {[string, string, (d: any) => void][]}
 */
export const STORAGE_FIXTURES = [
  ['a name template with an unknown placeholder', 'generation.storage-naming', (d) => { d.system.generation.storageNaming.index = '{table}_{field}_idx'; }],
  ['a storage type keyed by something that is not a type', 'generation.storage-types', (d) => { d.system.generation.storageTypes.widget = 'text'; }],
  ['a partition declared twice', 'generation.partitions', (d) => { d.system.generation.partitions.push({ name: 'control' }); }],
  ['a row policy kind declared twice', 'generation.row-policy-kinds', (d) => { d.system.generation.rowPolicyKinds.push({ name: 'tenant-scope', using: 'true' }); }],
  ['a record in an undeclared partition', 'record.storage-partition', (d) => { rec(d, 'audit-entry').storage.partition = 'archive'; }],
  ['a row policy of an undeclared kind', 'record.row-policy', (d) => { rec(d, 'order').storage.rowPolicies[0].kind = 'owner-only'; }],
  ['a row policy whose kind reads {column} without a field', 'record.row-policy', (d) => { delete rec(d, 'order').storage.rowPolicies[0].field; }],
  ['a check with neither a name nor a field', 'record.storage-check', (d) => { delete rec(d, 'order-line').storage.checks[1].field; }],
  ['column.check on a field that is not an enum', 'record.column', (d) => { field(d, 'order-line', 'qty').column.check = false; }],
  ['a literal default without a value', 'record.column', (d) => { delete field(d, 'order-line', 'qty').column.default.value; }],
  ['a foreign key name on a field that refers to nothing', 'record.column', (d) => { field(d, 'order-line', 'note').column.foreignKeyName = 'fk_note'; }],
  ['a unique name for a set the record does not have', 'record.unique-name', (d) => { rec(d, 'order-line').storage.uniqueNames = { 'order-id,id': 'order_lines_order_key' }; }],
  ['an index entry in an unknown order', 'record.index-field', (d) => { rec(d, 'order').indexes[0].fields[1].order = 'up'; }],
  ['a reference scope naming a field the referred record lacks', 'record.reference-scope', (d) => { field(d, 'order-line', 'order-id').referenceScope = ['qty']; }],
  ['a minLength above the maxLength', 'record.field-constraints', (d) => { field(d, 'order-line', 'note').constraints.minLength = 300; }],
  ['finite on a text field', 'record.field-constraints', (d) => { field(d, 'order-line', 'note').constraints.finite = true; }],
  ['two records stored in one table', 'record.table-duplicate', (d) => { rec(d, 'order-line').storage.table = 'order'; }],
];

/**
 * The storage rules of EX-38, each broken once.
 * @type {[string, string, (d: any) => void][]}
 */
export const STORAGE_FIXTURES_38 = [
  ['onUpdate on a field that refers to nothing', 'record.on-update', (d) => { field(d, 'product', 'sku').onUpdate = 'cascade'; }],
  ['onUpdate set-null on a required field', 'record.on-update', (d) => { field(d, 'order-line', 'product-sku').onUpdate = 'set-null'; }],
  ['referred fields that are not a unique set', 'record.refers-to-fields', (d) => { field(d, 'order-line', 'product-sku').refersToFields = ['tenant-id', 'name']; }],
  ['referred fields of the wrong count', 'record.refers-to-fields', (d) => { field(d, 'order-line', 'product-sku').refersToFields = ['sku']; }],
  ['column.array on a field that is not a list', 'record.column', (d) => { field(d, 'product', 'sku').column = { array: true }; }],
  ['an identity column of text', 'record.column', (d) => { field(d, 'product', 'sku').column = { identity: 'always' }; }],
  ['an identity column with a default', 'record.column', (d) => { field(d, 'product', 'id').column.default = { kind: 'literal', value: 1 }; }],
  ['a generated column without its SQL', 'record.column', (d) => { field(d, 'product', 'search-name').column.generated = { sql: ' ', stored: true }; }],
  ['an expression index without a name', 'record.index', (d) => { delete rec(d, 'product').indexes[0].name; }],
  ['an index entry with both an expression and a field', 'record.index-field', (d) => { rec(d, 'product').indexes[0].fields[0].field = 'name'; }],
  ['a row policy kind parameter declared twice', 'generation.row-policy-kinds', (d) => { d.system.generation.rowPolicyKinds[1].params = ['setting', 'setting']; }],
  ['a row policy kind reading an undeclared parameter', 'generation.row-policy-kinds', (d) => { d.system.generation.rowPolicyKinds[1].using = '{column} or {other}'; }],
  ['a row policy without a parameter its kind declares', 'record.row-policy', (d) => { delete rec(d, 'product').storage.rowPolicies[1].params; }],
  ['a row policy parameter with an empty value', 'record.row-policy', (d) => { rec(d, 'product').storage.rowPolicies[1].params.setting = ''; }],
  ['a row policy for no roles', 'record.row-policy', (d) => { rec(d, 'product').storage.rowPolicies[1].roles = []; }],
];

/** @type {[string, string, (d: any) => void][]} */
export const OPERATION_FIXTURES = [
  ['a tenant input that is not an input', 'contract.tenant-input', (d) => { con(d, 'list-order-lines').tenantInput = 'shop'; }],
  ['a tenant input on a contract not scoped to the request', 'contract.tenant-input', (d) => { con(d, 'list-order-lines').tenantScope = 'none'; }],
  ['an agent tool name used twice', 'contract.binding-tool', (d) => { con(d, 'add-order-line').binding.tool = 'list_order_lines'; }],
  ['an agent tool name with a space', 'contract.binding-tool', (d) => { con(d, 'add-order-line').binding.tool = 'add order line'; }],
  ['an idempotency key with mode deferred', 'contract.idempotency', (d) => { con(d, 'add-order-line').idempotency.mode = 'deferred'; }],
  ['an idempotency key that is not an input', 'contract.idempotency', (d) => { con(d, 'add-order-line').idempotency.key = 'idem'; }],
  ['a catalog id used twice', 'contract.catalog-id', (d) => { con(d, 'add-order-line').binding.catalogId = 'orders.lines.list'; }],
  ['an error message namespace without a key', 'contract.error-message', (d) => { con(d, 'add-order-line').errors[0].messageNamespace = 'errors/orders'; }],
  ['a wire case on an enum type', 'type.wire-case', (d) => { get(d.types, 'order-line-status').wireCase = 'snake_case'; }],
  ['two errors with one code', 'contract.error-code', (d) => { con(d, 'list-order-lines').errors[1].code = 'ORDERS_NOT_FOUND'; }],
  ['anyOf with a single admission', 'contract.auth-structured', (d) => { con(d, 'list-order-lines').auth.anyOf.pop(); }],
  ['a scheme beside anyOf', 'contract.auth-structured', (d) => { con(d, 'list-order-lines').auth.scheme = 'session'; }],
  ['a public contract one of whose admissions is the service credential', 'auth.service-public', (d) => { con(d, 'list-order-lines').auth.anyOf[1] = { scheme: 'service', requires: ['orders-read'] }; }],
  ['an admission that requires no capability', 'capability.required', (d) => { delete con(d, 'add-order-line').auth.anyOf[1].requires; }],
  ['an admission that requires an unknown capability', 'capability.unknown', (d) => { con(d, 'add-order-line').auth.anyOf[1].requires = ['orders-delete']; }],
];

/**
 * Admission by membership (EX-38): each rule broken once.
 * @type {[string, string, (d: any) => void][]}
 */
export const MEMBERSHIP_FIXTURES = [
  ['membership on the service scheme', 'contract.auth-structured', (d) => { con(d, 'add-order-line').auth.anyOf[1].membership = 'tenant'; }],
  ['a membership that is not a known value', 'contract.auth-structured', (d) => { con(d, 'current-principal').auth.membership = 'anyone'; }],
  ['tenant membership on a contract not scoped to the request', 'auth.membership', (d) => { con(d, 'current-principal').auth.membership = 'tenant'; }],
  ['tenant membership with no tenant source', 'auth.membership', (d) => { const c = con(d, 'count-open-lines'); delete c.tenantInput; delete c.binding.suppliedBy; delete c.auth.anyOf[1].membership; delete c.implementedBy; }],
  ['an admission with neither requires nor membership', 'capability.required', (d) => { delete con(d, 'count-open-lines').auth.anyOf[0].membership; }],
];

/**
 * The operation and authorization rules of EX-38, each broken once.
 * @type {[string, string, (d: any) => void][]}
 */
export const OPERATION_FIXTURES_38 = [
  ['membership none on a session', 'contract.auth-structured', (d) => { con(d, 'current-principal').auth.membership = 'none'; }],
  ['membership tenant on an anonymous admission', 'contract.auth-structured', (d) => { con(d, 'accept-invitation').auth.membership = 'tenant'; }],
  ['a token input that is not an input', 'auth.token-input', (d) => { con(d, 'accept-invitation').auth.tokenInput = 'code'; }],
  ['a token input the session supplies', 'auth.token-input', (d) => { con(d, 'accept-invitation').binding.suppliedBy = { token: 'session' }; }],
  ['an anonymous public write with neither a token nor csrf', 'auth.public-write', (d) => { delete con(d, 'accept-invitation').auth.tokenInput; }],
  ['a tenant from the session beside a tenant input', 'contract.tenant-from', (d) => { const c = con(d, 'list-products'); c.tenantInput = 'tenant-id'; c.inputs = [{ name: 'tenant-id', type: 'tenant-id' }]; }],
  ['a tenant from the session with an anonymous admission', 'contract.tenant-from', (d) => { con(d, 'list-products').auth = { anyOf: [{ scheme: 'session', membership: 'tenant' }, { scheme: 'anonymous', membership: 'none' }] }; d.quotas.push({ id: 'q-list', scope: 'source-address', contract: 'list-products', limit: 60, window: '1 min', onExceed: 'throttle', heldBy: 'orders' }); }],
  ['a tenant looked up from a field the record lacks', 'contract.tenant-from', (d) => { con(d, 'void-order-line').tenantFrom.field = 'shop-id'; }],
  ['a tenant looked up by an input of another type', 'contract.tenant-from', (d) => { con(d, 'void-order-line').inputs[0].type = 'order-id'; }],
  ['surfaces listing a tool that is not bound', 'contract.surfaces', (d) => { con(d, 'current-principal').surfaces.kinds = ['http', 'tool']; }],
  ['a bound tool the surfaces do not list', 'contract.surfaces', (d) => { con(d, 'current-principal').binding.tool = 'current_principal'; }],
  ['paired surfaces of one kind', 'contract.surfaces', (d) => { con(d, 'current-principal').surfaces.paired = true; }],
  ['row access of an undeclared kind', 'contract.row-access', (d) => { con(d, 'list-products').rowAccess[0].kind = 'owner-only'; }],
  ['row access without the parameter its kind declares', 'contract.row-access', (d) => { delete con(d, 'list-products').rowAccess[0].params; }],
  ['acting for a principal named by no input', 'contract.acts-for', (d) => { con(d, 'place-order').actsFor.input = 'customer-id'; }],
  ['acting for others with an unknown capability', 'ref.unresolved', (d) => { con(d, 'place-order').actsFor.onBehalfRequires = ['orders-impersonate']; }],
];

/**
 * Code names of types and records (EX-38), each rule broken once.
 * @type {[string, string, (d: any) => void][]}
 */
export const CODE_NAME_FIXTURES = [
  ['a code name that is not an identifier', 'entity.code-name', (d) => { get(d.types, 'money').codeName = 'Money-Amount'; }],
  ['a code name that is the mechanical name of another record', 'entity.code-name', (d) => { rec(d, 'audit-entry').codeName = 'Order'; }],
];

/**
 * Each readiness rule of target typescript with storage postgres, a mutation that leaves exactly that gap, and its
 * code.
 * @type {[string, string, (d: any) => void][]}
 */
export const READINESS_FIXTURES = [
  ['a record without a namespace', 'ready.storage-namespace-missing', (d) => { delete rec(d, 'tenant').storage.namespace; }],
  ['a record without a partition', 'ready.storage-partition-missing', (d) => { delete rec(d, 'audit-entry').storage.partition; }],
  ['a per-tenant record without a row policy', 'ready.row-policy-missing', (d) => { delete rec(d, 'order').storage.rowPolicies; }],
  ['a field whose type maps to no column type', 'ready.column-type-unresolved', (d) => { delete d.system.generation.storageTypes.i32; }],
  ['a served contract without a path', 'ready.binding-missing', (d) => { delete con(d, 'add-order-line').binding.path; }],
  ['a served contract without messages', 'ready.messages-missing', (d) => { delete con(d, 'add-order-line').messages; }],
  ['a served contract without idempotency', 'ready.idempotency-missing', (d) => { delete con(d, 'list-order-lines').idempotency; }],
  ['a request-scoped contract with no tenant source', 'ready.tenant-source-missing', (d) => { delete con(d, 'add-order-line').binding.suppliedBy; }],
];
