// The Spec IR's standard op catalogues (docs/spec-ir.md, section 3.5) and the signature grammar they use.

/**
 * @typedef {{kind: string, optional: boolean, since?: string}} AttrSig
 * @typedef {{name: string, min: number, max: number, regions: number[]|null, attrs: Record<string, AttrSig>, openAttrs: boolean,
 *   result: string, opaque: boolean, sugar: boolean, since: string}} OpSig
 * @typedef {{name: string, version: string, cls: 'core'|'effect'|'capability'|'structure'|'gap', model?: 'lean'|'oracle'|'assumed',
 *   ops: Record<string, string[]>}} DialectSource
 */

export const ATTR_KINDS = ['field', 'fields', 'variant', 'variants', 'uid', 'uids', 'str', 'num', 'int', 'ints', 'bool', 'type', 'types', 'row', 'parts', 'any'];

const SIG_RE = /^([a-z][a-z0-9-]*)\/(\d+)(\+|-\d+)?((?:\s+\{[^}]*\})?)((?:\s+@(?:\*|[a-z][a-z0-9-]*:[a-z0-9|-]+\??))*)(?:\s*:\s*([^!~]*?))?\s*([!~])?$/;

/**
 * Parses one signature: `name/ARITY [{REGIONS}] [@attr:kind[?]]... [@*] [: result] [!|~]`.
 * ARITY is `n`, `n+` or `n-m`; REGIONS is a comma list of parameter counts or `*`; a kind is one of ATTR_KINDS
 * or an enum `a|b|c`; `!` marks an opaque op and `~` a sugar op, defined by its desugaring (desugar in spec-ir.js).
 * @param {string} text @param {string} [since]
 * @returns {OpSig|null}
 */
export function parseSig(text, since = '1.0.0') {
  const m = SIG_RE.exec(text.trim());
  if (!m) return null;
  const min = Number(m[2]);
  const max = m[3] === '+' ? Infinity : m[3] ? Number(m[3].slice(1)) : min;
  if (max < min) return null;
  const rg = m[4].trim();
  /** @type {number[]|null} */
  let regions = [];
  if (rg) {
    const inner = rg.slice(1, -1).trim();
    if (inner === '*') regions = null;
    else {
      const parts = inner.split(',').map((s) => s.trim());
      if (!parts.every((p) => p === '*' || /^\d+$/.test(p))) return null;
      regions = parts.map((p) => (p === '*' ? -1 : Number(p)));
    }
  }
  /** @type {Record<string, AttrSig>} */
  const attrs = {};
  let openAttrs = false;
  for (const a of m[5].trim().split(/\s+/).filter(Boolean)) {
    if (a === '@*') { openAttrs = true; continue; }
    const [, name, kind, opt] = /^@([a-z][a-z0-9-]*):([a-z0-9|-]+)(\?)?$/.exec(a) ?? [];
    if (!name || (!kind.includes('|') && !ATTR_KINDS.includes(kind))) return null;
    attrs[name] = { kind, optional: !!opt };
  }
  return { name: m[1], min, max, regions, attrs, openAttrs, result: (m[6] ?? '').trim(), opaque: m[7] === '!', sugar: m[7] === '~', since };
}

/** Each capability's escape for a host feature its catalogue lacks: opaque, so it counts as library-bound. */
const HOST = 'host/0+ {*} @feature:str @* : dyn !';

const OPT = '@opt:head|link?';

/** @type {DialectSource[]} */
export const STANDARD_DIALECTS = [
  { name: 'core', version: '1.2.0', cls: 'core', ops: {
    '1.0.0': [
      'let/1 {1} : a', 'ite/1 {0,0} : a', 'case/1 {*} @arms:variants? : a', 'call/0+ @fn:uid : a', 'self/0+ : a',
      'fold/2 {2} : b', 'map/1 {1} : list b', 'filter/1 {1} : list a', 'sort-by/1 {1} : list a', 'find/1 {1} : option a',
      'any/1 {1} : bool', 'all/1 {1} : bool', 'flat-map/1 {1} : list b',
      'record/0+ @fields:fields : record', 'get/1 @field:field : a', 'with/2 @field:field : record',
      'variant/0-1 @variant:variant : sum', 'is/1 @variant:variant : bool',
      'some/1 : option a', 'none/0 : option a', 'ok/1 : result a e', 'err/1 : result a e', 'option-or/2 : a',
      'eq/2 : bool', 'ne/2 : bool', 'lt/2 : bool', 'le/2 : bool', 'gt/2 : bool', 'ge/2 : bool',
      'and/2+ : bool', 'or/2+ : bool', 'not/1 : bool',
      'add/2 : n', 'sub/2 : n', 'mul/2 : n', 'div/2 : n', 'rem/2 : n', 'neg/1 : n', 'abs/1 : n', 'min/2+ : n', 'max/2+ : n',
      'rescale/1 @scale:int @rounding:half-even|half-up|down|up|floor|ceiling : dec',
      'concat/2+ : str', 'length/1 : int', 'slice/2-3 : str', 'trim/1 : str', 'split/2 : list str', 'join/2 : str',
      'contains/2 : bool', 'starts-with/2 : bool', 'ends-with/2 : bool', 'replace/3 : str', 'index-of/2 : option int',
      'pad-start/3 : str', 'to-lower-ascii/1 : str', 'to-upper-ascii/1 : str', 'chars/1 : list str',
      'regex-match/2 @flags:str? : bool', 'regex-find/2 @flags:str? : option list str', 'regex-replace/3 @flags:str? : str',
      'format/0+ @template:str : str', 'to-text/1 : str', 'parse-int/1 : option int', 'parse-dec/1 @scale:int : option dec',
      'list/0+ : list a', 'list-get/2 : option a', 'list-len/1 : int', 'take/2 : list a', 'drop/2 : list a', 'append/2 : list a',
      'list-concat/2+ : list a', 'reverse/1 : list a', 'range/2 : list int', 'list-contains/2 : bool',
      'set/0+ : set a', 'set-has/2 : bool', 'set-add/2 : set a', 'set-size/1 : int',
      'map-empty/0 : map k v', 'map-get/2 : option v', 'map-put/3 : map k v', 'map-has/2 : bool', 'map-remove/2 : map k v',
      'map-keys/1 : list k', 'map-values/1 : list v', 'map-size/1 : int',
      'dyn-get/2 : option dyn', 'dyn-has/2 : bool', 'dyn-kind/1 : str',
    ],
    '1.1.0': [
      // UTF-16 code-unit views; length, slice and index-of above count Unicode scalar values.
      'length16/1 : int', 'slice16/2-3 : str', 'code-unit-at/2 : option int', 'index-of16/2-3 : option int', 'from-code-units/1 : str',
      'bytes-length/1 : int', 'bytes-slice/2-3 : bytes', 'bytes-concat/2+ : bytes', 'bytes-at/2 : option int', 'bytes-eq/2 : bool',
      'bytes-from-list/1 : bytes', 'bytes-to-list/1 : list int',
      'utf8-encode/1 : bytes', 'utf8-decode/1 : result str utf8-error', 'utf8-decode-lossy/1 : str',
      'base64-encode/1 : str', 'base64-decode/1 : option bytes', 'base64url-encode/1 @pad:bool? : str', 'base64url-decode/1 : option bytes',
      'hex-encode/1 : str', 'hex-decode/1 : option bytes',
      'f64-add/2 : f64', 'f64-sub/2 : f64', 'f64-mul/2 : f64', 'f64-div/2 : f64', 'f64-rem/2 : f64', 'f64-pow/2 : f64',
      'f64-neg/1 : f64', 'f64-abs/1 : f64', 'f64-sqrt/1 : f64', 'f64-floor/1 : f64', 'f64-ceil/1 : f64', 'f64-trunc/1 : f64',
      'f64-round/1 : f64', 'f64-min/2+ : f64', 'f64-max/2+ : f64',
      'f64-eq/2 : bool', 'f64-lt/2 : bool', 'f64-le/2 : bool', 'f64-same/2 : bool',
      'f64-is-nan/1 : bool', 'f64-is-finite/1 : bool', 'f64-is-integer/1 : bool', 'f64-is-safe-integer/1 : bool',
      'f64-from-int/1 : f64', 'f64-to-int/1 : option int', 'f64-parse/1 : f64', 'f64-to-text/1 : str', 'f64-to-fixed/1 @digits:int : str',
    ],
    // Section 6.3: truthiness, merge, identity, assumptions and the remaining host-language primitives.
    '1.2.0': [
      'id/1 : a', 'truthy/1 : bool', 'truthy-and/2 : a ~', 'truthy-or/2 : a ~', 'when/1 {0} : unit ~',
      'let-rec/1 {1} : a', 'record-merge/1+ @parts:parts : record', 'assume/1 @to:type : a',
      'list-distinct/1 : list a', 'to-lower-unicode/1 : str', 'to-upper-unicode/1 : str',
      'omap-empty/0 : omap k v', 'map-entries/1 : list (k, v)',
      'dyn-is/1 @kind:null|bool|number|string|array|object|host @type:uid? : bool', 'dyn-keys/1 : list str',
    ],
  } },
  { name: 'eff', version: '1.2.0', cls: 'effect', ops: {
    '1.0.0': ['perform/0+ @effect:uid @op:uid : a', 'handle/0 {*} @handler:uid : a', 'clo/0 {*} : fn', 'apply/1+ : a', 'fix/0 {*} : fn',
      'widen/1 @to:type? : a', 'decode/1 @to:type : result a decode-error'],
    '1.1.0': ['while/0 {0,0} : unit', 'for-each/1 {1} : unit', 'break/0 : never', 'continue/0 : never', 'return/0-1 : never'],
    '1.2.0': ['for/1 {1,1,1} : unit', 'switch/1+ {*} @default:int? : unit'],
  } },
  cap('json', 'lean', { '1.0.0': ['decode/1-2 : result a decode-error', 'encode/1 : dyn', 'parse-text/1 : result dyn json-error', 'print-text/1-2 : str', 'schema/0+ @* : schema a'] }),
  cap('time', 'lean', {
    '1.0.0': ['now/0 : instant', 'sleep/1 : unit', 'to-iso/1 : str', 'parse-iso/1 : option instant', 'add-months/2 : instant', 'in-zone/2 : zoned'],
    '1.1.0': ['parse-iso-local/2 : option instant', 'local-zone/0 : zone', 'add/2 : instant', 'diff/2 : duration',
      'to-epoch-ms/1 : int', 'from-epoch-ms/1 : option instant',
      'utc-year/1 : int', 'utc-month/1 : int', 'utc-day/1 : int', 'utc-hour/1 : int', 'utc-minute/1 : int', 'utc-second/1 : int',
      'utc-ms/1 : int', 'utc-weekday/1 : int', 'from-utc-parts/1-7 : option instant'],
    // Timers: a callback region run once after a delay, or repeatedly.
    '1.2.0': ['after/1 {0} : timer', 'every/1 {0} : timer', 'cancel-timer/1 : unit'],
  }, '1.2.0', '1.1.0'),
  cap('random', 'oracle', { '1.0.0': ['uuid-v4/0 : uuid', 'bytes/1 : bytes'], '1.1.0': ['int/2 : int'] }),
  cap('crypto', 'assumed', {
    '1.0.0': ['sha256/1 : bytes', 'hmac/2 @alg:sha256|sha384|sha512? : bytes', 'sign/2 : bytes', 'verify/3 : bool', 'hash-password/1 : str'],
    '1.1.0': ['digest/1 @alg:sha1|sha256|sha384|sha512 : bytes', 'verify-password/2 : bool', 'timing-safe-eq/2 : bool'],
  }),
  { name: 'cap.st', version: '1.2.0', cls: 'capability', model: 'lean', ops: {
    '1.0.0': ['new/1 : ref a', 'get/1 : a', 'set/2 : unit'],
    // Writes into a mutable aggregate held in a ref; each desugars to get, a core update and set.
    '1.2.0': ['same/2 : bool', 'set-field/2 @field:field : unit ~', 'set-key/3 : unit ~', 'delete-key/2 : unit ~', 'push/2+ : unit ~', 'set-add/2 : unit ~'],
  } },
  { name: 'cap.div', version: '1.1.0', cls: 'capability', model: 'lean', ops: { '1.0.0': [] } },
  { name: 'cap.fail', version: '1.2.0', cls: 'capability', model: 'lean', ops: {
    '1.0.0': ['raise/1 : never', 'catch/0 {0,1} : a', 'bracket/0 {0,1,1} : a'],
    '1.2.0': ['error/1-2 : error', 'is-error/1 : bool', 'message/1 : str', 'name/1 : str', 'cause/1 : option dyn'],
  } },
  { name: 'cap.fault', version: '1.1.0', cls: 'capability', model: 'lean', ops: { '1.0.0': ['raise/0-1 @kind:overflow|div-zero|out-of-range|invariant|other : never'] } },
  cap('async', 'lean', {
    '1.0.0': ['par/0 {*} : list a', 'race/0 {*} : a', 'timeout/1 {0} : option a', 'cancel/1 : unit', 'aborted/1 : bool', 'retry/0 {0} @policy:any : a'],
    '1.1.0': ['abort-controller/0 : abort-controller', 'signal-of/1 : signal', 'abort/1-2 : unit', 'abort-reason/1 : option dyn',
      'timeout-signal/1 : signal', 'any-signal/1 : signal', 'on-abort/1 {0} : subscription', 'off-abort/1 : unit',
      'throw-if-aborted/1 : unit', 'abort-error/0-1 : abort-error', 'deferred/0 : deferred a'],
    '1.2.0': ['par-each/1 {1} : list b', 'race-each/1 {1} : b'],
  }, '1.2.0', '1.1.0'),
  cap('persist.rel', 'lean', {
    '1.0.0': ['load/1+ @* : list row', 'first/1+ @* : option row', 'exists/1+ @* : bool', 'insert/1-2 @* : row', 'update/1-3 @* : list row',
      'update-returning/1-3 @* : option row', 'upsert/1-3 @* : row', 'delete/1-2 @* : int', 'commit/1 : unit',
      'tx/0 {0} @isolation:read-committed|repeatable-read|serializable? : a', 'lock/1 @mode:update|share|no-key-update|key-share? @skip-locked:bool? : unit',
      'eq/2 : pred', 'raw/0+ @* : dyn !'],
    // Session context read by row-level security policies, scoped to the transaction or the session.
    '1.1.0': ['set-context/2 @scope:tx|session : unit'],
    // A transaction whose region receives the handle its statements run on.
    '1.2.0': ['transaction/1 {1} @isolation:read-committed|repeatable-read|serializable? : a'],
  }, '1.2.0', '1.1.0'),
  cap('persist.schema', 'lean', { '1.0.0': ['record/0+ @* : record', 'constraint/0+ @* : constraint', 'index/0+ @* : index', 'policy/0+ @* : policy', 'trigger/0+ @* : trigger', 'migration/0+ @* : migration'] }),
  cap('persist.blob', 'lean', { '1.0.0': ['put/2-3 : unit', 'get/1 : option bytes', 'delete/1 : unit', 'presign/1-2 : str'] }),
  cap('messaging', 'lean', { '1.0.0': ['publish/2 : unit', 'send/2 : unit', 'receive/1 : option envelope', 'ack/1 : unit', 'defer/2 : unit'] }),
  cap('http.serve', 'lean', {
    '1.0.0': ['respond/1 @status:int? : response', 'request-header/2 : option str'],
    // A handler's view of its request and response: one part of the request context, and the response status.
    '1.2.0': ['request-part/1 @part:body|params|query|headers|cookie|path|request|store : dyn', 'set-status/2 : unit'],
  }, '1.2.0', '1.1.0'),
  cap('http.client', 'oracle', {
    '1.0.0': ['fetch/1-2 : response', 'read-text/1-2 @max:int? : str', 'discard/1 : unit'],
    '1.1.0': ['status/1 : int', 'ok/1 : bool', 'redirected/1 : bool', 'url/1 : str', 'headers/1 : headers', 'header/2 : option str',
      'header-all/2 : list str', 'header-entries/1 : list (str, str)', 'body-stream/1 : stream bytes', 'read-bytes/1-2 @max:int? : bytes',
      'read-json/1-2 @max:int? : dyn'],
  }),
  cap('identity', 'lean', { '1.0.0': ['current-principal/0 : option principal', 'issue/1-2 : token', 'verify/1 : option principal'] }),
  cap('observe', 'lean', {
    '1.0.0': ['log/1-2 @level:trace|debug|info|warn|error|fatal? : unit', 'span/0-1 {0} @name:str? : a', 'attr/2 : unit', 'count/1-3 : unit'],
    '1.1.0': ['scope/0-1 @name:str @version:str? : scope', 'counter/1-2 @name:str @unit:str? @description:str? : counter',
      'up-down-counter/1-2 @name:str @unit:str? @description:str? : counter',
      'histogram/1-2 @name:str @unit:str? @description:str? @boundaries:any? : histogram', 'gauge/1-2 @name:str @unit:str? : gauge',
      'measure/2-3 : unit', 'record-gauge/2-3 : unit', 'span-open/1-2 @name:str : span', 'span-close/1 : unit',
      'span-attrs/2 : unit', 'span-status/1-2 @code:unset|ok|error : unit', 'span-event/2-3 : unit'],
  }),
  cap('config', 'lean', { '1.0.0': ['read/0-1 @key:str @ty:type? : a'] }),
  cap('stream', 'lean', {
    '1.0.0': ['pull/1 : option a', 'map/1 {1} : stream b', 'chunk/2 : stream list a', 'fold/2 {2} : b'],
    '1.1.0': ['reader/1 : reader a', 'cancel/1-2 : unit'],
    // Generators: generate reifies a region that yields into a stream (an at-most-once handler).
    '1.2.0': ['generate/0 {0} : stream a', 'yield/1 : b', 'yield-all/1 : b', 'each/1 {1} : unit'],
  }, '1.2.0', '1.1.0'),
  cap('i18n', 'lean', { '1.0.0': ['format/1-2 @message:uid? : str', 'plural/2 : str', 'format-number/1-2 : str', 'format-date/1-2 : str', 'lower-locale/2 : str'], '1.1.0': ['upper-locale/2 : str'] }),
  cap('ui.host', 'lean', {
    '1.0.0': ['focus/1 : unit', 'measure/1 : rect', 'observe/1 {1} : subscription', 'navigate/1 : unit', 'storage-get/1 : option str', 'storage-set/2 : unit', 'clipboard/1 : unit', 'define-element/1+ : unit', 'ref/0 : ref'],
    // What a component host must provide beyond rendering: re-render scheduling, per-instance ids, event control.
    '1.2.0': ['schedule-render/0 : unit', 'instance-id/0 : str', 'prevent-default/1 : unit', 'stop-propagation/1 : unit', 'target-value/1 : str', 'target-checked/1 : bool'],
  }, '1.2.0', '1.1.0'),
  cap('ui.context', 'lean', { '1.0.0': ['ask/0 @context:uid : a', 'provide/1 {0} @context:uid : b'] }),
  cap('fs', 'oracle', { '1.0.0': ['read/1 : bytes', 'write/2 : unit'], '1.1.0': ['list/1 : list str', 'exists/1 : bool', 'remove/1 : unit'] }),
  cap('process', 'oracle', { '1.0.0': ['spawn/1-2 : exit-code'], '1.1.0': ['exit/1 : never', 'args/0 : list str', 'cwd/0 : str'] }),
  // WHATWG URL Standard and application/x-www-form-urlencoded: exactly specified, pure, no Lean model yet.
  cap('url', 'assumed', { '1.0.0': [
    'parse/1-2 : result url url-error', 'can-parse/1-2 : bool', 'serialize/1 : str', 'origin/1 : str', 'protocol/1 : str',
    'username/1 : str', 'password/1 : str', 'host/1 : str', 'hostname/1 : str', 'port/1 : str', 'pathname/1 : str', 'search/1 : str',
    'hash/1 : str', 'with/2 @component:protocol|username|password|host|hostname|port|pathname|search|hash : url',
    'search-params/1 : list (str, str)', 'form-parse/1 : list (str, str)', 'form-serialize/1 : str',
    'params-get/2 : option str', 'params-get-all/2 : list str', 'params-has/2 : bool', 'params-set/3 : list (str, str)',
    'params-append/3 : list (str, str)', 'params-delete/2 : list (str, str)', 'params-sort/1 : list (str, str)',
  ] }, '1.0.0'),
  // Object identity for class instances (section 8.1): modelled by elaboration to cap.st refs with a class tag.
  cap('obj', 'lean', { '1.0.0': [
    `new/0+ @class:uid @targs:types? : obj`, 'is/1 @class:uid : bool', 'same/2 : bool', 'get/1 @member:uid : a', 'set/2 @member:uid : unit',
    `invoke/1+ @member:uid ${OPT} @async:bool? : a`, 'super/1+ @member:uid : a',
  ] }, '1.0.0'),
  // 1.2: enumerated value types and the namespaces records live in (section 8.4).
  struct('data', ['record', 'field', 'key', 'reference', 'constraint', 'index', 'policy', 'trigger', 'revision', 'migration'], { '1.2.0': ['enum/0+ @* : enum', 'namespace/0+ @* : namespace'] }),
  { name: 'struct.query', version: '1.2.0', cls: 'structure', ops: {
    '1.0.0': ['query/0+ {*} @* : query', 'scan/0 @record:uid : query', 'join/2 {*} @* : query', 'outer-join/2 {*} @* : query',
      'where/1 {*} @* : query', 'project/1+ @* : query', 'group/1+ @* : query', 'window/1+ @* : query', 'order/1+ @* : query',
      'limit/1-2 : query', 'offset/2 : query', 'distinct/1 : query', 'exists/1 : bool', 'in/2 : bool', 'union/2 @all:bool? : query',
      'intersect/2 : query', 'except/2 : query', 'recursive/2 @* : query', 'lock/1 @* : query', 'upsert/1+ @* : query',
      'insert/1+ @* : query', 'update/1+ @* : query', 'delete/1+ @* : query', 'returning/1+ @* : query',
      'col/0-1 @field:field : a', 'param/0 @param:uid : a', 'json-get/2 : dyn', 'array-contains/2 : bool',
      'count/0-1 : int', 'sum/1 : n', 'min/1 : a', 'max/1 : a', 'avg/1 : n', 'bool-and/1 : bool', 'array-agg/1 : list a', 'json-agg/1 : dyn'],
    // Database-side scalar functions, evaluated by the database inside a query.
    '1.1.0': ['coalesce/1+ : a', 'nullif/2 : option a', 'cast/1 @to:type : b', 'greatest/1+ : a', 'least/1+ : a', 'cond/2+ : a',
      'lower/1 : str', 'upper/1 : str', 'length/1 : int', 'substr/2-3 : str', 'concat/1+ : str', 'trim/1 : str',
      'like/2 @insensitive:bool? : bool', 'position/2 : int', 'replace/3 : str', 'split-part/3 : str',
      'abs/1 : n', 'round/1-2 : n', 'floor/1 : n', 'ceil/1 : n', 'mod/2 : n',
      'now-tx/0 : instant', 'now-stmt/0 : instant', 'interval/1 @unit:microsecond|millisecond|second|minute|hour|day|week|month|year : duration',
      'ts-add/2 : instant', 'ts-sub/2 : instant', 'ts-diff/2 : duration',
      'date-trunc/1 @unit:microsecond|millisecond|second|minute|hour|day|week|month|quarter|year @zone:str? : instant',
      'extract/1 @part:epoch|year|month|day|hour|minute|second|dow|doy : num', 'context/1 : option str'],
    // Builder-chain forms (section 8.4): each takes the query or expression it extends as its first argument.
    '1.2.0': ['select/1-2 @distinct:bool? : query', 'from/2 : query', 'filter/2 : query', 'join-on/3 @kind:inner|left|right|full : query',
      'values/2 : query', 'set/2 : query', 'on-conflict/1-2 @action:nothing|update : query', 'run/1+ : query',
      'cmp/2 @op:eq|ne|lt|le|gt|ge : bool', 'and/0+ : bool', 'or/0+ : bool', 'not/1 : bool', 'is-null/1 @negated:bool? : bool',
      'array-overlaps/2 : bool', 'sort/1 @dir:asc|desc? @nulls:first|last? : a'],
  } },
  struct('http', ['contract', 'route', 'middleware'], { '1.2.0': ['module/0+ {*} @* : module'] }),
  struct('event', ['event', 'payload', 'topic', 'outbox', 'subscription']),
  // The component model's binders and the view's attributes (section 8.3).
  struct('ui', ['component', 'component-hook', 'el', 'text', 'when', 'each', 'use', 'slot'], { '1.2.0': [
    'state/1 {1} : a', 'memo/1 {0,1} : a', 'message/0 {*,1} : a', 'effect/0-1 {0} @phase:passive|layout? : unit',
    'set/2 : unit', 'update/1 {1} : unit', 'on/0 {*} @event:str? @port:uid? : attr', 'attr/1 @name:str : attr',
    'class/0 @classes:uids : attr', 'style/0+ : attr', 'fragment/0 {0} : node',
  ] }),
  struct('config', ['env', 'secret']),
  struct('mach', ['machine', 'state', 'transition']),
  struct('i18n', ['catalogue', 'message']),
  struct('infra', ['resource', 'output']),
  { name: 'struct.style', version: '1.2.0', cls: 'structure', ops: {
    '1.0.0': ['sheet/0+ {*} @* : sheet', 'token/0+ @* : token', 'theme/0+ @* : theme', 'rule/0+ {*} @* : rule', 'at-rule/0+ {*} @* : rule', 'raw/0+ @* : rule !'],
    '1.2.0': ['decl/0-1 @property:str @value:str? : decl'],
  } },
  // Classes as records of closures over an identity (section 8.1).
  { name: 'struct.class', version: '1.0.0', cls: 'structure', ops: { '1.0.0': [
    'class/0+ {*} @extends:str? @abstract:bool? @* : class', 'field/0-1 @field:field @static:bool? @private:bool? : member',
    'ctor/0 {*} : member', 'method/0 {*} @static:bool? @private:bool? @kind:method|getter|setter? : member',
  ] } },
  // Source a lifter could not raise, inside a declaration: always its own unit, tier unrepresented (section 9.2).
  { name: 'gap', version: '1.0.0', cls: 'gap', ops: { '1.0.0': ['unraised/0+ {*} @construct:str @lines:int : a'] } },
];

/** Attributes added to existing ops after the op itself: [since, dialect, op, attribute lines]. */
export const ATTR_ADDITIONS = /** @type {Array<[string, string, string, string]>} */ ([
  ['1.2.0', 'core', 'get', OPT], ['1.2.0', 'core', 'dyn-get', OPT], ['1.2.0', 'core', 'list-get', OPT], ['1.2.0', 'core', 'map-get', OPT],
  ['1.2.0', 'core', 'call', `${OPT} @async:bool? @spread:ints? @targs:types?`],
  ['1.2.0', 'eff', 'apply', `${OPT} @async:bool? @spread:ints? @targs:types?`],
  ['1.2.0', 'core', 'list', '@spread:ints?'],
  ['1.2.0', 'core', 'lt', '@order:scalar|code-unit?'], ['1.2.0', 'core', 'le', '@order:scalar|code-unit?'],
  ['1.2.0', 'core', 'gt', '@order:scalar|code-unit?'], ['1.2.0', 'core', 'ge', '@order:scalar|code-unit?'],
  ['1.2.0', 'core', 'sort-by', '@order:scalar|code-unit?'],
  ['1.2.0', 'eff', 'clo', '@row:row?'], ['1.2.0', 'eff', 'fix', '@row:row?'],
]);

/** Named input domains a `domain` means may use (section 9.3); a plugin's own are namespaced `plugin:name`. */
export const STANDARD_DOMAINS = {
  'iso-instant-text': 'the string is in one of the forms cap.time.parse-iso accepts',
  'no-index-keys': 'the object has no array-index keys, so ECMA-262 own-key order is insertion order',
  'safe-int': 'the number is an integer of magnitude at most 2^53 - 1, so f64 and int arithmetic agree on it',
};

/**
 * @param {string} id @param {'lean'|'oracle'|'assumed'} model @param {Record<string, string[]>} ops
 * @param {string} [version] @param {string} [hostSince] the version that added the host escape
 * @returns {DialectSource}
 */
function cap(id, model, ops, version = '1.1.0', hostSince = version) {
  const withHost = { ...ops };
  withHost[hostSince] = [...(withHost[hostSince] ?? []), HOST];
  return { name: `cap.${id}`, version, cls: 'capability', model, ops: withHost };
}

/**
 * A structure dialect whose 1.0 ops are declarations with open attributes, plus later typed ops.
 * @param {string} id @param {string[]} names @param {Record<string, string[]>} [later] @returns {DialectSource}
 */
function struct(id, names, later = {}) {
  const versions = Object.keys(later);
  return { name: `struct.${id}`, version: versions.length ? versions[versions.length - 1] : '1.1.0', cls: 'structure',
    ops: { '1.0.0': names.map((n) => `${n}/0+ {*} @* : ${n}`), ...later } };
}
