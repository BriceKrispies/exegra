import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  validateModule, classifyDecl, classifyUnits, census, standardRegistry, registerPack, validatePack, addOpaqueOp, parseSig,
  validateProfile, validateSpelling, resolveForm, resolveLayout, spellingFacts, locateSite, SPEC_IR_VERSION, desugar, deriveOpUid,
} from '../../src/core/spec-ir.js';
import { STANDARD_DIALECTS } from '../../src/core/spec-ir-catalogue.js';

// The Spec IR container (docs/spec-ir.md) on an invented shop and lending library.

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const DOC = fs.readFileSync(path.join(ROOT, 'docs', 'spec-ir.md'), 'utf8');
/** The json blocks of one section of docs/spec-ir.md, in order. @param {string} heading */
const docJson = (heading) => {
  const start = DOC.indexOf(`\n${heading}`);
  assert.ok(start >= 0, `${heading} is in the doc`);
  const level = heading.split(' ')[0];
  const rest = DOC.slice(start + 1);
  const end = rest.slice(heading.length).search(new RegExp(`\\n#{1,${level.length}} `));
  const section = end < 0 ? rest : rest.slice(0, end + heading.length);
  return [...section.matchAll(/```json\n([\s\S]*?)```/g)].map((m) => JSON.parse(m[1]));
};

const PDF_PACK = {
  pack: 'lib.ts.pdf-render', version: '2.0.0', plugin: 'ts', package: { name: 'pdf-render', range: '^2' }, types: ['Document'],
  entries: [{ sig: 'new-document/0 : foreign pdf-render.Document', symbol: 'new Document' }, { sig: 'text/1-2 : unit', symbol: 'Document.text' }, { sig: 'end/0 : unit', symbol: 'Document.end' }],
};
/** @returns {Map<string, any>} */
function reg() {
  const r = standardRegistry();
  assert.deepEqual(registerPack(r, /** @type {any} */ (PDF_PACK)), []);
  r.set('low.imp', { name: 'low.imp', version: '1.0.0', cls: 'low' });
  return r;
}
const registry = reg();

const ORDER = { k: 'named', ref: 'u-00000000f001' };
const ref = (/** @type {string} */ u) => ({ ref: u });

/** A module with one declaration of each tier. */
function shop() {
  return {
    ir: '1.0.0', uid: 'u-000000000001', path: 'shop/orders',
    dialects: { core: '1.0.0', eff: '1.0.0', 'cap.persist.rel': '1.0.0', 'cap.time': '1.0.0', 'cap.fail': '1.0.0', 'cap.crypto': '1.0.0', 'struct.http': '1.0.0', 'lib.ts.pdf-render': '2.0.0' },
    imports: [{ module: 'u-0000000000e0', names: ['u-00000000f001', 'u-00000000f002'] }],
    decls: [
      { kind: 'fn', uid: 'u-000000000010', params: [{ uid: 'u-000000000a10', ty: ORDER }], ret: { k: 'dec', scale: 2 }, row: { effects: [] },
        body: { params: [], body: [{ op: 'core.fold', args: [ref('u-000000000a10'), { lit: '0.00' }],
          regions: [{ params: [{ uid: 'u-000000000b10', ty: { k: 'dec', scale: 2 } }, { uid: 'u-000000000b11', ty: { k: 'var', name: 'line' } }],
            body: [{ op: 'core.add', args: [ref('u-000000000b10'), { op: 'core.get', args: [ref('u-000000000b11')], attrs: { field: 'u-00000000f002' } }] }] }] }] } },
      { kind: 'fn', uid: 'u-000000000011', params: [{ uid: 'u-000000000a11', ty: { k: 'uuid' } }], ret: { k: 'option', of: ORDER },
        row: { effects: ['cap.persist.rel', 'cap.time', 'cap.fail'] },
        body: { params: [], body: [{ op: 'cap.time.now' }, { op: 'cap.persist.rel.update', args: [ref('u-000000000a11')] }, { op: 'cap.fail.raise', args: [{ lit: 'not-found' }] }] } },
      { kind: 'fn', uid: 'u-000000000012', params: [{ uid: 'u-000000000a12', ty: { k: 'bytes' } }], ret: { k: 'str' }, row: { effects: [] },
        body: { params: [], body: [{ op: 'cap.crypto.hmac', args: [ref('u-000000000a12'), ref('u-000000000a12')] }] } },
      { kind: 'fn', uid: 'u-000000000013', params: [{ uid: 'u-000000000a13', ty: ORDER }], ret: { k: 'foreign', binding: 'pdf-render.Document' },
        row: { effects: ['lib.ts.pdf-render'] },
        body: { params: [], body: [{ op: 'lib.ts.pdf-render.new-document' }, { op: 'lib.ts.pdf-render.text', args: [ref('u-000000000a13')] }, { op: 'lib.ts.pdf-render.end' }, { op: 'core.concat', args: [ref('u-000000000a13'), { lit: '.pdf' }] }] } },
      { kind: 'fn', uid: 'u-000000000014', params: [], ret: { k: 'unit' }, row: { effects: ['cap.persist.rel'] },
        body: { params: [], body: [{ op: 'cap.persist.rel.raw', args: [{ lit: 'refresh materialized view order_stats' }] }] } },
      { kind: 'struct', uid: 'u-000000000015', dialect: 'struct.http', entity: 'route',
        body: [{ op: 'struct.http.route', attrs: { method: 'POST', path: '/orders/:id/ship', handler: 'u-000000000011' } }] },
      { kind: 'foreign', uid: 'u-000000000016', ty: { k: 'fn', params: [], ret: { k: 'dyn' }, row: { effects: [] } }, row: { effects: [] },
        contract: { examples: [] }, anchor: { path: 'src/client.ts', locator: '/statements/4', hash: 'sha256:00' }, because: 'meta-object-protocol' },
    ],
  };
}
const codes = (/** @type {any[]} */ f) => f.map((x) => x.code);
/** A one-function module over the given dialects. @param {Record<string, string>} dialects @param {any[]} body @param {any} [extra] */
const fnModule = (dialects, body, extra = {}) => ({
  ir: SPEC_IR_VERSION, uid: 'u-0000000000c0', path: 'library/loans', dialects, imports: [],
  decls: [{ kind: 'fn', uid: 'u-0000000000c1', params: [{ uid: 'u-0000000000c2', ty: { k: 'str' } }], ret: { k: 'unit' }, row: { effects: [] }, body: { params: [], body } }],
  ...extra,
});

// @evidence spec-ir-container-shape
test('a well-formed module validates and the example in docs/spec-ir.md validates too', () => {
  assert.deepEqual(validateModule(shop(), registry), []);
  const [example] = docJson('### 3.1');
  assert.deepEqual(validateModule(example), []);
});

// @evidence spec-ir-container-shape
test('malformed containers are refused with a precise code', () => {
  const m = shop();
  m.ir = '2.0.0';
  m.decls[1].uid = 'u-000000000010';
  /** @type {any} */ (m.decls[6]).because = 'too-hard';
  m.decls[0].body.body[0].args.push({ ref: 'order.lines' });
  m.dialects['cap.time'] = '1.4.0';
  const got = codes(validateModule(m, registry));
  for (const c of ['spec-ir.version', 'spec-ir.uid-duplicate', 'spec-ir.foreign', 'spec-ir.ref']) assert.ok(got.includes(c), `${c} in ${got}`);
  assert.equal(got.filter((c) => c === 'spec-ir.version').length, 2, 'the container and a dialect newer than the registry');
});

// @evidence spec-ir-store-rejects-low-ops
test('the store refuses a low op or an unregistered dialect or a dialect missing from the header', () => {
  const leaky = shop();
  leaky.decls[0].body.body.push({ op: 'low.imp.while', args: [ref('u-000000000a10')] });
  assert.deepEqual(codes(validateModule(leaky, registry)), ['spec-ir.low-op']);

  const nested = shop();
  nested.decls[0].body.body[0].regions[0].body.push(/** @type {any} */ ({ op: 'low.js.typeof' }));
  assert.deepEqual(codes(validateModule(nested, registry)), ['spec-ir.dialect-unknown'], 'low.js is not registered here');

  const header = shop();
  header.dialects['low.imp'] = '1.0.0';
  assert.deepEqual(codes(validateModule(header, registry)), ['spec-ir.low-op']);

  const undeclared = shop();
  delete (/** @type {any} */ (undeclared.dialects))['cap.time'];
  const got = codes(validateModule(undeclared, registry));
  assert.ok(got.length > 0 && got.every((c) => c === 'spec-ir.dialect-undeclared'), String(got));
});

// @evidence spec-ir-tiers-from-store
test('each declaration gets its tier from the stored IR alone', () => {
  const m = shop();
  const tiers = m.decls.map((d) => classifyDecl(d, registry));
  assert.deepEqual(tiers.map((t) => t.tier), ['neutral', 'neutral', 'neutral', 'library-bound', 'library-bound', 'neutral', 'foreign']);
  assert.deepEqual(tiers.map((t) => t.modelled), [true, true, false, false, false, true, false], 'crypto is assumed, so its user is neutral but not modelled');
  assert.equal(tiers[3].bindingDensity, 0.75, 'three of four ops call the binding: a thin wrapper');

  const backed = { kind: 'binding', uid: 'u-000000000020', pack: 'lib.ts.pdf-render', symbol: 'eq', ty: { k: 'bool' }, row: { effects: [] }, means: { op: 'cap.persist.rel.eq' } };
  assert.equal(classifyDecl(backed, registry).tier, 'neutral');
  assert.equal(classifyDecl({ ...backed, means: undefined }, registry).tier, 'library-bound');

  const lines = { 'u-000000000010': 14, 'u-000000000011': 22, 'u-000000000012': 9, 'u-000000000013': 31, 'u-000000000014': 6, 'u-000000000015': 12, 'u-000000000016': 18 };
  const c = census([m], registry, lines);
  assert.deepEqual(c.lines, { neutral: 57, 'library-bound': 37, foreign: 18, unrepresented: 0 });
  assert.equal(c.total, 112);
  assert.equal(c.modelled, 48);
  assert.equal(c.thinWrapper, 37, 'the pdf renderer and the raw-SQL function: opaque ops count like binding calls');
});

// @evidence spec-ir-op-catalogues
test('every standard catalogue line parses and ops are checked against their catalogue', () => {
  for (const d of STANDARD_DIALECTS) for (const [since, sigs] of Object.entries(d.ops)) for (const s of sigs) assert.ok(parseSig(s, since), `${d.name}: ${s}`);
  const r = standardRegistry();
  for (const d of r.values()) if (d.cls === 'capability' && !['cap.st', 'cap.div', 'cap.fail', 'cap.fault'].includes(d.name)) assert.equal(d.ops?.get('host')?.opaque, true, `${d.name}.host`);
  assert.deepEqual(parseSig('fold/2 {2} : b'), { name: 'fold', min: 2, max: 2, regions: [2], attrs: {}, openAttrs: false, result: 'b', opaque: false, sugar: false, since: '1.0.0' });
  assert.equal(parseSig('bad/2-1'), null);
  assert.equal(parseSig('x/1 @a:nonsense'), null);

  const D = { core: '1.1.0', 'cap.time': '1.1.0', 'struct.query': '1.1.0' };
  const p = ref('u-0000000000c2');
  assert.deepEqual(validateModule(fnModule(D, [{ op: 'core.length16', args: [p] }, { op: 'cap.time.utc-year', args: [{ op: 'cap.time.now' }] }])), []);
  const cases = [
    [{ op: 'core.frobnicate', args: [p] }, 'spec-ir.op-unknown'],
    [{ op: 'core.concat', args: [p] }, 'spec-ir.op-arity'],
    [{ op: 'core.fold', args: [p, p], regions: [{ params: [], body: [] }] }, 'spec-ir.op-regions'],
    [{ op: 'core.fold', args: [p, p] }, 'spec-ir.op-regions'],
    [{ op: 'core.rescale', args: [p], attrs: { scale: 2 } }, 'spec-ir.op-attrs'],
    [{ op: 'core.rescale', args: [p], attrs: { scale: 2, rounding: 'sideways' } }, 'spec-ir.op-attrs'],
    [{ op: 'core.trim', args: [p], attrs: { locale: 'tr' } }, 'spec-ir.op-attrs'],
    [{ op: 'struct.query.date-trunc', args: [p], attrs: { unit: 'fortnight' } }, 'spec-ir.op-attrs'],
  ];
  for (const [op, code] of cases) assert.deepEqual(codes(validateModule(fnModule(D, [op]))), [code], JSON.stringify(op));

  const old = fnModule({ core: '1.0.0' }, [{ op: 'core.length16', args: [p] }]);
  assert.deepEqual(codes(validateModule(old)), ['spec-ir.version'], 'length16 arrived in core 1.1.0');

  const route = shop();
  route.decls[5].entity = 'webhook';
  assert.deepEqual(codes(validateModule(route, registry)), ['spec-ir.op-unknown']);

  const bare = standardRegistry();
  bare.set('lib.ts.bare', { name: 'lib.ts.bare', version: '1.0.0', cls: 'binding' });
  assert.deepEqual(codes(validateModule(fnModule({ 'lib.ts.bare': '1.0.0' }, [{ op: 'lib.ts.bare.call' }]), bare)), ['spec-ir.op-unknown'], 'a pack without a catalogue accepts no ops');
});

// @evidence spec-ir-query-scalars-and-context
test('database-side scalar functions and the session-context op are in the catalogue', () => {
  const D = { 'struct.query': '1.1.0', 'cap.persist.rel': '1.1.0' };
  const p = ref('u-0000000000c2');
  const body = [
    { op: 'struct.query.coalesce', args: [p, { lit: 'none' }] },
    { op: 'struct.query.ts-add', args: [{ op: 'struct.query.now-stmt' }, { op: 'struct.query.interval', args: [{ lit: 30 }], attrs: { unit: 'second' } }] },
    { op: 'struct.query.date-trunc', args: [{ op: 'struct.query.now-tx' }], attrs: { unit: 'day' } },
    { op: 'struct.query.cast', args: [p], attrs: { to: { k: 'int' } } },
    { op: 'cap.persist.rel.set-context', args: [{ lit: 'app.member' }, p], attrs: { scope: 'tx' } },
  ];
  assert.deepEqual(validateModule(fnModule(D, body)), []);
  assert.deepEqual(codes(validateModule(fnModule(D, [{ op: 'cap.persist.rel.set-context', args: [p, p], attrs: { scope: 'forever' } }]))), ['spec-ir.op-attrs']);
  assert.deepEqual(codes(validateModule(fnModule(D, [{ op: 'cap.persist.rel.set-context', args: [p, p] }]))), ['spec-ir.op-attrs'], 'the scope is required');
  assert.deepEqual(codes(validateModule(fnModule({ ...D, 'cap.persist.rel': '1.0.0' }, [{ op: 'cap.persist.rel.set-context', args: [p, p], attrs: { scope: 'tx' } }]))), ['spec-ir.version']);
  assert.equal(classifyDecl(fnModule(D, body).decls[0]).tier, 'neutral');
});

// @evidence spec-ir-member-refs-checked
test('field and variant references must name a declared or imported member', () => {
  const loan = { k: 'record', fields: [{ uid: 'u-0000000000f1', ty: { k: 'instant' } }, { uid: 'u-0000000000f2', ty: { k: 'sum', variants: [{ uid: 'u-0000000000f3', ty: { k: 'unit' } }] } }] };
  const m = fnModule({ core: '1.0.0' }, [
    { op: 'core.get', args: [ref('u-0000000000c2')], attrs: { field: 'u-0000000000f1' } },
    { op: 'core.is', args: [ref('u-0000000000c2')], attrs: { variant: 'u-0000000000f3' } },
    { op: 'core.record', args: [{ lit: 1 }], attrs: { fields: ['u-0000000000f1'] } },
  ]);
  m.decls.unshift(/** @type {any} */ ({ kind: 'type', uid: 'u-0000000000d0', params: [], ty: loan }));
  assert.deepEqual(validateModule(m), []);

  const bad = structuredClone(m);
  bad.decls[1].body.body[0].attrs.field = 'u-00000000dead';
  bad.decls[1].body.body[1].attrs.variant = 'u-0000000000f1';
  bad.decls[1].body.body[2].attrs.fields = ['u-0000000000f1', 'u-00000000beef'];
  assert.deepEqual(codes(validateModule(bad)), ['spec-ir.field-unknown', 'spec-ir.variant-unknown', 'spec-ir.field-unknown'], 'a field uid is not a variant');

  const viaImport = structuredClone(bad);
  viaImport.imports = [{ module: 'u-0000000000e1', names: ['u-00000000dead', 'u-00000000beef'] }];
  assert.deepEqual(codes(validateModule(viaImport)), ['spec-ir.variant-unknown']);
});

// @evidence spec-ir-binding-packs-as-data
test('binding packs are data: validated and registered and read by the classifier per entry', () => {
  const [es] = docJson('### 9.3');
  const r = standardRegistry();
  assert.deepEqual(registerPack(r, es), [], 'the pack in docs/spec-ir.md registers');

  const D = { 'lib.ts.es': '1.1.0', core: '1.1.0' };
  const p = ref('u-0000000000c2');
  const use = (/** @type {string} */ name, n = 1) => fnModule(D, [{ op: `lib.ts.es.${name}`, args: Array(n).fill(p) }]).decls[0];
  assert.deepEqual(validateModule(fnModule(D, [{ op: 'lib.ts.es.number', args: [p] }]), r), []);
  assert.deepEqual(codes(validateModule(fnModule(D, [{ op: 'lib.ts.es.number', args: [p, p] }]), r)), ['spec-ir.op-arity']);
  assert.deepEqual(codes(validateModule(fnModule(D, [{ op: 'lib.ts.es.nope' }]), r)), ['spec-ir.op-unknown']);

  assert.deepEqual([classifyDecl(use('number'), r).tier, classifyDecl(use('number'), r).modelled], ['neutral', true], 'exact means to core');
  assert.deepEqual([classifyDecl(use('url-new'), r).tier, classifyDecl(use('url-new'), r).modelled], ['neutral', false], 'exact means to cap.url, which is assumed');
  assert.equal(classifyDecl(use('date-parse'), r).tier, 'library-bound', 'a domain means stays library-bound until the domain is shown');
  assert.equal(classifyDecl(use('structured-clone'), r).tier, 'library-bound', 'unbacked');
  const lifted = fnModule({ 'cap.time': '1.0.0' }, [{ op: 'cap.time.parse-iso', args: [p] }]);
  assert.deepEqual(validateModule(lifted), []);
  assert.equal(classifyDecl(lifted.decls[0]).tier, 'neutral', 'where the lifter showed the domain it stores the meant op');

  const broken = {
    pack: 'lib.cs.es', version: '1', plugin: 'ts', package: { name: 'x' },
    entries: [
      { sig: 'a/1 : f64', symbol: 'A', means: { op: 'core.nothing', fidelity: 'exact' } },
      { sig: 'b/1 : f64', symbol: 'B', means: { op: 'core.f64-parse', fidelity: 'roughly' } },
      { sig: 'c/1 : f64', symbol: 'C', means: { op: 'cap.time.parse-iso', fidelity: 'domain' } },
      { sig: 'd/3 : f64', symbol: 'D', means: { op: 'core.f64-parse', fidelity: 'exact' } },
      { sig: 'd/1 : f64', symbol: 'D2' },
      { sig: 'e/1 : f64', symbol: 'E', means: { op: 'core.f64-parse', fidelity: 'exact', domain: 'all' } },
      { sig: 'not a signature', symbol: 'F' },
    ],
  };
  const f = validatePack(broken);
  assert.ok(f.every((x) => x.code === 'spec-ir.pack'));
  assert.deepEqual(f.map((x) => x.path), ['plugin', 'version', 'package', 'entries/0/means/op', 'entries/1/means/fidelity', 'entries/2/means/domain',
    'entries/3/means/op', 'entries/4/sig', 'entries/5/means/domain', 'entries/6/sig']);
  assert.ok(registerPack(standardRegistry(), /** @type {any} */ (broken)).length > 0);
});

// @evidence spec-ir-opaque-ops
test('a capability-specific opaque op is registered per capability and counts as library-bound', () => {
  const r = standardRegistry();
  const sig = addOpaqueOp(r, 'cap.observe', 'span-link/2 : unit');
  assert.equal(sig.opaque, true);
  assert.throws(() => addOpaqueOp(r, 'core', 'x/0'), /not a registered capability/);
  assert.throws(() => addOpaqueOp(r, 'cap.observe', 'span-link/2'), /already/);
  const p = ref('u-0000000000c2');
  const m = fnModule({ 'cap.observe': '1.1.0' }, [{ op: 'cap.observe.span-link', args: [p, p] }, { op: 'cap.observe.attr', args: [p, p] }]);
  assert.deepEqual(validateModule(m, r), []);
  const t = classifyDecl(m.decls[0], r);
  assert.deepEqual([t.tier, t.bindingDensity], ['library-bound', 0.5]);
  const host = fnModule({ 'cap.time': '1.1.0' }, [{ op: 'cap.time.host', attrs: { feature: 'high-resolution-clock' } }]);
  assert.deepEqual(validateModule(host), []);
  assert.equal(classifyDecl(host.decls[0]).tier, 'library-bound', 'the generic host escape is opaque');
  assert.deepEqual(codes(validateModule(fnModule({ 'cap.time': '1.1.0' }, [{ op: 'cap.time.host' }]))), ['spec-ir.op-attrs'], 'host names its feature');
});

// @evidence spec-ir-unit-tiers
test('tiers attach to outlined closures and members and statements and owned lines sum to the total', () => {
  const r = standardRegistry();
  assert.deepEqual(registerPack(r, /** @type {any} */ ({ pack: 'lib.ts.carrier', version: '1.0.0', plugin: 'ts', package: { name: 'carrier', range: '^3' }, entries: [{ sig: 'book/1 : str', symbol: 'book' }] })), []);
  const p = ref('u-0000000000c2');
  const clo = (/** @type {string} */ uid, /** @type {any[]} */ body) => ({ op: 'eff.clo', uid, regions: [{ params: [], body }] });
  // A factory of three closures; only ship calls the unbacked carrier library.
  const factory = fnModule({ core: '1.0.0', eff: '1.0.0', 'lib.ts.carrier': '1.0.0', 'cap.http.client': '1.1.0' }, [
    { op: 'core.record', uid: 'u-0000000000a0', attrs: { fields: ['u-0000000000e3', 'u-0000000000e4', 'u-0000000000e5'] }, args: [
      clo('u-0000000000a1', [{ op: 'core.concat', args: [p, p] }]),
      clo('u-0000000000a2', [{ op: 'lib.ts.carrier.book', args: [p] }, { op: 'core.trim', args: [p] }]),
      clo('u-0000000000a3', [{ op: 'cap.http.client.status', args: [{ op: 'cap.http.client.fetch', args: [p] }] }]),
    ] },
  ], { imports: [{ module: 'u-0000000000e2', names: ['u-0000000000e3', 'u-0000000000e4', 'u-0000000000e5'] }] });
  factory.decls[0].row = { effects: ['lib.ts.carrier', 'cap.http.client'] };
  assert.deepEqual(validateModule(factory, r), []);
  const lines = { 'u-0000000000c1': 100, 'u-0000000000a1': 40, 'u-0000000000a2': 30, 'u-0000000000a3': 20 };

  const units = classifyUnits(factory.decls[0], r, lines);
  assert.deepEqual(units.map((u) => [u.uid, u.kind, u.tier, u.ownLines, u.modelled]), [
    ['u-0000000000c1', 'decl', 'neutral', 10, true],
    ['u-0000000000a1', 'closure', 'neutral', 40, true],
    ['u-0000000000a2', 'closure', 'library-bound', 30, false],
    ['u-0000000000a3', 'closure', 'neutral', 20, false],
  ], 'the lib row label and the oracle capability are explained by the closures, not the factory');
  assert.equal(units[2].bindingDensity, 0.5);

  const byUnit = census([factory], r, lines);
  assert.deepEqual(byUnit.lines, { neutral: 70, 'library-bound': 30, foreign: 0, unrepresented: 0 });
  assert.equal(byUnit.total, 100);
  assert.equal(byUnit.modelled, 50);
  const byDecl = census([factory], r, lines, { granularity: 'decl' });
  assert.deepEqual(byDecl.lines, { neutral: 0, 'library-bound': 100, foreign: 0, unrepresented: 0 }, 'one library call taints the whole declaration');

  // A statement outlined in a plain body, and a member that is not a closure.
  const stmt = fnModule({ core: '1.0.0', 'lib.ts.carrier': '1.0.0' }, [
    { op: 'lib.ts.carrier.book', uid: 'u-0000000000b1', args: [p] },
    { op: 'core.record', attrs: { fields: ['u-0000000000e3', 'u-0000000000e4'] }, args: [{ op: 'lib.ts.carrier.book', uid: 'u-0000000000b2', args: [p] }, { op: 'core.trim', args: [p] }] },
  ], { imports: [{ module: 'u-0000000000e2', names: ['u-0000000000e3', 'u-0000000000e4'] }] });
  assert.deepEqual(validateModule(stmt, r), []);
  const su = classifyUnits(stmt.decls[0], r, { 'u-0000000000c1': 12, 'u-0000000000b1': 3, 'u-0000000000b2': 2 });
  assert.deepEqual(su.map((u) => [u.kind, u.tier, u.ownLines]), [['decl', 'neutral', 7], ['statement', 'library-bound', 3], ['member', 'library-bound', 2]]);

  // An outlined op without a line count is not a unit; a signature foreign type stays on the declaration.
  const sig = structuredClone(stmt);
  sig.decls[0].ret = /** @type {any} */ ({ k: 'foreign', binding: 'carrier.Label' });
  const sg = classifyUnits(sig.decls[0], r, { 'u-0000000000c1': 12, 'u-0000000000b1': 3 });
  assert.deepEqual(sg.map((u) => [u.kind, u.tier, u.ownLines]), [['decl', 'library-bound', 9], ['statement', 'library-bound', 3]]);
});

// @evidence spec-ir-unrepresented-tier
test('lifter gaps are their own tier distinct from foreign', () => {
  const m = shop();
  /** @type {any} */ (m).unrepresented = [{ uid: 'u-000000000099', anchor: { path: 'src/orders.ts', locator: '/statements/9', hash: 'sha256:01' }, construct: 'decorator', lines: 7 }];
  assert.deepEqual(validateModule(m, registry), []);
  const c = census([m], registry, { 'u-000000000016': 18 });
  assert.equal(c.lines.unrepresented, 7);
  assert.equal(c.lines.foreign, 18, 'foreign is unchanged');
  assert.equal(c.total, c.lines.neutral + c.lines['library-bound'] + 18 + 7);
  assert.equal(c.reports.find((x) => x.uid === 'u-000000000099')?.tier, 'unrepresented');

  /** @type {any} */ (m).unrepresented = [{ uid: 'u-000000000010', anchor: { path: 'x' }, lines: 0 }, 'gap'];
  assert.deepEqual(codes(validateModule(m, registry)), ['spec-ir.uid-duplicate', 'spec-ir.unrepresented', 'spec-ir.unrepresented', 'spec-ir.unrepresented', 'spec-ir.unrepresented']);
});

// @evidence spec-ir-spelling-sidecar
test('the spelling sidecar holds deviations from a profile of formatter layout and defaults and local rules', () => {
  const [example] = docJson('### 3.1');
  const [profile, sidecar] = docJson('### 10.2');
  assert.deepEqual(validateProfile(profile), []);
  assert.deepEqual(validateSpelling(sidecar, { module: example, profile }), [], 'the sidecar in docs/spec-ir.md is valid against its module and profile');
  assert.deepEqual(spellingFacts(sidecar), { names: 4, deviations: 1, layout: 1, residue: 0, rules: 0, bindings: 0, total: 2 }, 'names are counted apart from density');

  const fold = locateSite(example, 'u-7a13c0de5f21', 'body/0');
  assert.equal(fold?.op, 'core.fold');
  assert.equal(locateSite(example, 'u-7a13c0de5f21', 'body/0/regions/0/body/0/args/1')?.parent, 'core.add');
  assert.equal(locateSite(example, 'u-7a13c0de5f21', 'body/4'), null);

  // Rule specificity: the more specific rule wins, then the default, then the formatter.
  const p = { ...profile, rules: [...profile.rules, { when: { op: 'core.fold', in: 'eff.clo', kind: 'fn' }, form: 'fold', value: 'while' }] };
  assert.equal(resolveForm(p, 'fold', { op: 'core.fold', kind: 'fn', ancestors: ['eff.clo'] }), 'while');
  assert.equal(resolveForm(p, 'fold', { op: 'core.fold', kind: 'const', ancestors: ['eff.clo'] }), 'for-of');
  assert.equal(resolveForm(p, 'fold', { op: 'core.fold', kind: 'fn', ancestors: [] }), 'reduce');
  assert.equal(resolveForm(p, 'ternary', { op: 'core.ite' }), undefined);

  const redundant = structuredClone(sidecar);
  redundant.deviations.push({ at: 'u-7a13c0de5f21', path: 'body/0', form: 'quote', value: 'double' });
  redundant.layout.push({ at: 'u-00000000beef', kind: 'blank' });
  redundant.colour = 'blue';
  assert.deepEqual(codes(validateSpelling(redundant, { module: example, profile })), ['spelling.format', 'spelling.redundant', 'spelling.anchor']);
  assert.deepEqual(codes(validateSpelling(sidecar, { module: example, profile: { ...profile, version: '2.0.0' } })), ['spelling.profile']);
  assert.deepEqual(codes(validateSpelling({ ...sidecar, ext: { 'ts:jsx-pragma': 'classic' } }, { module: example, profile })), [], 'extensions live under ext');

  const badProfile = { ...profile, rules: [{ when: { colour: 'red' }, form: 'fold', value: 'x' }], theme: 'dark' };
  delete (/** @type {any} */ (badProfile)).formatter;
  assert.deepEqual(codes(validateProfile(badProfile)), ['spelling.profile', 'spelling.profile', 'spelling.profile']);
});

// Spec IR 1.2 (docs/spec-ir.md, sections 3.4, 6.3, 8.1 to 8.3, 9.2, 9.3 and 10.3), on a lending library and a todo list.

const P = ref('u-0000000000c2');
const region = (/** @type {any[]} */ body = [], /** @type {any[]} */ params = []) => ({ params, body });
const intP = (/** @type {string} */ uid) => ({ uid, ty: { k: 'int' } });
const LOAN = { kind: 'type', uid: 'u-0000000000d0', params: [], ty: { k: 'record', fields: [{ uid: 'u-0000000000f1', ty: { k: 'instant' } }, { uid: 'u-0000000000f2', ty: { k: 'option', of: { k: 'str' } }, optional: true }] } };
/** @param {Record<string, string>} D @param {any[]} body @param {any} [extra] @returns {any} */
const withLoan = (D, body, extra) => { const m = fnModule(D, body, extra); m.decls.unshift(/** @type {any} */ (structuredClone(LOAN))); return m; };
/** @param {any} v */
const isPlain = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** Every op name in a module. @param {any} x @param {string[]} [acc] @returns {string[]} */
const opsIn = (x, acc = []) => { if (Array.isArray(x)) x.forEach((y) => opsIn(y, acc)); else if (isPlain(x)) { if (typeof x.op === 'string') acc.push(x.op); Object.values(x).forEach((y) => opsIn(y, acc)); } return acc; };

// @evidence spec-ir-1-2-catalogue
test('the 1.2 catalogue holds truthiness and merge and optional chaining and loops and switch and errors and assumptions', () => {
  const D = { core: '1.2.0', eff: '1.2.0', 'cap.fail': '1.2.0' };
  const sw = (/** @type {any} */ attrs, n = 3) => ({ op: 'eff.switch', args: [P, { lit: 'lent' }, { lit: 'lost' }], attrs, regions: Array.from({ length: n }, () => region([{ op: 'eff.break' }])) });
  const body = [
    { op: 'core.truthy', args: [P] },
    { op: 'core.get', args: [P], attrs: { field: 'u-0000000000f2', opt: 'head' } },
    { op: 'core.record-merge', args: [P, { lit: '2030-01-01T00:00:00Z' }, { lit: 'shelf' }, { lit: 3 }], attrs: { parts: ['...', 'u-0000000000f1', '[]'] } },
    { op: 'core.list', args: [P, P], attrs: { spread: [0] } },
    { op: 'core.lt', args: [P, P], attrs: { order: 'code-unit' } },
    { op: 'core.call', args: [P], attrs: { fn: 'u-0000000000c1', opt: 'head', async: true, targs: [{ k: 'str' }] } },
    sw({ default: 2 }),
    { op: 'eff.for', args: [{ lit: 0 }], regions: [
      region([{ op: 'core.lt', args: [ref('u-0000000000a1'), { lit: 10 }] }], [intP('u-0000000000a1')]),
      region([{ op: 'eff.continue' }], [intP('u-0000000000a2')]),
      region([{ op: 'core.add', args: [ref('u-0000000000a3'), { lit: 1 }] }], [intP('u-0000000000a3')]),
    ] },
    { op: 'core.let-rec', args: [{ op: 'eff.clo', regions: [region([{ op: 'eff.apply', args: [ref('u-0000000000a4')] }])] }], regions: [region([{ op: 'core.id', args: [ref('u-0000000000a4')] }], [{ uid: 'u-0000000000a4', ty: { k: 'var', name: 'f' } }])] },
    { op: 'cap.fail.is-error', args: [P] }, { op: 'cap.fail.message', args: [P] }, { op: 'cap.fail.error', args: [{ lit: 'overdue' }] },
    { op: 'core.assume', args: [P], attrs: { to: { k: 'str' } } },
    { op: 'core.list-distinct', args: [P] }, { op: 'core.to-lower-unicode', args: [P] }, { op: 'core.dyn-is', args: [P], attrs: { kind: 'array' } },
    { op: 'core.omap-empty' }, { op: 'core.dyn-keys', args: [P] },
    { op: 'eff.clo', attrs: { row: { effects: ['cap.fail'] } }, regions: [region()] },
  ];
  assert.deepEqual(validateModule(withLoan(D, body)), []);

  const bad = [
    [{ op: 'core.record-merge', args: [P, P], attrs: { parts: ['...', '[]'] } }, 'spec-ir.op-shape'],
    [sw({}, 3), 'spec-ir.op-shape'],
    [sw({ default: 5 }), 'spec-ir.op-shape'],
    [{ op: 'core.get', args: [P], attrs: { field: 'u-0000000000f2', opt: 'maybe' } }, 'spec-ir.op-attrs'],
    [{ op: 'core.call', args: [P], attrs: { fn: 'u-0000000000c1', spread: [4] } }, 'spec-ir.op-shape'],
    [{ op: 'core.assume', args: [P] }, 'spec-ir.op-attrs'],
  ];
  for (const [op, code] of bad) assert.deepEqual(codes(validateModule(withLoan(D, [op]))), [code], JSON.stringify(op));

  // An op, or an attribute added to an older op, needs the dialect version that added it.
  const old = { core: '1.1.0' };
  assert.deepEqual(codes(validateModule(withLoan(old, [{ op: 'core.truthy', args: [P] }]))), ['spec-ir.version']);
  assert.deepEqual(codes(validateModule(withLoan(old, [{ op: 'core.get', args: [P], attrs: { field: 'u-0000000000f2', opt: 'head' } }]))), ['spec-ir.version']);
  assert.deepEqual(validateModule(withLoan(old, [{ op: 'core.get', args: [P], attrs: { field: 'u-0000000000f2' } }])), [], 'the op without the new attribute is unchanged');
  assert.equal(classifyDecl(withLoan(D, body).decls[1]).tier, 'neutral');
});

// @evidence spec-ir-container-1-2
test('container 1.2 adds rest parameters and index signatures and module initialisation - refused under an older container', () => {
  const D = { core: '1.2.0', 'cap.observe': '1.1.0' };
  /** @type {any} */
  const m = fnModule(D, [{ op: 'core.list-len', args: [ref('u-0000000000c3')] }]);
  m.decls[0].params.push({ uid: 'u-0000000000c3', ty: { k: 'list', of: { k: 'str' } }, rest: true });
  m.decls.push({ kind: 'type', uid: 'u-0000000000d1', params: [], ty: { k: 'record', fields: [{ uid: 'u-0000000000f5', ty: { k: 'str' } }], index: { key: { k: 'str' }, value: { k: 'int' } } } });
  m.decls.push({ kind: 'init', uid: 'u-0000000000d2', row: { effects: ['cap.observe'] }, body: region([{ op: 'cap.observe.log', args: [{ lit: 'loans module loaded' }] }]) });
  assert.deepEqual(validateModule(m), []);
  assert.deepEqual(classifyUnits(m.decls[2], standardRegistry(), { 'u-0000000000d2': 2 }).map((u) => [u.tier, u.ownLines]), [['neutral', 2]], 'initialisation code is scored like a function body');

  const older = { ...structuredClone(m), ir: '1.1.0' };
  assert.deepEqual(codes(validateModule(older)), ['spec-ir.version', 'spec-ir.version', 'spec-ir.version']);
  const notLast = structuredClone(m);
  notLast.decls[0].params.reverse();
  assert.deepEqual(codes(validateModule(notLast)), ['spec-ir.format']);
  const notList = structuredClone(m);
  notList.decls[0].params[1].ty = { k: 'str' };
  assert.deepEqual(codes(validateModule(notList)), ['spec-ir.format']);
  // Modules of older containers still validate: the shop at 1.0.0 and the doc's example at 1.1.0.
  assert.deepEqual(validateModule(shop(), registry), []);
  assert.deepEqual(validateModule(docJson('### 3.1')[0]), []);
});

// @evidence spec-ir-sugar-desugars
test('sugar ops desugar to core and effect and cap.st ops with derived binder uids and the same tiers', () => {
  const D = { core: '1.2.0', 'cap.st': '1.2.0' };
  const r = ref('u-0000000000c2');
  const m = withLoan(D, [
    { op: 'core.truthy-and', args: [{ op: 'core.trim', args: [P] }, { lit: 'renewed' }] },
    { op: 'core.truthy-or', args: [P, { lit: 'no note' }] },
    { op: 'core.when', args: [{ op: 'core.truthy', args: [P] }], regions: [region([{ op: 'cap.st.set-field', uid: 'u-0000000000b1', args: [r, { lit: '2030-01-01T00:00:00Z' }], attrs: { field: 'u-0000000000f1' } }])] },
    { op: 'cap.st.push', args: [{ op: 'cap.st.new', args: [{ op: 'core.list' }] }, { lit: 'a' }, { lit: 'b' }] },
    { op: 'cap.st.set-key', args: [r, { lit: 'k' }, { lit: 1 }] }, { op: 'cap.st.delete-key', args: [r, { lit: 'k' }] }, { op: 'cap.st.set-add', args: [r, { lit: 'x' }] },
  ]);
  m.decls[1].row = { effects: ['cap.st'] };
  assert.deepEqual(validateModule(m), []);
  const reg = standardRegistry();
  const d = desugar(m, reg);
  assert.deepEqual(validateModule(d), [], 'the desugared module validates');
  const sugar = opsIn(d).filter((o) => reg.get(o.slice(0, o.lastIndexOf('.')))?.ops?.get(o.slice(o.lastIndexOf('.') + 1))?.sugar);
  assert.deepEqual(sugar, [], 'no sugar op is left');
  assert.ok(opsIn(d).includes('core.ite') && opsIn(d).includes('cap.st.get') && opsIn(d).includes('core.with'));
  assert.deepEqual(desugar(m, reg), d, 'desugaring is deterministic: binder uids derive from the site');
  assert.ok(JSON.stringify(d).includes('u-0000000000b1'), 'a recorded uid stays on the replacement');
  assert.equal(m.decls[1].body.body[0].op, 'core.truthy-and', 'the input is not changed');
  const t = (/** @type {any} */ x) => [classifyDecl(x).tier, classifyDecl(x).modelled];
  assert.deepEqual(t(d.decls[1]), t(m.decls[1]));
});

// @evidence spec-ir-classes-and-generators
test('classes are records of closures over an identity and generators are streams with an at-most-once handler', () => {
  const D = { core: '1.2.0', eff: '1.2.0', 'struct.class': '1.0.0', 'cap.obj': '1.0.0', 'cap.stream': '1.2.0' };
  const C = 'u-0000000000e1', M = 'u-0000000000e2', title = 'u-0000000000f1';
  const self = (/** @type {string} */ uid) => ({ uid, ty: { k: 'var', name: 'self' } });
  const cls = { kind: 'struct', uid: 'u-0000000000e0', dialect: 'struct.class', entity: 'class', body: [{ op: 'struct.class.class', uid: C, attrs: { extends: 'error' }, regions: [region([
    { op: 'struct.class.field', args: [{ lit: '' }], attrs: { field: title } },
    { op: 'struct.class.ctor', regions: [region([{ op: 'cap.obj.set', args: [ref('u-0000000000a1'), ref('u-0000000000a2')], attrs: { member: title } }], [self('u-0000000000a1'), { uid: 'u-0000000000a2', ty: { k: 'str' } }])] },
    { op: 'struct.class.method', uid: M, attrs: { kind: 'getter' }, regions: [region([{ op: 'cap.obj.get', args: [ref('u-0000000000a3')], attrs: { member: title } }], [self('u-0000000000a3')])] },
  ])] }] };
  const m = withLoan(D, [
    { op: 'core.let', args: [{ op: 'cap.obj.new', args: [{ lit: 'Dune' }], attrs: { class: C } }], regions: [region([
      { op: 'cap.obj.is', args: [ref('u-0000000000a4')], attrs: { class: C } },
      { op: 'cap.obj.invoke', args: [ref('u-0000000000a4')], attrs: { member: M, opt: 'head' } },
      { op: 'cap.obj.same', args: [ref('u-0000000000a4'), ref('u-0000000000a4')] },
    ], [{ uid: 'u-0000000000a4', ty: { k: 'var', name: 'book' } }])] },
    // A generator of due dates, consumed by a for-of loop that stops early.
    { op: 'core.let', args: [{ op: 'cap.stream.generate', regions: [region([{ op: 'cap.stream.yield', args: [P] }, { op: 'cap.stream.yield-all', args: [P] }])] }], regions: [region([
      { op: 'cap.stream.each', args: [ref('u-0000000000a5')], regions: [region([{ op: 'eff.break' }], [{ uid: 'u-0000000000a6', ty: { k: 'str' } }])] },
    ], [{ uid: 'u-0000000000a5', ty: { k: 'var', name: 's' } }])] },
  ]);
  m.decls.push(cls);
  m.decls[1].row = { effects: ['cap.obj', 'cap.stream'] };
  assert.deepEqual(validateModule(m), []);
  for (const d of m.decls.slice(1)) assert.deepEqual([classifyDecl(d).tier, classifyDecl(d).modelled], ['neutral', true], d.uid);
  const bad = structuredClone(m);
  bad.decls[2].body[0].attrs.extends = 'person';
  assert.deepEqual(codes(validateModule(bad)), ['spec-ir.op-shape'], 'extends names a class uid or error');
});

// @evidence spec-ir-ui-layer
test('components and typed style declarations and the host capabilities a component needs are in the catalogue', () => {
  const D = { core: '1.2.0', 'struct.ui': '1.2.0', 'struct.style': '1.2.0', 'cap.ui.host': '1.2.0', 'cap.time': '1.2.0' };
  const q = 'u-0000000000a1';
  const on = { op: 'struct.ui.on', attrs: { event: 'input' }, regions: [region([{ op: 'struct.ui.set', args: [ref(q), { op: 'cap.ui.host.target-value', args: [ref('u-0000000000a3')] }] }], [{ uid: 'u-0000000000a3', ty: { k: 'var', name: 'event' } }])] };
  const decl = { op: 'struct.style.decl', args: [P], attrs: { property: 'width' } };
  const input = { op: 'struct.ui.el', attrs: { tag: 'input' }, regions: [region([
    on,
    { op: 'struct.ui.class', attrs: { classes: ['u-0000000000c9'] } },
    { op: 'struct.ui.style', args: [{ op: 'struct.style.decl', attrs: { property: 'color', value: 'red' } }, decl] },
    { op: 'struct.ui.attr', args: [{ lit: 'Find a task' }], attrs: { name: 'placeholder' } },
    { op: 'struct.ui.attr', args: [{ op: 'cap.ui.host.instance-id' }], attrs: { name: 'id' } },
  ])] };
  const later = { op: 'cap.time.after', args: [{ lit: 300 }], regions: [region([{ op: 'struct.ui.update', args: [ref(q)], regions: [region([{ op: 'core.trim', args: [ref('u-0000000000a4')] }], [{ uid: 'u-0000000000a4', ty: { k: 'str' } }])] }])] };
  const component = { kind: 'struct', uid: 'u-0000000000e0', dialect: 'struct.ui', entity: 'component', body: [{ op: 'struct.ui.component', regions: [region([
    { op: 'struct.ui.state', args: [{ lit: '' }], regions: [region([
      { op: 'struct.ui.effect', args: [{ op: 'core.list', args: [ref(q)] }], attrs: { phase: 'passive' }, regions: [region([later])] },
      { op: 'struct.ui.fragment', regions: [region([input])] },
    ], [{ uid: q, ty: { k: 'str' } }])] },
  ], [{ uid: 'u-0000000000a2', ty: { k: 'var', name: 'props' } }])] }] };
  /** @type {any} */
  const m = fnModule(D, [{ op: 'core.trim', args: [P] }]);
  m.decls.push(component);
  assert.deepEqual(validateModule(m), []);
  assert.deepEqual([classifyDecl(component).tier, classifyDecl(component).modelled], ['neutral', true]);
  /** @type {any} */ (on.attrs).port = 'u-0000000000e5';
  assert.deepEqual(codes(validateModule(m)), ['spec-ir.op-shape'], 'an event attribute names an event or a port, not both');
  delete (/** @type {any} */ (on.attrs)).port;
  /** @type {any} */ (decl.attrs).value = '10px';
  assert.deepEqual(codes(validateModule(m)), ['spec-ir.op-shape'], 'a declaration has a literal or an expression value, not both');
  assert.deepEqual(codes(validateModule(fnModule({ 'cap.ui.host': '1.1.0' }, [{ op: 'cap.ui.host.instance-id' }]))), ['spec-ir.version']);
});

// @evidence spec-ir-gap-units
test('unraised code is a unit wherever it sits - shared lines stay with the outer unit and assumptions are counted', () => {
  const r = standardRegistry();
  assert.deepEqual(registerPack(r, /** @type {any} */ ({ pack: 'lib.ts.timers', version: '1.0.0', plugin: 'ts', package: { name: 'timers', range: '*' }, entries: [{ sig: 'set-timeout/2 : timer', symbol: 'setTimeout' }] })), []);
  const m = fnModule({ core: '1.2.0', eff: '1.0.0', gap: '1.0.0', 'lib.ts.timers': '1.0.0' }, [
    { op: 'core.concat', args: [{ op: 'gap.unraised', attrs: { construct: 'tagged-template', lines: 3 } }, P] },
    { op: 'lib.ts.timers.set-timeout', uid: 'u-0000000000b1', args: [{ op: 'eff.clo', uid: 'u-0000000000b2', regions: [region([{ op: 'core.trim', args: [P] }])] }, { lit: 100 }] },
    { op: 'core.assume', uid: 'u-0000000000b3', args: [P], attrs: { to: { k: 'str' } } },
  ]);
  m.decls[0].row = { effects: ['lib.ts.timers'] };
  assert.deepEqual(validateModule(m, r), []);
  const lines = { 'u-0000000000c1': 20, 'u-0000000000b1': 5, 'u-0000000000b2': { lines: 5, shared: 2 }, 'u-0000000000b3': 1 };
  const units = classifyUnits(m.decls[0], r, lines);
  assert.deepEqual(units.map((u) => [u.kind, u.tier, u.ownLines]), [
    ['decl', 'neutral', 11], ['gap', 'unrepresented', 3], ['statement', 'library-bound', 2], ['closure', 'neutral', 3], ['statement', 'neutral', 1],
  ], 'a gap in argument position without a recorded uid is still a unit; the timer call keeps the lines it shares with its callback');
  assert.equal(units[1].uid, deriveOpUid('u-0000000000c1', 'body/0/args/0'));
  const unshared = classifyUnits(m.decls[0], r, { ...lines, 'u-0000000000b2': 5 });
  assert.equal(unshared[2].ownLines, 0, 'without the shared count the call is credited nothing');
  const c = census([m], r, lines);
  assert.deepEqual(c.lines, { neutral: 15, 'library-bound': 2, foreign: 0, unrepresented: 3 });
  assert.equal(c.assumed, 1);
  assert.equal(census([m], r, lines, { granularity: 'decl' }).lines.unrepresented, 3, 'a gap is a unit even in the whole-declaration census');
});

// @evidence spec-ir-means-terms
test('a means may be a term with argument holes and domains are standard or namespaced', () => {
  const web = {
    pack: 'lib.ts.web', version: '1.0.0', plugin: 'ts', package: { name: 'ecmascript-and-web', range: '>=2024' },
    entries: [
      { sig: 'set-timeout/2 : timer', symbol: 'setTimeout', means: { op: 'cap.time.after', fidelity: 'exact', term: { op: 'cap.time.after', args: [{ arg: 1 }], regions: [{ arg: 0 }] } } },
      { sig: 'get-utc-month/1 : f64', symbol: 'Date.prototype.getUTCMonth', means: { op: 'core.sub', fidelity: 'exact', term: { op: 'core.sub', args: [{ op: 'cap.time.utc-month', args: [{ arg: 0 }] }, { lit: 1 }] } } },
      { sig: 'array-map/2 : list dyn', symbol: 'Array.prototype.map', means: { op: 'core.map', fidelity: 'exact', term: { op: 'core.map', args: [{ arg: 0 }], regions: [{ arg: 1 }] } } },
      { sig: 'object-values/1 : list dyn', symbol: 'Object.values', means: { op: 'core.map-values', fidelity: 'domain', domain: 'no-index-keys' } },
      { sig: 'array-length/1 : f64', symbol: 'Array.prototype.length', means: { op: 'core.list-len', fidelity: 'domain', domain: 'safe-int' } },
    ],
  };
  const r = standardRegistry();
  assert.deepEqual(registerPack(r, /** @type {any} */ (web)), []);
  const D = { 'lib.ts.web': '1.0.0' };
  const use = (/** @type {string} */ n, k = 1) => fnModule(D, [{ op: `lib.ts.web.${n}`, args: Array(k).fill(P) }]).decls[0];
  assert.deepEqual([classifyDecl(use('set-timeout', 2), r).tier, classifyDecl(use('set-timeout', 2), r).modelled], ['neutral', true]);
  assert.equal(classifyDecl(use('get-utc-month'), r).tier, 'neutral', 'a 0-based month is utc-month minus one');
  assert.equal(classifyDecl(use('object-values'), r).tier, 'library-bound', 'the key-order domain is not shown');

  const broken = { ...web, entries: [
    { sig: 'a/1 : int', symbol: 'A', means: { op: 'core.sub', fidelity: 'exact', term: { op: 'core.add', args: [{ arg: 0 }, { lit: 1 }] } } },
    { sig: 'b/1 : int', symbol: 'B', means: { op: 'core.sub', fidelity: 'exact', term: { op: 'core.sub', args: [{ arg: 5 }, { lit: 1 }] } } },
    { sig: 'c/1 : dyn', symbol: 'C', means: { op: 'cap.persist.rel.raw', fidelity: 'exact', term: { op: 'cap.persist.rel.raw', args: [{ arg: 0 }] } } },
    { sig: 'd/1 : int', symbol: 'D', means: { op: 'core.list-len', fidelity: 'domain', domain: 'small-lists' } },
    { sig: 'e/1 : int', symbol: 'E', means: { op: 'core.list-len', fidelity: 'domain', domain: 'ts:short-lists' } },
    { sig: 'f/1 : int', symbol: 'F', means: { op: 'core.sub', fidelity: 'exact', term: { op: 'core.sub', args: [{ arg: 0 }] } } },
  ] };
  assert.deepEqual(validatePack(broken).map((f) => f.path), ['entries/0/means/term', 'entries/1/means/term/args/0', 'entries/2/means/term', 'entries/3/means/domain', 'entries/5/means/term/args']);

  // The profile's binding tables name, per meant op, the entry that spells it, checked against the packs.
  const profile = { profile: '1.1.0', id: 'library-ts', version: '1.0.0', plugin: 'ts', formatter: { name: 'biome', version: '2.0.0' },
    bindings: { ops: { 'core.map': 'lib.ts.web.array-map' }, entries: { 'lib.ts.web.array-map': { shape: 'method' } }, types: { instant: 'Date' } } };
  assert.deepEqual(validateProfile(profile, { registry: r }), []);
  /** @type {any} */
  const wrong = structuredClone(profile);
  wrong.bindings.ops = { 'core.filter': 'lib.ts.web.array-map', 'core.map': 'lib.ts.web.nope' };
  wrong.bindings.entries['lib.ts.web.array-map'].shape = 'operator';
  assert.deepEqual(codes(validateProfile(wrong, { registry: r })), ['spelling.bindings', 'spelling.bindings', 'spelling.bindings']);
});

// @evidence spec-ir-spelling-1-1
test('spelling 1.1: context features and sibling context and module rules and layout rules and absent values and a form catalogue and name keys', () => {
  const A = 'u-0000000000c1', CLO = 'u-0000000000b9';
  /** @type {any} */
  const m = fnModule({ core: '1.2.0', eff: '1.2.0' }, [
    { op: 'core.list' },
    { op: 'core.fold', args: [P, { lit: 0 }], regions: [region([{ op: 'core.add', args: [ref('u-0000000000a1'), ref('u-0000000000a2')] }], [intP('u-0000000000a1'), intP('u-0000000000a2')])] },
    { op: 'eff.clo', uid: CLO, regions: [region()] },
  ]);
  m.decls.push({ ...structuredClone(m.decls[0]), uid: 'u-0000000000c5', params: [{ uid: 'u-0000000000c6', ty: { k: 'str' } }], body: region([{ op: 'core.trim', args: [P] }]) });
  const profile = {
    profile: '1.1.0', id: 'todo-ts', version: '1.0.0', plugin: 'ts', formatter: { name: 'biome', version: '2.0.0' },
    layout: { expanded: 'regenerate', blank: 'rules' },
    features: { slot: { values: ['arg', 'field', 'binding', 'decl'] } },
    forms: { fold: { on: ['core.fold'], values: ['reduce', 'for-of'] }, typed: { on: ['eff.clo'], symbols: ['all', 'none'] } },
    defaults: { fold: 'reduce', typed: { sym: 'none' } },
    rules: [{ when: { op: 'eff.clo', f: { slot: 'decl' } }, form: 'typed', value: { sym: 'all' } }, { when: { op: 'core.fold', prev: 'core.list' }, form: 'fold', value: 'for-of' }],
    layoutRules: [{ when: { kind: 'fn', prev: 'fn' }, kind: 'blank', count: 1 }],
  };
  assert.deepEqual(validateProfile(profile), []);
  assert.deepEqual(validateProfile(docJson('### 10.2')[0]), [], 'a 1.0 profile is still valid');
  const fold = locateSite(m, A, 'body/1');
  assert.deepEqual([fold?.prev, fold?.position, locateSite(m, A, 'body/2')?.position, locateSite(m, 'u-0000000000c5')?.prev], ['core.list', 'middle', 'last', 'fn']);
  assert.equal(resolveForm(profile, 'fold', /** @type {any} */ (fold)), 'for-of', 'the previous statement selects the rule');
  assert.equal(resolveLayout(profile, /** @type {any} */ (locateSite(m, 'u-0000000000c5'))), 1);

  const ctx = { module: m, profile, features: () => ({ slot: 'decl' }), regenerates: () => false };
  const base = { spelling: '1.1.0', module: 'u-0000000000c0', profile: 'todo-ts@1.0.0' };
  const sc = { ...base,
    names: { [A]: 'countOpen', [deriveOpUid(A, 'body/0')]: 'items', [`${A}:params/0/ty`]: 'TodoText' },
    deviations: [{ at: A, path: 'body/1', form: 'fold', value: 'reduce' }, { at: CLO, form: 'typed', absent: true }],
    layout: [{ at: 'u-0000000000c5', kind: 'blank', count: 2 }],
  };
  assert.deepEqual(validateSpelling(sc, ctx), []);
  assert.deepEqual(spellingFacts(sc), { names: 3, deviations: 2, layout: 1, residue: 0, rules: 0, bindings: 0, total: 3 });

  const cases = [
    [{ deviations: [{ at: A, path: 'body/1', form: 'fold', value: 'for-of' }] }, 'spelling.redundant'],
    [{ deviations: [{ at: CLO, form: 'typed', value: { sym: 'all' } }] }, 'spelling.redundant'],
    [{ deviations: [{ at: CLO, form: 'fold', value: 'reduce' }] }, 'spelling.unprinted'],
    [{ deviations: [{ at: A, path: 'body/1', form: 'colour', value: 'red' }] }, 'spelling.form-unknown'],
    [{ deviations: [{ at: A, path: 'body/1', form: 'fold', value: 'while' }] }, 'spelling.form-value'],
    [{ deviations: [{ at: CLO, form: 'typed', value: { sym: 'some' } }] }, 'spelling.form-value'],
    [{ deviations: [{ at: CLO, form: 'typed', value: null, absent: true }] }, 'spelling.format'],
    [{ rules: [{ when: { op: 'core.fold' }, form: 'fold', value: 'reduce' }], deviations: [{ at: A, path: 'body/1', form: 'fold', value: 'reduce' }] }, 'spelling.redundant'],
    [{ layout: [{ at: 'u-0000000000c5', kind: 'blank', count: 1 }] }, 'spelling.redundant'],
    [{ layout: [{ at: CLO, kind: 'expanded' }] }, 'spelling.redundant'],
    [{ names: { 'u-00000000beef': 'ghost' } }, 'spelling.anchor'],
    [{ names: { [`${A}:params/7`]: 'ghost' } }, 'spelling.anchor'],
    [{ rules: [{ when: { f: { colour: 'red' } }, form: 'fold', value: 'reduce' }] }, 'spelling.feature'],
  ];
  for (const [extra, code] of cases) assert.deepEqual(codes(validateSpelling({ ...base, ...extra }, ctx)), [code], JSON.stringify(extra));

  // 1.1 keys in a document that declares schema 1.0.0 are refused.
  assert.deepEqual(codes(validateSpelling({ ...base, spelling: '1.0.0', rules: [] })), ['spelling.format']);
  assert.deepEqual(codes(validateProfile({ ...profile, profile: '1.0.0', forms: undefined, features: undefined, layoutRules: undefined, defaults: { fold: 'reduce' }, rules: [{ when: { prev: 'fn' }, form: 'fold', value: 'x' }] })), ['spelling.profile']);
  assert.deepEqual(codes(validateProfile({ ...profile, layout: { blank: 'sometimes' } })), ['spelling.profile']);
  assert.equal(spellingFacts({ ...base, names: { [A]: 'x' }, rules: [{}], layoutRules: [{}], bindings: { ops: { a: 1 }, types: { b: 1 } } }).total, 4, 'module rules and binding overrides count; names do not');
});
