import { test } from 'node:test';
import assert from 'node:assert/strict';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { lowerValue } from '../../src/core/data-cases.js';
import { fnTypeOf } from '../../src/core/function.js';

// A small organisation (roles that imply roles, teams that carry roles, people with direct roles and team
// memberships, conflicting role pairs) and a parent tree, as example fixtures.
const TYPES = [
  { id: 'role-def', name: 'Role', kind: 'struct', fields: [{ name: 'id', type: 'string' }, { name: 'implies', type: 'set<string>' }] },
  { id: 'team', name: 'Team', kind: 'struct', fields: [{ name: 'id', type: 'string' }, { name: 'roles', type: 'set<string>' }] },
  { id: 'membership', name: 'Membership', kind: 'struct', fields: [{ name: 'person', type: 'string' }, { name: 'team', type: 'string' }] },
  { id: 'conflict', name: 'Conflict', kind: 'struct', fields: [{ name: 'a', type: 'string' }, { name: 'b', type: 'string' }] },
  { id: 'org', name: 'Organisation', kind: 'struct', fields: [
    { name: 'roles', type: 'list<role-def>' }, { name: 'teams', type: 'list<team>' }, { name: 'memberships', type: 'list<membership>' },
    { name: 'direct', type: 'map<string, set<string>>' }, { name: 'conflicts', type: 'list<conflict>' }] },
  { id: 'node', name: 'Node', kind: 'struct', fields: [{ name: 'id', type: 'string' }, { name: 'parent', type: 'option<string>' }] },
  { id: 'tree', name: 'Tree', kind: 'struct', fields: [{ name: 'nodes', type: 'list<node>' }] },
];

const ORG = {
  roles: [{ id: 'admin', implies: ['editor'] }, { id: 'editor', implies: ['viewer'] }, { id: 'viewer', implies: [] }, { id: 'auditor', implies: [] }],
  teams: [{ id: 'ops', roles: ['admin'] }],
  memberships: [{ person: 'ann', team: 'ops' }],
  direct: { ann: [], bob: ['editor'], cid: ['auditor'] },
  conflicts: [{ a: 'admin', b: 'auditor' }],
};

// A parent tree with a cycle: a and b are each other's parent, c hangs below a.
const TREE = { nodes: [{ id: 'a', parent: 'b' }, { id: 'b', parent: 'a' }, { id: 'c', parent: 'a' }, { id: 'd', parent: null }] };

const ORG_RELATIONS = [
  { id: 'implied', statement: 'Role r implies role s, directly or through other roles.', params: [{ name: 'r', kinds: ['roles'] }, { name: 's', kinds: ['roles'] }],
    clauses: ['s in r.implies', 'exists m in r.implies, implied(m, s)'] },
  { id: 'holds', statement: 'Person p holds role r: directly, through a team, or implied by a role held.', params: [{ name: 'p', kinds: ['direct'] }, { name: 'r', kinds: ['roles'] }],
    clauses: ['r in p.value', 'exists m : memberships where m.person == p, exists t in m.team, r in t.roles', 'exists q : roles, holds(p, q) && implied(q, r)'] },
];

const TREE_RELATIONS = [
  { id: 'ancestor', statement: 'y is a parent of x, or an ancestor of its parent.', params: [{ name: 'x', kinds: ['nodes'] }, { name: 'y', kinds: ['nodes'] }],
    clauses: ['y in x.parent', 'exists m in x.parent, ancestor(m, y)'] },
  { id: 'on-cycle', statement: 'x is its own ancestor.', params: [{ name: 'x', kinds: ['nodes'] }], clauses: ['ancestor(x, x)'] },
];

const HOLDS = [['ann', 'admin'], ['ann', 'editor'], ['ann', 'viewer'], ['bob', 'editor'], ['bob', 'viewer'], ['cid', 'auditor']];
const NO_CONFLICT = 'forall c : conflicts, forall p : direct, !(holds(p, c.a) && holds(p, c.b))';
const ANCESTOR = [['a', 'b'], ['a', 'a'], ['b', 'a'], ['b', 'b'], ['c', 'a'], ['c', 'b']];

/** @param {any[]} claims */
function spec(claims) {
  return JSON.stringify({
    exegra: '0.1',
    system: { id: 'org-rules', name: 'Organisation rules' },
    components: [{ id: 'kernel', name: 'Kernel', category: 'logical' }],
    types: TYPES,
    exampleFixtures: [
      { id: 'fx-org', type: 'org', value: ORG },
      { id: 'fx-tree', type: 'tree', value: TREE },
    ],
    claims: claims.map(({ id, evaluate }) => ({ id, kind: 'invariant', statement: `Data cases ${id}.`, subjects: ['kernel'], evaluate: { method: 'data-cases', ...evaluate } })),
  });
}

const ORG_CLAIM = {
  relations: ORG_RELATIONS,
  cases: [{ name: 'org', fixture: 'fx-org', expect: [{ relation: 'holds', tuples: HOLDS }, { rule: NO_CONFLICT, holds: true }] }],
  negatives: [
    { case: 'org', with: { 'memberships.0.person': 'cid' }, note: 'cid joins ops and so holds admin beside auditor' },
    { case: 0, expect: [{ relation: 'holds', tuples: HOLDS.slice(1) }], note: 'a wrong expectation' },
  ],
};

const TREE_CLAIM = {
  relations: TREE_RELATIONS,
  entities: [{ kind: 'nodes', from: 'nodes' }],
  cases: [{ name: 'cycle', fixture: 'fx-tree', expect: [{ relation: 'ancestor', tuples: ANCESTOR }, { relation: 'on-cycle', tuples: [['a'], ['b']] }] }],
  negatives: [{ case: 'cycle', with: { 'nodes.1.parent': null }, note: 'breaking the cycle removes on-cycle answers' }],
};

/** @param {string} text */
function load(text) {
  const { model, errorCount, diagnostics } = analyzeSpec(text);
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((d) => d.severity === 'error'), null, 1));
  return /** @type {any} */ (model);
}

// @evidence data-cases-claim-evaluated
test('a data-cases claim derives role closures and a cyclic ancestor relation over lowered fixtures and detects its negatives', () => {
  const model = load(spec([{ id: 'org-cases', evaluate: ORG_CLAIM }, { id: 'tree-cases', evaluate: TREE_CLAIM }]));
  const org = evaluateClaim(model, 'org-cases');
  assert.equal(org.status, 'verified', org.explanation);
  assert.equal(org.evaluator, 'exegra.data-cases/0.1');
  assert.equal(org.dataCases?.negatives.length, 2);
  assert.ok(org.dataCases?.negatives.every((n) => n.detected));
  assert.match(org.explanation, /negative 0 \(of "org"\): holds\(ann, admin\) is expected but not derived/);
  // Moving ops to cid gives cid both admin and auditor: the conflict rule is violated too.
  assert.match(org.dataCases?.negatives[0].mismatches[1].text ?? '', /is violated, but the case expects it to hold \(first counterexample: c = conflicts#0, p = cid\)/);
  const tree = evaluateClaim(model, 'tree-cases');
  assert.equal(tree.status, 'verified', tree.explanation);
  assert.match(tree.explanation, /ancestor\(a, a\) is expected but not derived/);
});

// @evidence data-cases-claim-evaluated
test('a mismatch violates the claim and names the first differing tuple - no negative or an undetected one is inconclusive', () => {
  const wrong = { ...TREE_CLAIM, cases: [{ name: 'cycle', fixture: 'fx-tree', expect: [{ relation: 'ancestor', tuples: ANCESTOR.filter(([x]) => x !== 'c') }] }] };
  const noNeg = { ...ORG_CLAIM, negatives: [] };
  const weak = { ...ORG_CLAIM, negatives: [{ case: 'org', with: { 'direct.bob': ['viewer', 'editor'] } }] };
  const model = load(spec([{ id: 'wrong', evaluate: wrong }, { id: 'no-neg', evaluate: noNeg }, { id: 'weak', evaluate: weak }]));
  const w = evaluateClaim(model, 'wrong');
  assert.equal(w.status, 'violated');
  assert.equal(w.counterexample?.summary, '"cycle", expectation 0: ancestor(c, a) is derived but not expected');
  assert.equal(evaluateClaim(model, 'no-neg').status, 'inconclusive');
  const k = evaluateClaim(model, 'weak');
  assert.equal(k.status, 'inconclusive');
  assert.match(k.explanation, /was not detected \(every expectation still matched\)/);
});

test('lowering: default kinds from list and map fields, ids from the id field or the map key, and the shape rules in validation', () => {
  const model = load(spec([]));
  const low = lowerValue(ORG, /** @type {any} */ (fnTypeOf(model, 'org')), undefined);
  assert.deepEqual(low.problems, []);
  assert.deepEqual(Object.keys(low.scope.byKind), ['roles', 'teams', 'memberships', 'direct', 'conflicts']);
  assert.deepEqual(low.scope.entities.get('bob').data, { id: 'bob', value: ['editor'] });
  assert.equal(low.scope.entities.get('memberships#0').data.team, 'ops');
  const bad = analyzeSpec(spec([{ id: 'bad', evaluate: { relations: TREE_RELATIONS, entities: [{ kind: 'nodes', from: 'leaves' }], cases: [{ fixture: 'fx-none', expect: [] }, { fixture: 'fx-tree', expect: [{ relation: 'ancestor', tuples: [] }] }] } }]));
  const msgs = bad.diagnostics.filter((d) => d.code === 'claim.data-cases').map((d) => d.message);
  assert.equal(msgs.length, 2, JSON.stringify(msgs));
  assert.match(msgs[0], /fx-none/);
  assert.match(msgs[1], /has no field "leaves"/);
});

// @evidence data-cases-claim-evaluated
test('an inline typed value with u64 ids: an id-typed number refers to the entity it names and expected tuples may write it as a number', () => {
  const s = JSON.parse(spec([]));
  s.types.push(
    { id: 'rec-id', name: 'rec-id', kind: 'id', repr: 'u64' },
    { id: 'rec', name: 'Rec', kind: 'struct', fields: [{ name: 'id', type: 'rec-id' }, { name: 'parent', type: 'option<rec-id>' }] },
    { id: 'recs', name: 'Recs', kind: 'struct', fields: [{ name: 'records', type: 'list<rec>' }] },
  );
  const relations = [{ id: 'above', statement: 'y is above x.', params: [{ name: 'x', kinds: ['records'] }, { name: 'y', kinds: ['records'] }], clauses: ['y in x.parent', 'exists m in x.parent, above(m, y)'] }];
  const value = { records: [{ id: 1, parent: null }, { id: 2, parent: 1 }, { id: 3, parent: 2 }] };
  s.claims = [{ id: 'nums', kind: 'invariant', statement: 'Numeric ids.', subjects: ['kernel'], evaluate: { method: 'data-cases', relations,
    cases: [{ name: 'chain', type: 'recs', value, expect: [{ relation: 'above', tuples: [[2, 1], [3, 2], [3, 1]] }] }],
    negatives: [{ case: 'chain', with: { 'records.2.parent': 1 } }] } }];
  const r = evaluateClaim(load(JSON.stringify(s)), 'nums');
  assert.equal(r.status, 'verified', r.explanation);
  assert.match(r.explanation, /above\(3, 2\) is expected but not derived/);
});
