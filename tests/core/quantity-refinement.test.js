// Quantity refinement across levels (docs/fidelity.md, "5. Quantity refinement"): a declared abstraction maps
// its resource to resources of its members (abstracts.quantities), and the refinement check (engine.refineBoundary,
// formal/Exegra/Boundary.lean) compares, at the initial configurations and at every corresponding boundary step
// of the certificate, the units the abstract run holds with the sum the members' run holds, by
// Exegra.Quantity.qcheck (exact by qcheck_none_iff, formal/Exegra/Quantity.lean). Certificates for equals and
// bounds, a bounds that holds where equals fails, a seeded defect (a member acquiring more than the abstraction),
// the finest level read through member abstractions, the scope under exploration, the CLI, and every
// behavior.abstraction-quantity diagnostic.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { analyzeSpec } from '../../src/core/analyze.js';
import { initEngine } from '../../src/core/engine.js';
import { checkAbstraction, checkComposition, describeCounterexample, finestQuantities } from '../../src/core/composition.js';
import { runCommand } from '../../cli/commands.js';

initEngine();

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const FIXTURE = path.join(ROOT, 'tests/fixtures/quantity-refinement/spec.jsonc');
const FIXTURE_TEXT = fs.readFileSync(FIXTURE, 'utf8');

/** The fixture as a plain document a test can change (its comments are whole lines). */
const fixtureDoc = () => JSON.parse(FIXTURE_TEXT.split(/\r?\n/).filter((l) => !l.trim().startsWith('//')).join('\n'));
/** @param {any} doc */
const analyze = (doc) => analyzeSpec(JSON.stringify(doc, null, 2));
/** @param {any} doc */
const modelOf = (doc) => {
  const r = analyze(doc);
  assert.equal(r.errorCount, 0, JSON.stringify(r.diagnostics.filter((d) => d.severity === 'error').map((d) => `${d.code} ${d.message}`)));
  return /** @type {any} */ (r.model);
};
/** @param {any} doc @param {string} id */
const behavior = (doc, id) => doc.behaviors.find((/** @type {any} */ b) => b.id === id);
/** @param {any} doc @param {string} id */
const transition = (doc, id) => doc.behaviors.flatMap((/** @type {any} */ b) => b.transitions).find((/** @type {any} */ t) => t.id === id);
/** @param {any} doc */
const quantityCodes = (doc) => checkComposition(/** @type {any} */ (analyze(doc).model)).filter((d) => d.code === 'behavior.abstraction-quantity').map((d) => d.message);

// @evidence quantity-refinement-checked
test('an abstraction whose heap equals the sum of the heaps of its members is certified at every corresponding step and a member that acquires more is a quantity counterexample', () => {
  const doc = fixtureDoc();
  const ok = checkAbstraction(modelOf(doc), 'heap-flow');
  assert.equal(ok.verdict, 'certificate');
  assert.equal(ok.strength, 'conservative');
  assert.deepEqual(ok.notes, []);
  const run = ok.runs[0];
  // Initial configurations, alloc, allocated, free, freed: five points, 3 units at the peak on both sides.
  assert.equal(run.correspondence.length, 4);
  assert.deepEqual(run.quantities, [{ resource: 'heap', members: ['heap-a', 'heap-b'], relation: 'equals', points: 5, maxAbstract: 3, maxMemberSum: 3 }]);
  assert.match(ok.scope.quantities, /scheduler's run/);

  // Seeded defect: part B acquires 3 units instead of 2, so the members hold 4 where the abstraction holds 3.
  const bad = fixtureDoc();
  transition(bad, 'b-alloc').effects[0].units = 3;
  transition(bad, 'b-free').effects[0].units = 3;
  const cex = checkAbstraction(modelOf(bad), 'heap-flow');
  assert.equal(cex.verdict, 'counterexample');
  assert.equal(cex.strength, null);
  const c = cex.counterexample;
  assert.equal(c.reason, 'quantity');
  assert.equal(c.resource, 'heap');
  assert.equal(c.relation, 'equals');
  assert.equal(c.at, 1, 'the first point after the initial configurations: after the alloc step');
  assert.equal(c.abstractValue, 3);
  assert.equal(c.memberSum, 4);
  assert.deepEqual(c.memberValues, [1, 3]);
  assert.equal(c.abstractStep.event, 'alloc');
  assert.match(describeCounterexample(c), /holds 3 units of "heap" while the members hold 4 of "heap-a" \+ "heap-b" \(1 \+ 3\)/);

  // The defect breaks bounds too: 4 units are more than 3.
  behavior(bad, 'heap-flow').abstracts.quantities[0].relation = 'bounds';
  const cexB = checkAbstraction(modelOf(bad), 'heap-flow');
  assert.equal(cexB.counterexample?.reason, 'quantity');
  assert.equal(cexB.counterexample.relation, 'bounds');
  assert.equal(cexB.counterexample.memberSum, 4);
});

test('a loose abstraction bounds the members\' sum but does not equal it', () => {
  const doc = fixtureDoc();
  const loose = checkAbstraction(modelOf(doc), 'heap-loose-flow');
  assert.equal(loose.verdict, 'certificate');
  assert.deepEqual(loose.runs[0].quantities, [{ resource: 'heap-loose', members: ['heap-a', 'heap-b'], relation: 'bounds', points: 5, maxAbstract: 4, maxMemberSum: 3 }]);
  behavior(doc, 'heap-loose-flow').abstracts.quantities[0].relation = 'equals';
  const eq = checkAbstraction(modelOf(doc), 'heap-loose-flow');
  assert.equal(eq.verdict, 'counterexample');
  assert.equal(eq.counterexample.reason, 'quantity');
  assert.equal(eq.counterexample.abstractValue, 4);
  assert.equal(eq.counterexample.memberSum, 3);
});

test('without declared quantities the refinement result is unchanged: no quantities, no scope', () => {
  const doc = fixtureDoc();
  delete behavior(doc, 'heap-flow').abstracts.quantities;
  const r = checkAbstraction(modelOf(doc), 'heap-flow');
  assert.equal(r.verdict, 'certificate');
  assert.equal('quantities' in r.runs[0], false);
  assert.equal('quantities' in r, false);
  assert.equal('scope' in r, false);
  // The seeded defect is invisible to the boundary comparison alone: the quantity check is what refutes it.
  transition(doc, 'b-alloc').effects[0].units = 3;
  transition(doc, 'b-free').effects[0].units = 3;
  assert.equal(checkAbstraction(modelOf(doc), 'heap-flow').verdict, 'certificate');
});

test('at the finest level a quantity is read through the member abstractions\' own quantities', () => {
  const doc = fixtureDoc();
  doc.components.push({ id: 'mem', name: 'Memory', kind: 'subsystem', category: 'logical', purpose: 'Everything that holds memory.' });
  doc.components.find((/** @type {any} */ c) => c.id === 'heap-sys').parent = 'mem';
  doc.resources.push({ id: 'heap-top', kind: 'pool', capacity: 8 });
  doc.behaviors.push({
    id: 'mem-flow', name: 'Memory (abstract)', subject: 'mem', initial: 'm-idle',
    abstracts: { members: ['heap-flow'], quantities: [{ resource: 'heap-top', members: ['heap'], relation: 'equals' }] },
    states: [{ id: 'm-idle', name: 'Idle' }],
    transitions: [
      { id: 'm-alloc', from: 'm-idle', to: 'm-idle', on: 'alloc', effects: [{ acquire: 'heap-top', units: 3, then: 'heap-granted' }, { emit: 'allocated' }] },
      { id: 'm-free', from: 'm-idle', to: 'm-idle', on: 'free', effects: [{ release: 'heap-top', units: 3 }, { emit: 'freed' }] },
    ],
  });
  doc.scenarios.push({ id: 'alloc-free-top', name: 'At the top', behaviors: ['client-flow', 'mem-flow'], steps: [{ at: 0, event: 'alloc' }, { at: 10, event: 'free' }] });
  const model = modelOf(doc);
  assert.deepEqual(finestQuantities(model, 'mem-flow').quantities, [{ resource: 'heap-top', members: ['heap-a', 'heap-b'], relation: 'equals' }]);
  // Only the finest check is run here: mem-flow against heap-flow would compare the two abstractions' grant
  // steps, which name different resources (a grant's payload names its resource) and which hiding cannot remove
  // (an abstraction's own events are never hidden). That limit of the boundary comparison is reported, not tested.
  const finest = checkAbstraction(model, 'mem-flow', { scenarios: ['alloc-free-top'], finest: true });
  assert.equal(finest.verdict, 'certificate');
  assert.deepEqual(finest.runs[0].quantities, [{ resource: 'heap-top', members: ['heap-a', 'heap-b'], relation: 'equals', points: 5, maxAbstract: 3, maxMemberSum: 3 }]);
  // A bounds level on the way makes the composed relation bounds (equals_bounds, bounds_trans).
  behavior(doc, 'heap-flow').abstracts.quantities[0].relation = 'bounds';
  assert.equal(finestQuantities(modelOf(doc), 'mem-flow').quantities[0].relation, 'bounds');
  // A member abstraction that uses the resource but does not map it: the quantity cannot be read at the finest level.
  delete behavior(doc, 'heap-flow').abstracts.quantities;
  const unm = checkAbstraction(modelOf(doc), 'mem-flow', { scenarios: ['alloc-free-top'], finest: true });
  assert.equal(unm.strength, 'incomplete');
  assert.match(unm.notes.join('\n'), /cannot be read at the finest level/);
});

test('under exploration the result scope says quantities are checked on the scheduler\'s runs only', () => {
  const r = checkAbstraction(modelOf(fixtureDoc()), 'heap-flow', { explore: { bound: 16, maxStates: 2000 } });
  assert.equal(r.verdict, 'certificate');
  assert.match(r.scope.quantities, /exploration .* does not read quantities/);
});

test('exegra refine shows each quantity\'s outcome per run', async () => {
  const ok = await runCommand('refine', ['heap-flow', '--spec', FIXTURE]);
  assert.ok(ok.ok);
  assert.deepEqual(ok.result.quantityChecks, [{ scenario: 'alloc-free', holds: true, resource: 'heap', members: ['heap-a', 'heap-b'], relation: 'equals', points: 5, maxAbstract: 3, maxMemberSum: 3 }]);
});

test('behavior.abstraction-quantity: unknown resources, unused resources, empty members, repeats and unknown relations', () => {
  const base = fixtureDoc();
  assert.deepEqual(quantityCodes(base), []);
  /** @param {(q: any, doc: any) => void} change */
  const codesWith = (change) => {
    const doc = fixtureDoc();
    change(behavior(doc, 'heap-flow').abstracts.quantities[0], doc);
    return quantityCodes(doc);
  };
  // An id that names no entity is refused by reference resolution (ref.unresolved, the metamodel types the fields
  // as resource references) before the composition rules run; checkComposition names it too.
  const unknown = fixtureDoc();
  behavior(unknown, 'heap-flow').abstracts.quantities[0].resource = 'nope';
  const ur = analyze(unknown);
  assert.ok(ur.diagnostics.some((d) => d.code === 'ref.unresolved' && /"nope"/.test(d.message)));
  assert.match(checkComposition(/** @type {any} */ (ur.model)).filter((d) => d.code === 'behavior.abstraction-quantity').map((d) => d.message).join('\n'), /names "nope", which is not a resource/);
  // An id of another kind of entity resolves as a reference but is not a resource.
  assert.match(codesWith((q) => { q.resource = 'alloc'; }).join('\n'), /names "alloc", which is not a resource/);
  assert.match(codesWith((q) => { q.resource = 'heap-loose'; }).join('\n'), /reads "heap-loose", which no transition of "heap-flow" uses or acquires/);
  assert.match(codesWith((q) => { q.members = []; }).join('\n'), /lists no member resources/);
  assert.match(codesWith((q) => { q.members = ['heap-a', 'ghost']; }).join('\n'), /lists "ghost", which is not a resource/);
  assert.match(codesWith((q) => { q.members = ['heap-a', 'heap-loose']; }).join('\n'), /lists "heap-loose", which no member \(part-a-flow, part-b-flow\) uses or acquires/);
  assert.match(codesWith((q) => { q.members = ['heap-a', 'heap-a']; }).join('\n'), /lists a member resource twice/);
  assert.match(codesWith((q, doc) => { behavior(doc, 'heap-flow').abstracts.quantities.push({ ...q }); }).join('\n'), /maps "heap" twice/);
  assert.match(codesWith((q) => { q.relation = 'approximately'; }).join('\n'), /has relation "approximately"; it must be "equals" or "bounds"/);
  assert.match(codesWith((q) => { delete q.relation; }).join('\n'), /it must be "equals" or "bounds"/);
  const notList = fixtureDoc();
  behavior(notList, 'heap-flow').abstracts.quantities = { resource: 'heap' };
  assert.match(quantityCodes(notList).join('\n'), /must be a list/);
});
