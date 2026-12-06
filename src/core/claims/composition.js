// Behavioural composition (docs/composition.md).

import {
  checkAbstraction, describeCounterexample, abstractionOf, environmentReport, orderIndependence,
  transferClaim, alternativeMachines, eventInterfaces, crossReads, interfaceReport,
} from '../composition.js';
import { verdictsOn } from './check-trace.js';
import { inconclusive } from './outcome.js';
import { unbroken } from './negatives.js';
import { runScenarioOnce } from './run-cache.js';
import { unique, plural } from './text.js';

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('./types.js').ClaimResult} ClaimResult */

/** @param {any} v @returns {string[]} */
const idList = (v) => (typeof v === 'string' ? [v] : Array.isArray(v) ? v.filter((x) => typeof x === 'string') : []);

/**
 * A claim of behavioural composition: a declared abstraction refined by its members (refines-composition),
 * the environment of scenarios stated (environment-assumed), the verdicts of scenarios independent of the order of
 * their behaviours (order-independent), a claim transferred or refused by the preservation rules (transfers),
 * no alternative machines left (alternatives-reconciled), every event in an interface and every cross-element read
 * exported (interfaces-closed). The runs are the kernel's; hiding and the comparison of runs are decided in Lean.
 * @param {Model} model @param {any} ev
 * @param {(model: Model, claimId: string) => ClaimResult} evaluateClaim evaluates the source claim of a transfers claim
 * @returns {any}
 */
export function evaluateComposition(model, ev, evaluateClaim) {
  switch (ev.method) {
    case 'refines-composition': {
      const id = idList(ev.behavior)[0];
      if (!id || !abstractionOf(model, id)) return inconclusive('Nothing was checked: the claim names no declared abstraction.', `"behavior" must name one behavior that declares "abstracts"; ${id ? `"${id}" does not` : 'it names none'}.`, id ? [id] : []);
      const scenarios = idList(ev.scenarios);
      const r = checkAbstraction(model, id, { scenarios: scenarios.length ? scenarios : undefined, finest: ev.finest === true });
      const selected = unique([id, ...r.members, ...r.runs.map((/** @type {any} */ x) => x.scenario)]);
      const runs = r.runs.map((/** @type {any} */ x) => `${x.scenario} (${x.abstract.boundarySteps} boundary steps, ${x.stutters?.length ?? 0} hidden steps of the members)`).join(', ') || 'no scenario';
      const scope = `Ran ${runs} with "${id}" in place of its members${ev.finest === true ? ' (expanded to the finest members)' : ''} and with its members, and compared the boundary traces in Lean (engine.refineBoundary): events, kinds, payloads, times under time scale ${r.timeScale}, outcomes and the final configuration of every machine outside the region, up to the order of simultaneous steps of events no machine consumes both of${r.runs.some((/** @type {any} */ x) => x.comparison === 'commutation') ? ` (${r.runs.filter((/** @type {any} */ x) => x.comparison === 'commutation').map((/** @type {any} */ x) => x.scenario).join(', ')} certified only up to that order)` : ''}. A check of these runs, not of every interleaving (exegra refine --explore explores them all).`;
      if (r.verdict === 'counterexample' && r.counterexample) {
        const cx = r.counterexample;
        return { outcome: 'fail', scope, selected, explanation: describeCounterexample(cx), counterexample: { summary: describeCounterexample(cx), entities: [id], scenario: cx.scenario, stepIndex: cx.concreteStep?.index ?? cx.abstractStep?.index }, strength: r.strength, refinement: r };
      }
      if (r.verdict !== 'certificate' || r.strength !== 'conservative') {
        const why = r.notes.join(' ') || r.runs.filter((/** @type {any} */ x) => x.droppedFaults.length || x.opaque.length).map((/** @type {any} */ x) => `scenario "${x.scenario}" ${x.opaque.length ? `has no machine for ${x.opaque.join(', ')}` : `left out ${x.droppedFaults.join(', ')}`}`).join('; ');
        return { ...inconclusive(scope, `The refinement is ${r.strength}: ${why}.`, selected), strength: r.strength, refinement: r };
      }
      // Negatives: runs under extra faults (applied at whichever level has the transition) that must break the refinement.
      const negs = Array.isArray(ev.negatives) ? ev.negatives : [];
      for (const n of negs) {
        const own = model.entities.get(n?.scenario)?.data.faults ?? [];
        const dependent = Array.isArray(n?.dependent) ? n.dependent.filter((/** @type {any} */ d) => Array.isArray(d) && d.length === 2) : [];
        const nr = checkAbstraction(model, id, { scenarios: [n.scenario], finest: ev.finest === true, faults: [...new Set([...own, ...idList(n.faults)])], perLevelFaults: true, dependent });
        const what = [idList(n.faults).length ? `faults ${idList(n.faults).join(', ')}` : '', dependent.length ? `${dependent.map((/** @type {string[]} */ d) => d.join(' and ')).join(', ')} treated as dependent` : ''].filter(Boolean).join(' and ');
        if (nr.verdict !== 'counterexample') return { ...inconclusive(scope, `The negative run of scenario "${n.scenario}" with ${what} did not break the refinement, so the check is not shown to be able to fail.`, selected), strength: r.strength, weak: [unbroken(String(n.scenario), idList(n.faults), nr.verdict, `the refinement held (${what})`)] };
      }
      return { outcome: 'pass', scope, selected, strength: r.strength, refinement: r, explanation: `Certificate: in ${plural(r.runs.length, 'run', 'runs')} every boundary step of "${id}" is realised by a step of its members (${r.runs.map((/** @type {any} */ x) => `${x.scenario}: ${x.correspondence.length} matched, ${x.stutters.length} stutters`).join('; ')}); strength conservative.${negs.length ? ` ${plural(negs.length, 'negative run breaks', 'negative runs break')} it.` : ''}` };
    }
    case 'environment-assumed': {
      const ids = idList(ev.scenarios);
      if (!ids.length) return inconclusive('Nothing was checked: the claim lists no scenario.', 'List the scenarios whose environment must be stated.');
      /** @type {string[]} */
      const found = [];
      for (const sid of ids) {
        const trace = runScenarioOnce(model, sid);
        for (const u of environmentReport(model, sid, trace).unassumed) found.push(`scenario "${sid}" step ${u.step} delivers "${u.event}", which ${u.receivers.join(', ')} would receive, with no environment assumption`);
      }
      const scope = `Ran ${ids.join(', ')} and looked for delivered events that no running machine reacts to and that an omitted element would receive.`;
      if (found.length) return { outcome: 'fail', scope, selected: ids, explanation: `${found.length} unassumed: ${found.slice(0, 5).join('; ')}.`, counterexample: { summary: found[0], entities: ids } };
      for (const n of Array.isArray(ev.negatives) ? ev.negatives : []) {
        const s = model.entities.get(n?.scenario);
        if (!s) continue;
        const without = idList(n.without);
        const cut = s.data.cut && typeof s.data.cut === 'object' ? s.data.cut : {};
        const stripped = { ...cut, environment: (Array.isArray(cut.environment) ? cut.environment : []).filter((/** @type {any} */ e) => !without.includes(e?.element)) };
        const entities = new Map(model.entities);
        entities.set(s.id, { ...s, data: { ...s.data, cut: stripped } });
        const shadow = /** @type {Model} */ (Object.assign(Object.create(Object.getPrototypeOf(model)), model, { entities }));
        const rep = environmentReport(shadow, s.id, runScenarioOnce(model, s.id));
        if (!rep.unassumed.length) return { ...inconclusive(scope, `Without its environment assumption for ${without.join(', ')}, scenario "${s.id}" reports nothing, so the check is not shown to be able to fail.`, ids), weak: [unbroken(s.id, [], 'reported-nothing', `without its environment assumption for ${without.join(', ')}`)] };
      }
      return { outcome: 'pass', scope, selected: ids, explanation: 'Every event an omitted element would receive is covered by an environment assumption of its scenario.' };
    }
    case 'order-independent': {
      const ids = idList(ev.scenarios).length ? idList(ev.scenarios) : (model.byKind.scenario ?? []).map((s) => s.id);
      /** @type {any[]} */
      const diffs = [];
      let orders = 0, traceDiffs = 0;
      for (const sid of ids) {
        const own = model.entities.get(sid)?.data.faults ?? [];
        const sets = (model.byKind.claim ?? []).flatMap((c) => (Array.isArray(c.data.evaluate?.negatives) ? c.data.evaluate.negatives : []).filter((/** @type {any} */ n) => n?.scenario === sid).map((/** @type {any} */ n) => [...new Set([...own, ...idList(n.faults)])]));
        const r = orderIndependence(model, sid, (tr) => verdictsOn(model, tr), { faultSets: sets });
        orders += r.orders;
        traceDiffs += r.traceDifferences;
        for (const d of r.differences) diffs.push({ scenario: sid, ...d });
      }
      const scope = `Ran ${plural(ids.length, 'scenario', 'scenarios')} and their claims' negative runs with the behaviours reversed and in every rotation (${orders} reordered runs), comparing the verdict of every invariant and temporal claim that lists them. invariant_rename proves the same of every interleaving in the calculus.`;
      if (diffs.length) return { outcome: 'fail', scope, selected: ids, explanation: `A verdict changed with the order: scenario "${diffs[0].scenario}" listed as ${diffs[0].order.join(', ')} gives ${diffs[0].claims.map((/** @type {any} */ c) => `${c.claim} ${c.reordered} (was ${c.original})`).join(', ')}.`, counterexample: { summary: 'verdict depends on the order of behaviours', entities: [diffs[0].scenario, ...diffs[0].claims.map((/** @type {any} */ c) => c.claim)], scenario: diffs[0].scenario } };
      return { outcome: 'pass', scope, selected: ids, explanation: `No verdict depends on the order; ${traceDiffs ? `${traceDiffs} reordered runs differ from the original trace only in ways no claim distinguishes` : 'every reordered run gives the same trace up to the order of behaviours'}.` };
    }
    case 'transfers': {
      const cid = idList(ev.claim)[0];
      const aid = idList(ev.abstraction)[0];
      if (!cid || !aid || model.entities.get(cid)?.kind !== 'claim' || !abstractionOf(model, aid)) return inconclusive('Nothing was checked: the claim must name a claim ("claim") and a declared abstraction ("abstraction").', 'Both parameters are needed.');
      const source = evaluateClaim(model, cid);
      const r = transferClaim(model, cid, aid, { sourceStatus: source.status });
      const expect = ev.expect === 'not-transferred' ? 'not-transferred' : 'transferred';
      const got = r.transferred ? 'transferred' : 'not-transferred';
      const scope = `Applied the preservation rules to claim "${cid}" (${source.status} at the level where "${aid}" runs) and the refinement of "${aid}" by its members.`;
      const explanation = `${r.transferred ? `Transferred by ${r.rule}` : 'Not transferred'}: ${r.reason}`;
      // Whether it transfers is unknown while the claim is undecided at its own level (an exploration not run, a
      // missing negative): that is inconclusive, not a failed expectation (claim transfer-undecided-with-source).
      if (got !== expect && 'undecided' in r && r.undecided) return { ...inconclusive(scope, `Not decided: ${r.reason}`, [cid, aid]), transfer: r };
      if (got !== expect) return { outcome: 'fail', scope, selected: [cid, aid], explanation: `Expected ${expect}. ${explanation}`, counterexample: { summary: explanation, entities: [cid, aid] }, transfer: r };
      return { outcome: 'pass', scope, selected: [cid, aid], explanation, transfer: r };
    }
    case 'alternatives-reconciled': {
      const subjects = idList(ev.subjects);
      const pairs = alternativeMachines(model).filter((p) => !subjects.length || subjects.includes(p.subject));
      const scope = `Checked every pair of behaviours of ${subjects.length ? subjects.join(', ') : 'each element'} that consume a common event.`;
      if (pairs.length) return { outcome: 'fail', scope, selected: unique(pairs.flatMap((p) => [p.a, p.b])), explanation: `${plural(pairs.length, 'pair is', 'pairs are')} still alternative machines: ${pairs.map((p) => `${p.a} / ${p.b} (${p.subject}, both consume ${p.shared.join(', ')})`).join('; ')}.`, counterexample: { summary: `${pairs[0].a} and ${pairs[0].b} are alternative machines of ${pairs[0].subject}`, entities: [pairs[0].a, pairs[0].b] } };
      return { outcome: 'pass', scope, selected: subjects, explanation: 'Every element has one behaviour per level: same-subject behaviours that share an event run together in some scenario or are related by a declared abstraction or a refinement.' };
    }
    case 'interfaces-closed': {
      const orphans = [...eventInterfaces(model)].filter(([, o]) => !o.length).map(([e]) => e);
      const reads = crossReads(model);
      const unexported = reads.filter((x) => x.unexportedBy.length);
      const undeclaredReads = reads.filter((x) => !x.crosses.length);
      const disagree = interfaceReport(model).filter((x) => x.status === 'disagrees');
      const scope = 'Checked every event against the declared and inferred interfaces of elements and ports, and every cross-element state read against the declared interfaces it crosses.';
      const faults = [
        ...orphans.map((e) => `event "${e}" belongs to no interface`),
        ...unexported.map((x) => `"${x.reader}" reads "${x.observable}", which ${x.unexportedBy.join(', ')} does not export`),
        ...undeclaredReads.map((x) => `"${x.reader}" reads "${x.observable}" of "${x.targetElement}", whose interface is not declared`),
        ...disagree.map((x) => `the declared interface of "${x.element}" misses ${[...(x.missing?.inputs ?? []), ...(x.missing?.outputs ?? [])].join(', ')}`),
      ];
      if (faults.length) return { outcome: 'fail', scope, selected: [], explanation: `${faults.length} faults: ${faults.slice(0, 5).join('; ')}.`, counterexample: { summary: faults[0], entities: [] } };
      return { outcome: 'pass', scope, selected: [], explanation: `Every one of the ${(model.byKind.event ?? []).length} events belongs to an interface, and each of the ${reads.length} cross-element state reads goes through an observable a declared interface exports.` };
    }
  }
  throw new Error(`No composition evaluator for "${ev.method}".`);
}
