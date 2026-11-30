// Journey evaluation: a uiScenario run against the client behaviours of the model (claim method `journey`).
// The journey's acting steps are lowered into the input events of an ordinary scenario, which the engine runs;
// its expectation steps are then checked on that trace as Playwright checks them in a browser: each waits,
// from where the journey is, until it holds or the next acting step starts. Steps the model has no meaning
// for (text, layout, cookies, requests) are reported as not modelled, never as passed.
// docs/claims-and-evidence.md, "Journey claims".

/** @typedef {import('./types.js').Model} Model */
/** @typedef {import('./types.js').Entity} Entity */

/**
 * One step of the journey as the lowering reads it.
 * @typedef {{index: number, kind: string, role: 'act'|'expect'|'input'|'skip', note: string,
 *   input?: number, navigate?: {screen: string, response: string|null}, bind?: string,
 *   checks?: {screen?: string, expr?: string, waitFor?: string, noEvent?: string}}} PlanStep
 * @typedef {{scenario: {behaviors: string[], steps: {at: number, event: string, payload: Record<string, any>}[], faults: string[]},
 *   plan: PlanStep[], notModelled: {index: number, kind: string, why: string}[], problems: string[]}} Lowered
 */

/** Acting steps: they change what the page does. Every other step kind expects or remembers something. */
const ACTING = new Set(['goto', 'gotoPath', 'reload', 'back', 'click', 'focus', 'clickAction', 'fill', 'submit', 'press',
  'switchBrowser', 'goOffline', 'goOnline', 'setViewport', 'emulate', 'setCookie', 'apiCall']);

/** @param {any} v */
const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
/** @param {any} v @returns {any[]} */
const arr = (v) => (Array.isArray(v) ? v : []);

/** Whether a journey step acts (true), or expects or remembers (false). @param {string} kind */
export function isActingStep(kind) {
  return ACTING.has(kind);
}

/**
 * The request, response and error events of each contract (the first declared of each role).
 * @param {Model} model
 */
function contractEvents(model) {
  /** @type {Map<string, {request?: string, response?: string, error?: string}>} */
  const out = new Map();
  for (const e of model.byKind.event ?? []) {
    const c = e.data.contract, r = e.data.role;
    if (typeof c !== 'string' || !['request', 'response', 'error'].includes(r)) continue;
    const m = out.get(c) ?? {};
    if (!(r in m)) /** @type {any} */ (m)[r] = e.id;
    out.set(c, m);
  }
  return out;
}

/**
 * The step a journey's key is, and its value.
 * @param {any} step @returns {[string, any]|null}
 */
function stepOf(step) {
  if (!isObj(step)) return null;
  const keys = Object.keys(step);
  return keys.length === 1 ? [keys[0], step[keys[0]]] : null;
}

/**
 * Lower a journey claim's uiScenario into a scenario over the listed behaviours, and plan its checks.
 * @param {Model} model @param {any} ev @returns {Lowered}
 */
export function lowerJourney(model, ev) {
  /** @type {string[]} */
  const problems = [];
  const u = typeof ev.journey === 'string' ? model.entities.get(ev.journey) : undefined;
  const behaviors = arr(ev.behaviors).filter((b) => typeof b === 'string');
  /** @type {Lowered} */
  const out = { scenario: { behaviors, steps: [], faults: arr(ev.faults).filter((f) => typeof f === 'string') }, plan: [], notModelled: [], problems };
  if (!u || u.kind !== 'uiScenario') { problems.push(`"${ev.journey}" is not a uiScenario`); return out; }
  const gap = Number.isInteger(ev.gap) && ev.gap > 0 ? ev.gap : 100;
  const events = contractEvents(model);
  const link = isObj(ev.link) ? ev.link : {};
  /** @type {Map<number, any>} */
  const acts = new Map(arr(ev.acts).filter((a) => isObj(a) && Number.isInteger(a.step)).map((a) => [a.step, a]));
  /** @type {Map<number, string>} */
  const exprs = new Map(arr(ev.expect).filter((x) => isObj(x) && Number.isInteger(x.step) && typeof x.expr === 'string').map((x) => [x.step, x.expr]));
  /** @type {string|null} */
  let screen = null;
  /** @type {Map<string, Record<string, any>>} values filled into each form, by input */
  const filled = new Map();
  const get = (/** @type {any} */ id, /** @type {string} */ kind) => {
    const e = typeof id === 'string' ? model.entities.get(id) : undefined;
    return e && e.kind === kind ? e : undefined;
  };
  /** @param {string} event @param {Record<string, any>} payload */
  const input = (event, payload) => {
    out.scenario.steps.push({ at: out.scenario.steps.length * gap, event, payload });
    return out.scenario.steps.length - 1;
  };
  /** @param {number} index @param {string} kind @param {string} why */
  const skip = (index, kind, why) => { out.notModelled.push({ index, kind, why }); out.plan.push({ index, kind, role: 'skip', note: why }); };
  /**
   * A call of a contract from a form or an action: its request event, and the screen its success opens.
   * @param {number} index @param {string} kind @param {Entity} via @param {Record<string, any>} payload
   */
  const call = (index, kind, via, payload) => {
    const c = via.data.contract;
    const ce = events.get(c) ?? {};
    const nav = via.data.onSuccess?.navigate?.screen;
    if (!ce.request) { skip(index, kind, `contract "${c}" of ${via.kind} "${via.id}" has no request event in the model`); return; }
    /** @type {PlanStep} */
    const p = { index, kind, role: 'act', note: `request "${ce.request}" of contract "${c}"`, input: input(ce.request, payload) };
    if (typeof nav === 'string') p.navigate = { screen: nav, response: ce.response ?? null };
    out.plan.push(p);
  };

  arr(u.data.steps).forEach((raw, index) => {
    const s = stepOf(raw);
    if (!s) { problems.push(`step ${index} of journey "${u.id}" is not one step`); return; }
    const [kind, v] = s;
    const mapped = acts.get(index);
    if (mapped) {
      if (!get(mapped.event, 'event')) { problems.push(`acts: step ${index} is mapped to "${mapped.event}", which is not an event`); return; }
      out.plan.push({ index, kind, role: 'act', note: `event "${mapped.event}" (mapped by the claim)`, input: input(mapped.event, isObj(mapped.payload) ? mapped.payload : {}) });
      return;
    }
    switch (kind) {
      case 'goto': {
        const sc = get(v?.screen, 'screen');
        if (!sc) { problems.push(`step ${index} goes to "${v?.screen}", which is not a screen`); return; }
        screen = sc.id;
        const vm = sc.data.viewModel;
        const req = typeof vm === 'string' ? events.get(vm)?.request : undefined;
        if (req) out.plan.push({ index, kind, role: 'act', bind: sc.id, note: `screen "${sc.id}", request "${req}" of its view model "${vm}"`, input: input(req, isObj(v.params) ? { ...v.params } : {}) });
        else out.plan.push({ index, kind, role: 'input', bind: sc.id, note: `screen "${sc.id}"${typeof vm === 'string' ? `; its view model "${vm}" has no request event, so nothing is delivered` : ''}` });
        return;
      }
      case 'fill': {
        const f = get(v?.form, 'form');
        const field = f ? arr(f.data.fields).find((x) => isObj(x) && x.name === v.field) : undefined;
        if (!f || !field) { skip(index, kind, 'a control filled by role and name is not part of any form of the model'); return; }
        filled.set(f.id, { ...(filled.get(f.id) ?? {}), [field.input]: v.value });
        out.plan.push({ index, kind, role: 'input', note: `input "${field.input}" of form "${f.id}"` });
        return;
      }
      case 'submit': {
        const f = get(v?.form, 'form');
        if (!f) { problems.push(`step ${index} submits "${v?.form}", which is not a form`); return; }
        call(index, kind, f, { ...(filled.get(f.id) ?? {}) });
        filled.delete(f.id);
        return;
      }
      case 'clickAction': {
        const a = get(v?.action, 'action');
        if (!a) { problems.push(`step ${index} presses "${v?.action}", which is not an action`); return; }
        call(index, kind, a, isObj(v.item) ? { ...v.item } : {});
        return;
      }
      case 'click': {
        // A button of the open screen: an action's label or a form's submit label.
        const name = v?.name;
        const a = screen && typeof name === 'string' ? (model.byKind.action ?? []).find((x) => x.data.screen === screen && x.data.label === name && x.data.forEach === undefined) : undefined;
        const f = screen && typeof name === 'string' && !a ? (model.byKind.form ?? []).find((x) => x.data.screen === screen && x.data.submitLabel === name) : undefined;
        if (a) call(index, kind, a, {});
        else if (f) { call(index, kind, f, { ...(filled.get(f.id) ?? {}) }); filled.delete(f.id); }
        else skip(index, kind, `no action or form of ${screen ? `screen "${screen}"` : 'the open screen'} is labelled ${JSON.stringify(name)}, and the claim maps no event to it (acts)`);
        return;
      }
      case 'goOffline': case 'goOnline': {
        const e = link[kind === 'goOffline' ? 'offline' : 'online'];
        if (typeof e !== 'string') { skip(index, kind, `the claim names no "link.${kind === 'goOffline' ? 'offline' : 'online'}" event`); return; }
        out.plan.push({ index, kind, role: 'act', note: `event "${e}" (the link)`, input: input(e, {}) });
        return;
      }
      case 'expectScreen': case 'waitFor': case 'expectNoEvent': {
        /** @type {NonNullable<PlanStep['checks']>} */
        const checks = {};
        if (kind === 'expectScreen') checks.screen = typeof v === 'string' ? v : v?.screen;
        if (kind === 'waitFor') checks.waitFor = v?.event;
        if (kind === 'expectNoEvent') checks.noEvent = v?.event;
        const x = exprs.get(index);
        if (x !== undefined) checks.expr = x;
        out.plan.push({ index, kind, role: 'expect', note: '', checks });
        return;
      }
      default: {
        const x = exprs.get(index);
        if (x !== undefined && !ACTING.has(kind)) { out.plan.push({ index, kind, role: 'expect', note: '', checks: { expr: x } }); return; }
        skip(index, kind, ACTING.has(kind) ? 'the model has no event for this action, and the claim maps none (acts)' : 'it reads the page (text, layout, attributes, requests or logs), which the model does not represent, and the claim maps no expression to it (expect)');
      }
    }
  });
  return out;
}

/** The id the lowered scenario of a journey claim runs under. @param {string} claimId */
export const journeyScenarioId = (claimId) => `${claimId}~journey`;

/**
 * The model with the lowered scenario added (the lowering reads an entity added to `entities` alone).
 * @param {Model} model @param {string} id @param {Lowered['scenario']} scenario @returns {Model}
 */
export function withScenario(model, id, scenario) {
  const entities = new Map(model.entities);
  entities.set(id, /** @type {Entity} */ ({ id, kind: 'scenario', owner: null, data: { name: id, ...scenario } }));
  return { ...model, entities };
}

/**
 * Check a journey's plan on one trace. Each acting step moves the journey to the delivery of its input; each
 * expectation holds at the first configuration from there, up to the next acting step's input, where all its
 * checks hold (a `waitFor` needs a delivery after where the journey is), and moves the journey there.
 * @param {PlanStep[]} plan @param {any} trace
 * @param {(expr: string, configs: any[]) => ({ok: true, value: boolean}|{ok: false, message: string})[]} evalBools
 * @returns {{verdict: 'holds'|'violated'|'inconclusive', explanation: string, journeyStep?: number, stepIndex?: number, checked: number}}
 */
export function checkJourneyTrace(plan, trace, evalBools) {
  const steps = arr(trace.steps);
  /** @param {number} i */
  const config = (i) => (i < 0 ? trace.initial : steps[i].config);
  /** The trace step at which input `n` was taken from the queue for the last time (a delay re-queues it). @param {number} n */
  const taken = (n) => { let at = -2; steps.forEach((s, i) => { if (s.event?.source?.kind === 'scenario' && s.event.source.step === n) at = i; }); return at; };
  const inputs = plan.filter((p) => p.input !== undefined);
  /** @type {Map<number, number>} input -> trace step */
  const takenAt = new Map(inputs.map((p) => [/** @type {number} */ (p.input), taken(/** @type {number} */ (p.input))]));
  /** @type {{from: number, screen: string}[]} */
  const screens = [];
  const screenAt = (/** @type {number} */ i) => { let s = /** @type {string|null} */ (null); for (const x of screens) if (x.from <= i) s = x.screen; return s; };
  const delivered = (/** @type {number} */ i, /** @type {string} */ e) => i >= 0 && steps[i].kind === 'deliver' && !steps[i].error && steps[i].event?.id === e;
  let cursor = -1;
  let checked = 0;
  for (const [k, p] of plan.entries()) {
    const next = plan.slice(k + 1).find((q) => q.input !== undefined);
    const nextAt = next ? /** @type {number} */ (takenAt.get(/** @type {number} */ (next.input))) : -2;
    const end = nextAt >= 0 ? nextAt - 1 : steps.length - 1;
    if (p.role === 'input' && p.bind) screens.push({ from: cursor, screen: p.bind });
    if (p.role === 'act') {
      const at = /** @type {number} */ (takenAt.get(/** @type {number} */ (p.input)));
      if (at < 0) return { verdict: 'inconclusive', journeyStep: p.index, checked, explanation: `the run ended (${trace.outcome}) before the input of journey step ${p.index} (${p.kind}) was taken` };
      cursor = at;
      if (p.bind) screens.push({ from: at, screen: p.bind });
      if (p.navigate) {
        const resp = p.navigate.response;
        let to = -1;
        if (resp) for (let i = at + 1; i <= end && to < 0; i++) if (delivered(i, resp)) to = i;
        if (to >= 0) screens.push({ from: to, screen: p.navigate.screen });
      }
      continue;
    }
    if (p.role !== 'expect' || !p.checks) continue;
    const c = p.checks;
    checked++;
    if (c.noEvent) {
      for (let i = cursor + 1; i <= end; i++) {
        if (delivered(i, c.noEvent)) return { verdict: 'violated', journeyStep: p.index, stepIndex: i, checked, explanation: `journey step ${p.index} (${p.kind}) expects no "${c.noEvent}", but step ${i} of the run delivered it` };
      }
    }
    const window = [];
    for (let i = Math.max(cursor, -1); i <= end; i++) window.push(i);
    const truths = c.expr !== undefined ? evalBools(c.expr, window.map(config)) : null;
    let found = -2;
    for (const [w, i] of window.entries()) {
      if (c.screen !== undefined && screenAt(i) !== c.screen) continue;
      if (c.waitFor !== undefined && !(i > cursor && delivered(i, c.waitFor))) continue;
      if (truths) {
        const t = truths[w];
        if (!t.ok) return { verdict: 'violated', journeyStep: p.index, stepIndex: i, checked, explanation: `the expression of journey step ${p.index} (${p.kind}), \`${c.expr}\`, cannot be evaluated: ${t.message}` };
        if (!t.value) continue;
      }
      found = i;
      break;
    }
    if (found === -2 && !(c.noEvent && c.screen === undefined && c.waitFor === undefined && c.expr === undefined)) {
      const what = [c.screen !== undefined ? `screen "${c.screen}" (the open screen was ${JSON.stringify(screenAt(end))})` : '', c.waitFor !== undefined ? `a delivery of "${c.waitFor}"` : '', c.expr !== undefined ? `\`${c.expr}\`` : ''].filter(Boolean).join(' and ');
      return { verdict: 'violated', journeyStep: p.index, stepIndex: end, checked, explanation: `journey step ${p.index} (${p.kind}) waited for ${what} from step ${cursor} of the run to ${next ? `the input of journey step ${next.index}` : 'the end of the run'} (step ${end}), and it never held` };
    }
    if (found !== -2) cursor = found;
  }
  return { verdict: 'holds', checked, explanation: `every modelled expectation of the journey held (${checked})` };
}

/**
 * The rules of a journey claim's parameters that the generic parameter checks do not cover.
 * @param {Model} model @param {any} ev
 * @returns {{code: string, message: string, sub: (string|number)[]}[]}
 */
export function journeyDiagnostics(model, ev) {
  /** @type {{code: string, message: string, sub: (string|number)[]}[]} */
  const out = [];
  const u = typeof ev.journey === 'string' ? model.entities.get(ev.journey) : undefined;
  const steps = u && u.kind === 'uiScenario' ? arr(u.data.steps).map(stepOf) : [];
  const kindAt = (/** @type {any} */ i) => (Number.isInteger(i) && i >= 0 && i < steps.length ? steps[i]?.[0] ?? null : null);
  const isEvent = (/** @type {any} */ id) => typeof id === 'string' && model.entities.get(id)?.kind === 'event';
  if (ev.link !== undefined) {
    if (!isObj(ev.link) || Object.keys(ev.link).some((k) => k !== 'offline' && k !== 'online')) out.push({ code: 'claim.journey.link', message: '"link" is {offline?, online?}: the events a goOffline and a goOnline step deliver.', sub: ['link'] });
    else for (const k of ['offline', 'online']) if (ev.link[k] !== undefined && !isEvent(ev.link[k])) out.push({ code: 'claim.journey.link', message: `"link.${k}" ${JSON.stringify(ev.link[k])} is not an event.`, sub: ['link', k] });
  }
  /** @param {string} name @param {string[]} keys @param {(x: any, i: number) => void} each */
  const entries = (name, keys, each) => {
    if (ev[name] === undefined) return;
    if (!Array.isArray(ev[name])) { out.push({ code: `claim.journey.${name}`, message: `"${name}" is a list of {${keys.join(', ')}}.`, sub: [name] }); return; }
    const seen = new Set();
    ev[name].forEach((/** @type {any} */ x, /** @type {number} */ i) => {
      if (!isObj(x) || Object.keys(x).some((k) => !keys.includes(k))) { out.push({ code: `claim.journey.${name}`, message: `Entry ${i} of "${name}" is {${keys.join(', ')}}.`, sub: [name, i] }); return; }
      if (kindAt(x.step) === null) { out.push({ code: `claim.journey.${name}`, message: `Entry ${i} of "${name}" names step ${JSON.stringify(x.step)}, which is not a step of journey "${ev.journey}" (steps count from 0).`, sub: [name, i, 'step'] }); return; }
      if (seen.has(x.step)) out.push({ code: `claim.journey.${name}`, message: `Step ${x.step} is named twice in "${name}".`, sub: [name, i, 'step'] });
      seen.add(x.step);
      each(x, i);
    });
  };
  entries('acts', ['step', 'event', 'payload'], (x, i) => {
    if (!ACTING.has(/** @type {string} */ (kindAt(x.step)))) out.push({ code: 'claim.journey.acts', message: `Step ${x.step} is a ${kindAt(x.step)} step, which does not act; only an acting step is mapped to an event.`, sub: ['acts', i, 'step'] });
    if (!isEvent(x.event)) out.push({ code: 'claim.journey.acts', message: `${JSON.stringify(x.event)} is not an event.`, sub: ['acts', i, 'event'] });
    if (x.payload !== undefined && !isObj(x.payload)) out.push({ code: 'claim.journey.acts', message: '"payload" is an object.', sub: ['acts', i, 'payload'] });
  });
  entries('expect', ['step', 'expr'], (x, i) => {
    if (ACTING.has(/** @type {string} */ (kindAt(x.step)))) out.push({ code: 'claim.journey.expect', message: `Step ${x.step} is a ${kindAt(x.step)} step, which acts; an expression is checked at an expectation step.`, sub: ['expect', i, 'step'] });
    if (typeof x.expr !== 'string') out.push({ code: 'claim.journey.expect', message: '"expr" is an expression over the behaviours the claim runs.', sub: ['expect', i, 'expr'] });
  });
  if (ev.gap !== undefined && !(Number.isInteger(ev.gap) && ev.gap > 0)) out.push({ code: 'claim.journey.gap', message: '"gap" is a positive whole number of ticks between acting steps.', sub: ['gap'] });
  return out;
}

/** The expressions of a journey claim, with where each is. @param {any} ev @returns {{expr: string, sub: (string|number)[]}[]} */
export function journeyExprs(ev) {
  return arr(ev.expect).flatMap((x, i) => (isObj(x) && typeof x.expr === 'string' ? [{ expr: x.expr, sub: ['expect', i, 'expr'] }] : []));
}

