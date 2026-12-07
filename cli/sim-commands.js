// Commands that run or explore behaviour: simulate, replay, prove, integrity, prove-integrity and trace.

import fs from 'node:fs';
import path from 'node:path';
import { evaluateIntegrity, counterexampleJson } from '../src/core/integrity.js';
import { proveIntegrity } from '../tools/prove-integrity.js';
import { checkTrace } from '../src/core/claims.js';
import { requestLog } from '../src/core/contract-trace.js';
import { runEngine } from '../src/core/engine.js';
import { parseRecordedTrace, mapTraceRows, traceDigest } from '../src/core/recorded-trace.js';
import { replayRecordedTrace } from '../src/core/replay.js';
import { replayClaimViolations, replayTimingOpts } from '../src/core/claims/replays.js';
import { proveScenario, ProveError } from '../tools/prove.js';
import { stableStringify } from '../src/core/stable-json.js';
import { parseLevels } from './composition-commands.js';
import { simulateRequest, simulateQuery, SimulationError } from '../src/core/request-sim.js';
import { behaviorsAtLevels, inputWith, environmentReport, scenarioCut } from '../src/core/composition.js';
import { CliError, usage, INLINE_OPTIONS, listValue, requireEntity, requireModel, positional, resolveFaults, loadProject, modelWithRules, selectRules, runTrace, positiveInt } from './context.js';

/** @typedef {import('../src/core/types.js').Model} Model */
/** @typedef {import('../src/core/types.js').Entity} Entity */
/** @typedef {import('../src/core/types.js').Diagnostic} Diagnostic */
/** @typedef {import('./context.js').CommandDef} CommandDef */

/**
 * simulate --contract: one request on the Lean request step.
 * @param {Model} model @param {Record<string, any>} v
 */
function simulateRequestCommand(model, v) {
  if (typeof v.state !== 'string') throw new CliError('simulate.request', 'simulate --contract needs --state, the world state the request runs against.');
  /** @type {any} */
  let input = {};
  if (typeof v.input === 'string') {
    try { input = JSON.parse(v.input); } catch (err) { throw new CliError('simulate.request', `--input is not JSON: ${/** @type {Error} */ (err).message}`); }
    if (input === null || typeof input !== 'object' || Array.isArray(input)) throw new CliError('simulate.request', '--input is a JSON object of the inputs of the contract by name.');
  }
  /** @type {any} */
  let concurrent;
  if (typeof v.concurrent === 'string') {
    try { concurrent = JSON.parse(v.concurrent); } catch (err) { throw new CliError('simulate.request', `--concurrent is not JSON: ${/** @type {Error} */ (err).message}`); }
    if (concurrent === null || typeof concurrent !== 'object' || typeof concurrent.contract !== 'string') throw new CliError('simulate.request', '--concurrent is a JSON object {contract, input?, as?, tenant?}: a second request against the same world state.');
    if (v.backend === undefined) throw new CliError('simulate.request', '--concurrent needs --backend: the two requests meet in the database model.');
  }
  let schedule;
  if (typeof v.interleave === 'string') {
    schedule = v.interleave.split(',').map((x) => Number(x.trim()));
    if (!schedule.every((x) => x === 1 || x === 2)) throw new CliError('simulate.request', '--interleave lists 1 and 2, separated by commas: which request sends its next statement, in turn.');
  }
  let r;
  try {
    r = simulateRequest(model, { contract: v.contract, input, as: v.as, tenant: v.tenant, state: v.state },
      { backend: v.backend, ...(concurrent ? { concurrent: { state: v.state, ...concurrent } } : {}), schedule });
  } catch (err) {
    if (err instanceof SimulationError) throw new CliError('simulate.request', err.message);
    throw err;
  }
  process.stderr.write(`${r.tree}
`);
  return r;
}

/**
 * simulate --query: one query term with its output against a world state.
 * @param {Model} model @param {Record<string, any>} v
 */
function simulateQueryCommand(model, v) {
  if (typeof v.state !== 'string') throw new CliError('simulate.query', 'simulate --query needs --state, the world state the query reads.');
  let query;
  try { query = JSON.parse(v.query); } catch (err) { throw new CliError('simulate.query', `--query is not JSON: ${/** @type {Error} */ (err).message}`); }
  let r;
  try {
    r = simulateQuery(model, { query, state: v.state, as: v.as, tenant: v.tenant, contract: v.contract });
  } catch (err) {
    if (err instanceof SimulationError) throw new CliError('simulate.query', err.message);
    throw err;
  }
  process.stderr.write(`${r.tree}
`);
  return r;
}

/** @type {Record<string, CommandDef>} */
export const SIM_COMMANDS = {
  simulate: {
    usage: 'simulate <scenarioId> [--faults a,b] [--level <abstraction>=abstract|members|finest,...] [--steps] | simulate --contract C --state WORLDSTATE [--input JSON] [--as PRINCIPAL] [--tenant T] [--backend sqlite|postgres [--concurrent JSON] [--interleave 1,2,...]] | simulate --query JSON --state WORLDSTATE [--as PRINCIPAL] [--tenant T] [--contract C]',
    summary: 'Run a scenario and check the invariant and temporal claims and the contract events that apply to its trace. Contract events are also listed as a request log. The result names the behavioural cut of the scenario and its environment report (events an omitted element would receive with no environment assumption: scenario.environment-unassumed). --level runs regions at another level than the scenario declares (docs/composition.md): the cut is always given on the command line or in the scenario, never taken from a view. With --contract it instead runs one request to a derived contract that loads from the store, as a principal in a tenant against a world state, on the Lean request step (docs/request-simulation.md), and prints its phases as a tree on stderr (result.tree). With --backend it also prints the SQL each store operation sends on that backend, statement by statement with its bound parameters, and, when the specification imports that backend model library, what the model does with each statement (a lock wait, a snapshot, an error); --concurrent runs a second request {contract, input, as, tenant} against the same state and gives the model the statements of the two requests interleaved (--interleave, by default alternating; docs/store-sql.md). With --query it evaluates one relational query term (from, join, where, orderBy, limit, select or groupBy with aggregates; docs/request-simulation.md, section 14) on the Lean core against a world state, reading as the principal in the tenant through the visibility of the load phase (with --contract, the row access and tenant scope), and prints the rows.',
    options: { faults: { type: 'string' }, level: { type: 'string' }, steps: { type: 'boolean' }, contract: { type: 'string' }, input: { type: 'string' }, as: { type: 'string' }, tenant: { type: 'string' }, state: { type: 'string' }, query: { type: 'string' }, backend: { type: 'string' }, concurrent: { type: 'string' }, interleave: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      if (typeof ctx.values.query === 'string') return { result: simulateQueryCommand(model, ctx.values), semanticHash: project.semanticHash };
      if (typeof ctx.values.contract === 'string') return { result: simulateRequestCommand(model, ctx.values), semanticHash: project.semanticHash };
      const id = requireEntity(model, positional(ctx, 0, 'scenarioId'), 'scenario').id;
      const faults = resolveFaults(model, ctx.values.faults);
      const levels = parseLevels(ctx.values.level);
      /** @type {any} */
      let at = null;
      /** @type {any} */
      let trace;
      if (Object.keys(levels).length) {
        try { at = behaviorsAtLevels(model, id, levels, faults); } catch (err) { throw new CliError('simulate.level', /** @type {Error} */ (err).message); }
        trace = runEngine(inputWith(model, id, at.behaviors, at.faults));
      } else trace = runTrace(model, id, faults);
      // A scenario whose output is metrics has a trace with no steps: report what it measured.
      if (!Array.isArray(trace.steps)) {
        return {
          result: {
            scenarioId: id,
            faults: trace.faults,
            outcome: trace.outcome,
            stepCount: trace.stepsTaken,
            final: trace.final,
            metrics: trace.metrics,
            cut: scenarioCut(model, id),
            ...(at ? { atLevels: at } : {}),
            checks: [],
            diagnostics: [{ severity: 'info', code: 'simulate.metrics-only', message: `Scenario "${id}" outputs metrics, so its trace holds no steps: the claims and contract checks over steps need a scenario with output "trace".`, entityId: id }],
          },
          semanticHash: project.semanticHash,
        };
      }
      const env = environmentReport(model, id, trace, at?.behaviors);
      /** @type {Record<string, any>} */
      const result = {
        scenarioId: id,
        faults: trace.faults,
        outcome: trace.outcome,
        stepCount: trace.steps.length,
        final: trace.final,
        checks: checkTrace(model, trace),
        cut: scenarioCut(model, id),
        ...(at ? { atLevels: at } : {}),
        environment: { assumed: env.assumed, unassumed: env.unassumed },
        diagnostics: env.unassumed.map((u) => ({ severity: 'warning', code: 'scenario.environment-unassumed', message: `Step ${u.step} delivers "${u.event}"${u.emitter ? ` from ${u.emitter}` : ''}, which no running machine reacts to and which ${u.receivers.map((r) => `"${r}"`).join(', ')} would receive, but the scenario declares no environment assumption for ${u.receivers.length === 1 ? 'it' : 'them'}.`, entityId: id })),
      };
      const log = requestLog(model, trace);
      if (log.length) result.requestLog = log.map((e) => `#${e.step} t=${e.time} ${e.text}`);
      if (ctx.values.steps === true) result.steps = trace.steps;
      return { result, semanticHash: project.semanticHash };
    },
  },

  replay: {
    usage: 'replay <scenarioId | behavior,behavior,...> --trace <file.jsonl> [--event-map <file.json>] [--bound N] [--open] [--tolerance T] [--time-scale S] [--untimed]',
    summary: 'Replay a trace recorded outside Exegra (JSON Lines rows {time, event, payload?, states?}) through the behaviours of a scenario, or of the listed behaviours, one recorded event at a time, and report the first divergence: the event, its index and why (not-allowed, state, missing, unpredicted, payload, unknown-event, error, time). Each output the model predicts must be recorded within the delay of the effect that emitted it (a fixed delay exactly, a distribution within its support), give or take --tolerance recorded time units (default 0); --time-scale is recorded time units per model tick (default 1); --untimed, or a row without a time, turns the time check off. The state-invariant and temporal claims that list the scenario are evaluated on the replayed run, and each violation is listed (claims: claim id, row index, why); the verdict is diverges, violates or replays. Prints the digest of the file, which a replays claim or a trace workload names. --event-map is a JSON file mapping recorded event names to event ids; --open keeps outputs still awaited at the end from counting as missing. Changes nothing.',
    options: { trace: { type: 'string' }, 'event-map': { type: 'string' }, bound: { type: 'string' }, open: { type: 'boolean' }, tolerance: { type: 'string' }, 'time-scale': { type: 'string' }, untimed: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const what = positional(ctx, 0, 'scenarioId | behaviors');
      const target = model.entities.get(what)?.kind === 'scenario' ? { scenario: what } : { behaviors: listValue(what).map((b) => requireEntity(model, b, 'behavior').id) };
      if (typeof ctx.values.trace !== 'string') throw usage('missing-argument', 'Give the recorded trace with --trace <file.jsonl>.');
      const file = path.resolve(process.cwd(), ctx.values.trace);
      if (!fs.existsSync(file)) throw new CliError('replay.trace', `The recorded trace ${ctx.values.trace} does not exist.`);
      const text = fs.readFileSync(file, 'utf8');
      const parsed = parseRecordedTrace(text);
      if (parsed.problems.length) throw new CliError('replay.trace', `The recorded trace ${ctx.values.trace} is malformed: ${parsed.problems.slice(0, 5).join('; ')}.`);
      /** @type {any} */
      let eventMap;
      if (typeof ctx.values['event-map'] === 'string') {
        try { eventMap = JSON.parse(fs.readFileSync(path.resolve(process.cwd(), ctx.values['event-map']), 'utf8')); } catch (e) { throw new CliError('replay.event-map', `The event map could not be read: ${/** @type {Error} */ (e).message}`); }
      }
      const mapped = mapTraceRows(parsed.rows, eventMap);
      if (mapped.problems.length) throw new CliError('replay.event-map', mapped.problems.join('; '));
      const bound = ctx.values.bound === undefined ? undefined : Number(ctx.values.bound);
      if (bound !== undefined && !(Number.isInteger(bound) && bound > 0)) throw usage('invalid-argument', '--bound takes a positive whole number.');
      const num = (/** @type {string} */ flag) => (ctx.values[flag] === undefined ? undefined : Number(ctx.values[flag]));
      const timingOpts = replayTimingOpts({ tolerance: num('tolerance'), timeScale: num('time-scale'), untimed: ctx.values.untimed === true });
      if (!timingOpts.ok) throw usage('invalid-argument', timingOpts.explanation);
      const r = replayRecordedTrace(model, target, mapped.rows, { bound, open: ctx.values.open === true, ...timingOpts.opts });
      const violations = replayClaimViolations(model, r.trace);
      const where = (/** @type {any} */ d) => ({ index: d.stepIndex, event: d.event, time: mapped.rows[d.stepIndex]?.time ?? null, kind: d.kind, explanation: d.explanation, ...(d.behavior ? { behavior: d.behavior } : {}), ...(d.transition ? { transition: d.transition } : {}), ...(d.kind === 'time' ? { direction: d.direction, expected: d.expected, recorded: d.recorded } : {}) });
      return {
        result: {
          trace: { file: ctx.values.trace, digest: traceDigest(text), rows: parsed.rows.length, replayed: mapped.rows.length, skipped: mapped.skipped },
          ...target,
          verdict: r.first ? 'diverges' : violations.length ? 'violates' : 'replays',
          first: r.first ? where(r.first) : null,
          divergences: r.divergences.map(where),
          pending: r.pending,
          timing: r.timing,
          claims: violations.map((v) => ({ ...v, time: v.index === null ? null : mapped.rows[v.index]?.time ?? null })),
        },
        semanticHash: project.semanticHash,
      };
    },
  },
  prove: {
    usage: 'prove <scenarioId> [--bound N] [--max-states N] [--timeout S] [--steps] [--module]',
    summary: 'Explore every configuration of a scenario within a bound (every order of simultaneous events, every subset of its faults) with the verified explorer of the Lean semantics, and check each state-invariant claim that lists it in Lean: holds for all N configurations (with a closed-set certificate of the states visited), or a counterexample run, or incomplete because a run hit the bound or the state budget truncated the search. Temporal claims (never, precedes, eventually) are checked on every complete run: holds, a violating run, or incomplete. Liveness claims (GF, FG under the weak fairness their assumptions declare) are proved by a ranking, violated by a lasso (flagged when it is a Zeno run), incomplete or not supported. --module writes formal/Exegra/Proofs/<Scenario>.lean, a module the kernel checks with the standard axioms only, stating the invariant of each state-invariant claim that holds. Needs lake.',
    options: { bound: { type: 'string' }, 'max-states': { type: 'string' }, timeout: { type: 'string' }, steps: { type: 'boolean' }, module: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = requireEntity(model, positional(ctx, 0, 'scenarioId'), 'scenario').id;
      /** @param {string} name */
      const count = (name) => positiveInt(ctx.values[name], `--${name}`);
      const timeout = count('timeout');
      try {
        const result = proveScenario(model, id, { bound: count('bound'), maxStates: count('max-states'), timeoutMs: timeout === undefined ? undefined : timeout * 1000, withSteps: ctx.values.steps === true, module: ctx.values.module === true, log: ctx.log });
        return { result, semanticHash: project.semanticHash };
      } catch (err) {
        if (err instanceof ProveError) throw new CliError(err.code, err.message);
        throw err;
      }
    },
  },

  integrity: {
    usage: 'integrity [<ruleId>] [--rules <file>] [--limit N]',
    summary: 'Evaluate the integrity rules (or one): holds with the number of instances checked, or violated with counterexamples (bindings, entity ids, lines); vacuous rules are flagged. --rules adds rules from a JSON file in memory. Fails when an error rule is violated or a rule is invalid.',
    options: { rules: { type: 'string' }, limit: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = modelWithRules(ctx, project);
      const ids = new Set(selectRules(ctx, model));
      const limit = ctx.values.limit === undefined ? 20 : Number(ctx.values.limit);
      if (!Number.isInteger(limit) || limit < 0) throw usage('invalid-argument', '--limit must be a non-negative integer.');
      const rules = evaluateIntegrity(model).filter((r) => ids.has(r.ruleId)).map((r) => ({
        ruleId: r.ruleId, severity: r.severity, status: r.status, statement: r.statement,
        instances: r.instances, vacuous: r.vacuous, counterexampleCount: r.counterexamples.length,
        counterexamples: r.counterexamples.slice(0, limit).map((c) => counterexampleJson(model, c)),
        ms: Math.round(r.ms * 10) / 10, ...(r.problem ? { problem: r.problem } : {}),
      }));
      const result = { total: rules.length, holds: rules.filter((r) => r.status === 'holds').length, violated: rules.filter((r) => r.status === 'violated').length, invalid: rules.filter((r) => r.status === 'invalid').length, rules };
      const failing = rules.filter((r) => r.status === 'invalid' || (r.status === 'violated' && r.severity === 'error'));
      if (failing.length) throw new CliError('integrity.violated', `${failing.length} integrity rule(s) violated or invalid: ${failing.map((r) => r.ruleId).join(', ')}.`, { result });
      return { result, semanticHash: project.semanticHash };
    },
  },

  'prove-integrity': {
    usage: 'prove-integrity [<ruleId>] [--rules <file>] [--max-witnesses N] [--timeout S] [--max-candidates N]',
    summary: 'Prove or refute integrity rules in Lean: holds (a kernel-checked proof by reflection), violated (a kernel-checked refutation from each concrete witness, up to --max-witnesses, default 10), or incomplete. The Lean checker and the JavaScript evaluator must agree. Each Lean process stops after --timeout seconds (default 300), and a rule whose relations have more than --max-candidates candidate tuples (default 500) is not sent to the kernel; both make the rule incomplete. Needs lake. Fails when a rule is incomplete.',
    options: { rules: { type: 'string' }, 'max-witnesses': { type: 'string' }, timeout: { type: 'string' }, 'max-candidates': { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = modelWithRules(ctx, project);
      const ids = selectRules(ctx, model);
      const mw = ctx.values['max-witnesses'] === undefined ? undefined : Number(ctx.values['max-witnesses']);
      if (mw !== undefined && !(Number.isInteger(mw) && mw >= 1)) throw usage('invalid-argument', '--max-witnesses must be a positive integer.');
      const to = ctx.values.timeout === undefined ? undefined : Number(ctx.values.timeout);
      if (to !== undefined && !(Number.isFinite(to) && to > 0)) throw usage('invalid-argument', '--timeout must be a positive number of seconds.');
      const mc = ctx.values['max-candidates'] === undefined ? undefined : Number(ctx.values['max-candidates']);
      if (mc !== undefined && !(Number.isInteger(mc) && mc >= 0)) throw usage('invalid-argument', '--max-candidates must be a non-negative integer.');
      let rules;
      try {
        rules = proveIntegrity(model, ids, { maxWitnesses: mw, timeoutMs: to === undefined ? undefined : Math.round(to * 1000), maxCandidates: mc, log: ctx.log });
      } catch (err) {
        if (err instanceof ProveError) throw new CliError(err.code, err.message);
        throw err;
      }
      const result = { total: rules.length, holds: rules.filter((r) => r.result === 'holds').length, violated: rules.filter((r) => r.result === 'violated').length, incomplete: rules.filter((r) => r.result === 'incomplete').length, rules };
      if (result.incomplete) throw new CliError('integrity.incomplete', `${result.incomplete} rule(s) could not be decided in Lean.`, { result });
      return { result, semanticHash: project.semanticHash };
    },
  },

  trace: {
    usage: 'trace <scenarioId> [--faults a,b] [--out <file>]',
    summary: 'The complete trace of a scenario. With --out, the trace is written as stable JSON to that file.',
    options: { faults: { type: 'string' }, out: { type: 'string' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const id = requireEntity(model, positional(ctx, 0, 'scenarioId'), 'scenario').id;
      const trace = runTrace(model, id, resolveFaults(model, ctx.values.faults));
      if (ctx.values.out === undefined) return { result: trace, semanticHash: project.semanticHash };
      const target = path.resolve(process.cwd(), ctx.values.out);
      fs.mkdirSync(path.dirname(target), { recursive: true });
      fs.writeFileSync(target, `${stableStringify(trace, 2)}\n`, 'utf8');
      return { result: { written: target, stepCount: Array.isArray(trace.steps) ? trace.steps.length : /** @type {any} */ (trace).stepsTaken }, semanticHash: project.semanticHash };
    },
  },
};
