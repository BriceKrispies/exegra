// Commands that measure the running system and relate the measurements to the model (docs/fidelity.md): measure
// records probe readings of the Lean core running each scenario; fit sets a model's coefficients from recorded runs.

import fs from 'node:fs';
import path from 'node:path';
import { measureRuns, measureHeader, leanBuild } from '../tools/measure.js';
import { variantsOf } from '../tools/record-goldens.js';
import { traceDigest } from '../src/core/recorded-trace.js';
import { PROBE_READINGS } from '../src/core/probes.js';
import { fitParameters, preregistrationOf } from '../src/core/claims/fidelity.js';
import { CliError, usage, INLINE_OPTIONS, listValue, requireModel, requireEntity, positional, loadProject, positiveInt, REPO_ROOT } from './context.js';

/** @type {Record<string, import('./context.js').CommandDef>} */
export const MEASURE_COMMANDS = {
  measure: {
    usage: 'measure [--scenarios a,b] [--variants] [--repeat N] [--probes a,b] [--out <file.jsonl>] [--append]',
    summary: 'Run the engine call of each scenario of the project alone on a fresh instance of the Lean core, --repeat times (default 3), and record what it received and replied and what the probes read (docs/fidelity.md, "Recording"): rows engine-call-started {inputBytes}, engine-call-replied {outputBytes, steps, hiddenSteps, values, stringBytes} and engine-call-finished with measures, one run per scenario, named <project>/<scenario>; --variants measures instead the fault variants of each scenario that declares faults: with none of them (<scenario>--none) and, when it declares several, with each alone (<scenario>--<fault>), as the conformance goldens do; the scenarios as declared are what a run without it measures. A reading the registry marks deterministic must repeat exactly, or the run is not recorded (skipped, reason nondeterministic). --out writes the rows as JSON Lines with a header (the tool, the Lean build, the Node version, the date), --append adds the runs to an existing file without a second header. Prints the runs, what was skipped and the digest of the file.',
    options: { scenarios: { type: 'string' }, variants: { type: 'boolean' }, repeat: { type: 'string' }, probes: { type: 'string' }, out: { type: 'string' }, append: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const all = (model.byKind.scenario ?? []).map((s) => s.id);
      const wanted = ctx.values.scenarios ? listValue(ctx.values.scenarios) : all;
      for (const s of wanted) if (!all.includes(s)) throw new CliError('entity.unknown', `Scenario "${s}" does not exist.`);
      const probes = ctx.values.probes ? listValue(ctx.values.probes) : Object.keys(PROBE_READINGS);
      for (const p of probes) if (!PROBE_READINGS[p]) throw usage('invalid-argument', `"${p}" is not a reading of the probe registry (${Object.keys(PROBE_READINGS).join(', ')}).`);
      const repeat = Number(positiveInt(ctx.values.repeat, "repeat", 3));
      // An inline specification (--spec) is named by its directory relative to the repository.
      const prefix = typeof ctx.values.spec === 'string' ? path.relative(REPO_ROOT, path.dirname(path.resolve(process.cwd(), ctx.values.spec))).split(path.sep).join('/') : ctx.projectName;
      const runs = wanted.flatMap((s) => (ctx.values.variants === true ? variantsOf(model, s).filter((v) => v.name !== s) : [{ name: s, scenarioId: s, faults: undefined }])
        .map((v) => ({ id: `${prefix}/${v.name}`, scenario: v.scenarioId, faults: v.faults })));
      const m = measureRuns(model, runs, { repeat, probes });
      /** @type {{file: string, digest: string}|null} */
      let written = null;
      if (typeof ctx.values.out === 'string') {
        const file = path.resolve(process.cwd(), ctx.values.out);
        const lines = m.rows.map((r) => JSON.stringify(r));
        const append = ctx.values.append === true && fs.existsSync(file);
        let before = '';
        if (append) {
          // The header names the one build every run of the file measured: appending runs of another build (or to a
          // file with no header) would make it false, so it is refused; the appended project joins its list.
          const [first, ...rest] = fs.readFileSync(file, 'utf8').split('\n');
          let head;
          try { head = JSON.parse(first).header; } catch { head = undefined; }
          if (!head || typeof head !== 'object') throw new CliError('measure.append', `${ctx.values.out} has no exegra measure header to append under.`);
          if (head.build !== leanBuild()) throw new CliError('measure.append', `${ctx.values.out} measured build ${head.build}; the Lean core now is ${leanBuild()}. Measure into a new file.`);
          if (head.repeat !== repeat) throw new CliError('measure.append', `${ctx.values.out} was measured with --repeat ${head.repeat}, not ${repeat}.`);
          if (!head.projects.includes(prefix)) head.projects = [...head.projects, prefix];
          before = [JSON.stringify({ header: head }), ...rest].join('\n');
        } else {
          lines.unshift(JSON.stringify(measureHeader({ build: leanBuild(), date: new Date().toISOString().slice(0, 10), repeat, projects: [prefix], node: process.version })));
        }
        // A run of no scenarios appends nothing (not a blank line).
        fs.writeFileSync(file, before + (lines.length ? lines.join('\n') + '\n' : ''));
        written = { file: ctx.values.out, digest: traceDigest(fs.readFileSync(file, 'utf8')) };
      }
      const runsOut = [];
      for (let i = 0; i < m.rows.length; i += 3) {
        runsOut.push({ run: m.rows[i].run, inputBytes: m.rows[i].payload.inputBytes, outputBytes: m.rows[i + 1].payload.outputBytes, steps: m.rows[i + 1].payload.steps, hiddenSteps: m.rows[i + 1].payload.hiddenSteps, measures: m.rows[i + 2].measures });
      }
      return { result: { runs: runsOut, skipped: m.skipped, repeat, build: leanBuild(), written }, semanticHash: project.semanticHash };
    },
  },
  fit: {
    usage: 'fit <claimId> [--out <ops.json>] [--preregister [--holdout-list <file>] [--replace]]',
    summary: 'Fit the parameters of a fidelity claim on its fit runs (docs/fidelity.md, "4. Fit and hold-out"): exact weighted least squares over the recorded runs the claim does not hold out, minimising the squared relative error, each parameter (a behaviour variable) set to its coefficient times its scale, rounded. Never reads a hold-out run. Prints the coefficients and the operations that set the variables; --out writes the operations for exegra apply --file. With --preregister the operations also record the claim\'s pre-registration (claim fidelity-preregistration-enforced): the digests of its model form and its fit runs and, with --holdout-list (a file of run ids, one per line, the hold-out runs to be measured), of its hold-out runs; commit them before measuring the hold-out runs. A claim already registered is refused unless --replace. Changes nothing itself.',
    options: { out: { type: 'string' }, preregister: { type: 'boolean' }, 'holdout-list': { type: 'string' }, replace: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const claim = requireEntity(model, positional(ctx, 0, 'claimId'), 'claim');
      const ev = /** @type {any} */ (claim.data).evaluate;
      if (ev?.method !== 'fidelity') throw new CliError('fit.method', `Claim "${claim.id}" is not a fidelity claim.`);
      const f = fitParameters(model, ev);
      if (!f.ok) throw new CliError('fit.failed', /** @type {string} */ (f.explanation));
      /** @type {Map<string, any[]>} */
      const vars = new Map();
      const targets = (f.values ?? []).flatMap((/** @type {any} */ v) => [v, ...(v.also ?? []).map((/** @type {any} */ a) => ({ ...a, value: v.value }))]);
      for (const v of targets) {
        const b = model.entities.get(v.behavior);
        if (b?.kind !== 'behavior') throw new CliError('entity.unknown', `Behavior "${v.behavior}" does not exist.`);
        const list = vars.get(v.behavior) ?? JSON.parse(JSON.stringify(/** @type {any} */ (b.data).variables ?? []));
        const x = list.find((/** @type {any} */ y) => y && y.name === v.variable);
        if (!x) throw new CliError('entity.unknown', `Behavior "${v.behavior}" has no variable "${v.variable}".`);
        x.initial = v.value;
        vars.set(v.behavior, list);
      }
      const ops = [...vars].map(([id, value]) => ({ type: 'SetProperty', id, property: 'variables', value }));
      /** @type {any} */
      let preregistration = null;
      if (ctx.values.preregister) {
        if (ev.preregistration && !ctx.values.replace) throw new CliError('fit.registered', `Claim "${claim.id}" is already pre-registered; registering again changes what its verdict means, so it needs --replace (and the history shows it).`);
        /** @type {string[]} */
        let holdout = [];
        if (typeof ctx.values['holdout-list'] === 'string') holdout = fs.readFileSync(path.resolve(process.cwd(), ctx.values['holdout-list']), 'utf8').split(/\r?\n/).map((x) => x.trim()).filter(Boolean);
        const all = preregistrationOf(model, ev, /** @type {string[]} */ (f.allFitRuns), holdout);
        preregistration = { form: all.form, fitRuns: all.fitRuns, ...(holdout.length ? { holdoutRuns: all.holdoutRuns } : {}) };
        ops.push({ type: 'SetProperty', id: claim.id, property: 'evaluate', value: { ...ev, preregistration } });
      }
      if (typeof ctx.values.out === 'string') fs.writeFileSync(path.resolve(process.cwd(), ctx.values.out), JSON.stringify(ops, null, 2) + '\n');
      return { result: { claim: claim.id, file: f.file, digest: f.digest, fitRuns: f.fitRuns, holdoutRuns: f.holdoutRuns, parameters: f.values, preregistration, ops }, semanticHash: project.semanticHash };
    },
  },
};
