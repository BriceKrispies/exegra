// Commands that measure the running system and relate the measurements to the model (docs/fidelity.md): measure
// records probe readings of the Lean core running each scenario; fit sets a model's coefficients from recorded runs.

import fs from 'node:fs';
import path from 'node:path';
import { measureRuns, measureHeader } from '../tools/measure.js';
import { traceDigest } from '../src/core/recorded-trace.js';
import { PROBE_READINGS } from '../src/core/probes.js';
import { CliError, usage, INLINE_OPTIONS, listValue, requireModel, loadProject, positiveInt, REPO_ROOT } from './context.js';

/** The key of the Lean core's build, which a recording names so that a reading is tied to the code it measured. */
function leanBuild() {
  try {
    const info = JSON.parse(fs.readFileSync(path.join(REPO_ROOT, 'src/engine/lean/build-info.json'), 'utf8'));
    return typeof info.linkKey === 'string' ? info.linkKey : typeof info.key === 'string' ? info.key : null;
  } catch {
    return null;
  }
}

/** @type {Record<string, import('./context.js').CommandDef>} */
export const MEASURE_COMMANDS = {
  measure: {
    usage: 'measure [--scenarios a,b] [--repeat N] [--probes a,b] [--out <file.jsonl>] [--append]',
    summary: 'Run the engine call of each scenario of the project alone on a fresh instance of the Lean core, --repeat times (default 3), and record what it received and replied and what the probes read (docs/fidelity.md, "Recording"): rows engine-call-started {inputBytes}, engine-call-replied {outputBytes, steps} and engine-call-finished with measures, one run per scenario, named <project>/<scenario>. A reading the registry marks deterministic must repeat exactly, or the run is not recorded (skipped, reason nondeterministic). --out writes the rows as JSON Lines with a header (the tool, the Lean build, the Node version, the date), --append adds the runs to an existing file without a second header. Prints the runs, what was skipped and the digest of the file.',
    options: { scenarios: { type: 'string' }, repeat: { type: 'string' }, probes: { type: 'string' }, out: { type: 'string' }, append: { type: 'boolean' }, ...INLINE_OPTIONS },
    run: async (ctx) => {
      const { project } = await loadProject(ctx);
      const model = requireModel(project);
      const all = (model.byKind.scenario ?? []).map((s) => s.id);
      const wanted = ctx.values.scenarios ? listValue(ctx.values.scenarios) : all;
      for (const s of wanted) if (!all.includes(s)) throw new CliError('entity.unknown', `Scenario "${s}" does not exist.`);
      const probes = ctx.values.probes ? listValue(ctx.values.probes) : Object.keys(PROBE_READINGS);
      for (const p of probes) if (!PROBE_READINGS[p]) throw usage('invalid-argument', `"${p}" is not a reading of the probe registry (${Object.keys(PROBE_READINGS).join(', ')}).`);
      const repeat = ctx.values.repeat === undefined ? 3 : positiveInt(ctx.values.repeat, 'repeat');
      // An inline specification (--spec) is named by its directory relative to the repository.
      const prefix = typeof ctx.values.spec === 'string' ? path.relative(REPO_ROOT, path.dirname(path.resolve(process.cwd(), ctx.values.spec))).split(path.sep).join('/') : ctx.projectName;
      const runs = wanted.map((s) => ({ id: `${prefix}/${s}`, scenario: s }));
      const m = measureRuns(model, runs, { repeat, probes });
      let written = null;
      if (typeof ctx.values.out === 'string') {
        const file = path.resolve(process.cwd(), ctx.values.out);
        const lines = m.rows.map((r) => JSON.stringify(r));
        const append = ctx.values.append === true && fs.existsSync(file);
        if (!append) lines.unshift(JSON.stringify(measureHeader({ build: leanBuild(), date: new Date().toISOString().slice(0, 10), repeat, projects: [prefix], node: process.version })));
        fs.writeFileSync(file, (append ? fs.readFileSync(file, 'utf8') : '') + lines.join('\n') + '\n');
        written = { file: ctx.values.out, digest: traceDigest(fs.readFileSync(file, 'utf8')) };
      }
      const runsOut = [];
      for (let i = 0; i < m.rows.length; i += 3) {
        runsOut.push({ run: m.rows[i].run, inputBytes: m.rows[i].payload.inputBytes, outputBytes: m.rows[i + 1].payload.outputBytes, steps: m.rows[i + 1].payload.steps, measures: m.rows[i + 2].measures });
      }
      return { result: { runs: runsOut, skipped: m.skipped, repeat, build: leanBuild(), written }, semanticHash: project.semanticHash };
    },
  },
};
