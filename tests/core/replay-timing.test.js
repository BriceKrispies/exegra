import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { analyzeSpec } from '../../src/core/analyze.js';
import { evaluateClaim } from '../../src/core/claims.js';
import { initEngine } from '../../src/core/engine.js';
import { setTraceReader, traceDigest, parseRecordedTrace, mutateTrace } from '../../src/core/recorded-trace.js';
import { replayRecordedTrace } from '../../src/core/replay.js';
import { replayClaimViolations } from '../../src/core/claims/replays.js';
import { runCommand } from '../../cli/commands.js';

initEngine();

// A publisher waits up to 20 ticks for a 1-12 tick check before publishing anyway (tests/fixtures/replay-timing).
const DIR = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', 'fixtures', 'replay-timing');
const read = (/** @type {string} */ f) => fs.readFileSync(path.join(DIR, f), 'utf8');
const SPEC = read('spec.jsonc');
const FAITHFUL = read('faithful.jsonl');
const SHORT = read('short-wait.jsonl');
const TARGET = { scenario: 'timed-wait-run' };

/** @param {(d: any) => void} [change] */
function load(change) {
  const { parse } = JSON;
  const d = parse(SPEC.replace(/^\s*\/\/.*$/gm, ''));
  if (change) change(d);
  const { model, errorCount, diagnostics } = analyzeSpec(JSON.stringify(d));
  assert.equal(errorCount, 0, JSON.stringify(diagnostics.filter((x) => x.severity === 'error'), null, 1));
  return /** @type {any} */ (model);
}
const rowsOf = (/** @type {string} */ text) => parseRecordedTrace(text).rows;

// @evidence replay-checks-time
test('a faithful timed trace replays; a shorter wait than the model is a time divergence, early', () => {
  const m = load();
  const ok = replayRecordedTrace(m, TARGET, rowsOf(FAITHFUL));
  assert.equal(ok.first, null, JSON.stringify(ok.divergences));
  assert.deepEqual(ok.timing, { checked: true, tolerance: 0, timeScale: 1 });
  const bad = replayRecordedTrace(m, TARGET, rowsOf(SHORT)).first;
  assert.deepEqual([bad?.kind, bad?.direction, bad?.stepIndex, bad?.event, bad?.recorded], ['time', 'early', 2, 'wait-expired', 4]);
  assert.deepEqual(bad?.expected, { earliest: 21, latest: 21 });
  assert.equal(bad?.transition, 'pub-arm');
  // A distribution's window is its support: the check may finish anywhere in 1..12 ticks after created.
  const late = replayRecordedTrace(m, TARGET, /** @type {any} */ (mutateTrace(rowsOf(FAITHFUL), { shift: { index: 2, by: 5 } })).rows).first;
  assert.deepEqual([late?.kind, late?.direction, late?.expected], ['time', 'late', { earliest: 2, latest: 13 }]);
  // The tolerance widens the window; untimed turns the check off; a recording without times is never checked.
  assert.equal(replayRecordedTrace(m, TARGET, rowsOf(SHORT), { tolerance: 17 }).divergences.some((d) => d.kind === 'time'), false);
  assert.equal(replayRecordedTrace(m, TARGET, rowsOf(SHORT), { untimed: true }).divergences.some((d) => d.kind === 'time'), false);
  const seqOnly = FAITHFUL.replace(/"time"/g, '"seq"');
  const r = replayRecordedTrace(m, TARGET, rowsOf(seqOnly));
  assert.equal(r.timing.checked, false);
  assert.match(String(r.timing.checked === false && r.timing.reason), /no time of its own/);
  // The time scale converts recorded units to model ticks: the faithful trace recorded in milliseconds of 1000 per tick.
  const ms = FAITHFUL.replace(/"time": (\d+)/g, (_, t) => `"time": ${Number(t) * 1000}`);
  assert.equal(replayRecordedTrace(m, TARGET, rowsOf(ms), { timeScale: 1000 }).first, null);
  assert.equal(replayRecordedTrace(m, TARGET, rowsOf(ms)).first?.kind, 'time');
});

// @evidence replay-evaluates-scenario-claims
test('the claims that list the scenario are evaluated on the replayed run, and a violation names the claim and the row', () => {
  const m = load();
  assert.deepEqual(replayClaimViolations(m, replayRecordedTrace(m, TARGET, rowsOf(FAITHFUL)).trace), []);
  // With the time check widened away, the short wait still replays, but it publishes an unchecked item.
  const v = replayClaimViolations(m, replayRecordedTrace(m, TARGET, rowsOf(SHORT), { tolerance: 17 }).trace);
  assert.equal(v.length, 1);
  assert.deepEqual([v[0].claimId, v[0].index], ['no-unchecked-public', 3]);
  assert.match(v[0].explanation, /published/);
  // A replay through a list of behaviours has no scenario, so no claim lists it.
  assert.deepEqual(replayClaimViolations(m, replayRecordedTrace(m, { behaviors: ['store-flow'] }, rowsOf(FAITHFUL).slice(0, 1)).trace), []);
});

/** @param {any} evaluate */
function claimModel(evaluate) {
  return load((d) => d.claims.push({ id: 'impl-replays', kind: 'temporal', statement: 'The recorded run replays through the model.', evaluate }));
}

// @evidence replay-checks-time
// @evidence replay-evaluates-scenario-claims
test('a replays claim fails on a time divergence or a violated claim, and a time-shifted copy is a negative', () => {
  const files = { 'faithful.jsonl': FAITHFUL, 'short-wait.jsonl': SHORT };
  setTraceReader((f) => (Object.hasOwn(files, f) ? files[/** @type {'faithful.jsonl'} */ (f)] : null));
  const base = { method: 'replays', scenario: 'timed-wait-run', negatives: [{ mutate: { shift: { index: 3, by: -17 } } }] };
  const good = evaluateClaim(claimModel({ ...base, trace: { file: 'faithful.jsonl', digest: traceDigest(FAITHFUL) } }), 'impl-replays');
  assert.equal(good.status, 'verified', good.explanation);
  assert.match(good.negatives?.[0].explanation ?? '', /shifted by -17 to 4: diverges at .*time/);
  const short = evaluateClaim(claimModel({ ...base, trace: { file: 'short-wait.jsonl', digest: traceDigest(SHORT) } }), 'impl-replays');
  assert.equal(short.status, 'violated');
  assert.match(short.explanation, /recorded event 2 \(wait-expired at 4\): time: .*early/);
  const tolerant = evaluateClaim(claimModel({ ...base, tolerance: 17, trace: { file: 'short-wait.jsonl', digest: traceDigest(SHORT) } }), 'impl-replays');
  assert.equal(tolerant.status, 'violated');
  assert.match(tolerant.explanation, /claim no-unchecked-public is violated at recorded event 3 \(publish at 5\)/);
  // A negative tolerance is a validation error.
  const d = JSON.parse(SPEC.replace(/^\s*\/\/.*$/gm, ''));
  d.claims.push({ id: 'impl-replays', kind: 'temporal', statement: 'x', evaluate: { ...base, tolerance: -1, trace: { file: 'faithful.jsonl', digest: traceDigest(FAITHFUL) } } });
  assert.ok(analyzeSpec(JSON.stringify(d)).diagnostics.some((x) => x.code === 'claim.param.type' && /tolerance/.test(x.message)));
});

// @evidence replay-checks-time
// @evidence replay-evaluates-scenario-claims
test('exegra replay reports the time divergence with its window, and the claims the run violates', async () => {
  const spec = path.join(DIR, 'spec.jsonc');
  const replay = (/** @type {string} */ file, /** @type {string[]} */ more = []) => runCommand('replay', ['timed-wait-run', '--trace', path.join(DIR, file), '--spec', spec, ...more], {});
  const short = await replay('short-wait.jsonl');
  assert.ok(short.ok, JSON.stringify(short.error));
  assert.equal(short.result.verdict, 'diverges');
  assert.deepEqual([short.result.first.kind, short.result.first.direction, short.result.first.recorded], ['time', 'early', 4]);
  assert.deepEqual(short.result.first.expected, { earliest: 21, latest: 21 });
  assert.deepEqual(short.result.claims.map((/** @type {any} */ c) => [c.claimId, c.index, c.time]), [['no-unchecked-public', 3, 5]]);
  assert.equal((await replay('short-wait.jsonl', ['--tolerance', '17'])).result.verdict, 'violates');
  const good = await replay('faithful.jsonl');
  assert.equal(good.result.verdict, 'replays');
  assert.deepEqual(good.result.claims, []);
  assert.equal((await replay('faithful.jsonl', ['--time-scale', '0'])).ok, false);
});
