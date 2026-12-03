import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { Project } from '../../src/core/project.js';
import { analyzeSpec } from '../../src/core/analyze.js';
import { identityTable } from '../../src/core/identity.js';
import { schemaOf, diffSchemas, applyStep, inverseStep, dataEffect, replay, canonical } from '../../src/core/revisions.js';
import { runCommand } from '../../cli/commands.js';

// Model revisions (docs/model-and-format.md, "Revisions") on the lending library fixture.

const SPEC = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', 'fixtures', 'identity', 'spec.jsonc');
const TEXT = fs.readFileSync(SPEC, 'utf8');
const errors = (/** @type {any[]} */ d) => d.filter((x) => x.severity === 'error').map((x) => `${x.code} ${x.message}`);
const schemaText = (/** @type {Map<string, any>} */ s) => canonical([...s].sort(([a], [b]) => a.localeCompare(b)));
/** @param {Map<string, any>} from @param {any[]} steps */
const run = (from, steps) => steps.reduce((s, st) => { const r = applyStep(s, st); assert.ok(r.ok, JSON.stringify(r)); return /** @type {any} */ (r).schema; }, from);

/** A project in a temporary directory, for the commands that write. @param {string} text */
function tempSpec(text) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'exegra-rev-'));
  fs.mkdirSync(path.join(dir, 'lib'));
  const spec = path.join(dir, 'lib', 'spec.jsonc');
  fs.writeFileSync(spec, text);
  /** @param {string} name @param {string[]} args */
  const cmd = (name, args = []) => runCommand(name, args, { specs: dir, project: 'lib' });
  return { dir, spec, cmd, done: () => fs.rmSync(dir, { recursive: true, force: true }) };
}

// @evidence revisions-replay-to-current
test('revise records the whole schema as a first revision and the revisions then end at the current model', async () => {
  const t = tempSpec(TEXT);
  try {
    const dry = await t.cmd('revise', []);
    assert.equal(dry.ok, true, JSON.stringify(dry.error));
    assert.equal(dry.result.revision.id, 'revision-1');
    assert.ok(dry.result.revision.steps.every((/** @type {any} */ s) => s.op === 'add'));
    assert.ok(dry.result.effects.every((/** @type {any} */ e) => e.effect === 'additive'), 'members of a new record hold no rows');
    assert.equal(fs.readFileSync(t.spec, 'utf8'), TEXT, 'nothing is written without --write');
    const wrote = await t.cmd('revise', ['--description', 'Baseline.', '--write']);
    assert.equal(wrote.ok, true, JSON.stringify(wrote.error));
    const text = fs.readFileSync(t.spec, 'utf8');
    assert.deepEqual(errors(analyzeSpec(text).diagnostics), []);
    const listed = await t.cmd('revisions', []);
    assert.equal(listed.result.current, true);
    assert.equal(listed.result.revisions[0].steps.find((/** @type {any} */ s) => s.site === 'loan/fields/due-at')?.effect, 'additive');
    const again = await t.cmd('revise', []);
    assert.equal(again.result.empty, true);
  } finally {
    t.done();
  }
});

// @evidence revisions-replay-to-current
test('a step that does not apply and a model that moved past the last revision are errors', async () => {
  const t = tempSpec(TEXT);
  try {
    await t.cmd('revise', ['--write']);
    const base = fs.readFileSync(t.spec, 'utf8');
    const moved = base.replace('{ "name": "title", "type": "string" }', '{ "name": "title", "type": "string" }, { "name": "isbn", "type": "string" }');
    const cur = analyzeSpec(moved).diagnostics.filter((d) => d.code === 'revision.current');
    assert.equal(cur.length, 1);
    assert.match(cur[0].message, /add u-[0-9a-f]{12} "isbn".*exegra revise/);
    const renamedAdd = base.replace(/("op": "add",[^}]*?"name": )"due-at"/, '$1"due-by"');
    assert.notEqual(renamedAdd, base);
    assert.ok(analyzeSpec(renamedAdd).diagnostics.some((d) => d.code === 'revision.current'), 'a history that names the field otherwise does not end at the model');
    const at = base.lastIndexOf('"steps": [') + '"steps": ['.length;
    const broken = analyzeSpec(base.slice(0, at) + ' { "op": "rename", "element": "u-000000000000", "from": "a", "to": "b" },' + base.slice(at));
    const apply = broken.diagnostics.filter((d) => d.code === 'revision.apply');
    assert.equal(apply.length, 1);
    assert.match(apply[0].message, /Step 1 of revision "revision-1" does not apply: u-000000000000 does not exist/);
  } finally {
    t.done();
  }
});

// @evidence revision-steps-keep-identity
test('a rename recorded as a revision is a rename of the same uid and nothing else', () => {
  const p = new Project({ specText: TEXT });
  const before = schemaOf(/** @type {any} */ (p.model));
  const res = p.apply([{ type: 'RenameMember', element: 'loan', member: 'fields/due-at', newName: 'return-by' }, { type: 'RenameEntity', id: 'book', newId: 'volume' }]);
  assert.equal(res.ok, true);
  const steps = diffSchemas(before, schemaOf(/** @type {any} */ (p.model)));
  const uid = identityTable(/** @type {any} */ (p.model)).bySite.get('loan/fields/return-by')?.uid;
  assert.deepEqual(steps.map((s) => [s.op, s.from, s.to]), [['rename', 'book', 'volume'], ['rename', 'due-at', 'return-by']]);
  assert.equal(steps[1].element, uid);
  assert.deepEqual(steps.map((s) => dataEffect(before, s)), ['rename', 'rename']);
});

// @evidence revision-effects-classified
test('each step is classified by its effect on stored data', () => {
  const p = new Project({ specText: TEXT });
  const before = schemaOf(/** @type {any} */ (p.model));
  const edited = TEXT
    .replace('{ "name": "title", "type": "string" }', '{ "name": "title", "type": "string", "optional": true }, { "name": "isbn", "type": "string" }, { "name": "notes", "type": "option<string>" }')
    .replace('{ "name": "amount-cents", "type": "i64" }', '{ "name": "amount-cents", "type": "i64" }, { "name": "minor-units", "type": "i32" }')
    .replace('"values": ["open", "returned", "overdue"]', '"values": ["open", "returned", "lost"]')
    .replace('{ "name": "due-at", "type": "timestamp" },', '')
    .replace('"unique": [["book-id", "due-at"]],', '')
    .replace('{ "field": "due-at", "order": "desc" }', '"id"');
  const after = schemaOf(/** @type {any} */ (new Project({ specText: edited }).model));
  const later = schemaOf(/** @type {any} */ (new Project({ specText: edited.replace('{ "name": "minor-units", "type": "i32" }', '{ "name": "minor-units", "type": "i64" }').replace('{ "name": "isbn", "type": "string" }', '{ "name": "isbn", "type": "u32" }') }).model));
  const effects = (/** @type {Map<string, any>} */ a, /** @type {Map<string, any>} */ b) => {
    let s = a;
    return diffSchemas(a, b).map((st) => { const e = dataEffect(s, st); s = run(s, [st]); return `${st.op} ${st.name ?? st.property ?? st.from ?? ''} ${e}`; });
  };
  assert.deepEqual(effects(before, after).sort(), [
    'add isbn needs-backfill', 'add lost additive', 'add minor-units additive', 'add notes additive',
    'change indexes needs-backfill', 'change optional additive', 'change unique additive',
    'remove  destructive', 'remove  destructive',
  ]);
  assert.deepEqual(effects(after, later).sort(), ['retype i32 additive', 'retype string needs-backfill']);
});

// @evidence revision-steps-invertible
test('replay is a function of the steps and every step that applies is undone by its inverse', () => {
  const p = new Project({ specText: TEXT });
  const target = schemaOf(/** @type {any} */ (p.model));
  const steps = diffSchemas(new Map(), target);
  assert.equal(schemaText(run(new Map(), steps)), schemaText(target));
  assert.equal(schemaText(run(new Map(), steps)), schemaText(run(new Map(), steps)));
  const mid = Math.floor(steps.length / 2);
  assert.equal(schemaText(run(run(new Map(), steps.slice(0, mid)), steps.slice(mid))), schemaText(target));
  const edited = schemaOf(/** @type {any} */ (new Project({ specText: TEXT.replace('{ "name": "title", "type": "string" }', '{ "name": "title", "type": "text", "optional": true }').replace('"name": "shelf-code"', '"name": "shelf"') }).model));
  const more = [...diffSchemas(target, edited), ...diffSchemas(target, new Map()).slice(0, 3)];
  for (const st of more) {
    const r = applyStep(target, st);
    if (!r.ok) continue;
    const inv = inverseStep(target, st);
    assert.ok(inv, `${st.op} has an inverse`);
    const back = applyStep(r.schema, inv);
    assert.ok(back.ok, JSON.stringify(back));
    assert.equal(schemaText(/** @type {any} */ (back).schema), schemaText(target), `${st.op} ${st.element}`);
  }
  assert.equal(replay(/** @type {any} */ (p.model)).schema.size, 0, 'a specification with no revisions replays to nothing');
});

// @evidence revisions-replay-to-current
test('revise --from compares with an earlier copy of the specification by uid', async () => {
  const t = tempSpec(TEXT);
  try {
    const earlier = path.join(t.dir, 'earlier.jsonc');
    fs.writeFileSync(earlier, TEXT);
    const p = new Project({ specText: TEXT });
    p.apply([{ type: 'RenameMember', element: 'book', member: 'fields/title', newName: 'heading' }]);
    fs.writeFileSync(t.spec, p.specText);
    const out = await t.cmd('revise', ['--from', earlier, '--id', 'rename-title']);
    assert.equal(out.ok, true, JSON.stringify(out.error));
    assert.deepEqual(out.result.revision.steps.map((/** @type {any} */ s) => `${s.op} ${s.from} ${s.to}`), ['rename title heading']);
    assert.equal(out.result.revision.id, 'rename-title');
  } finally {
    t.done();
  }
});
