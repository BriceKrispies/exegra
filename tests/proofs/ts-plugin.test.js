import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

// The TypeScript plugin through its command line (docs/plugins/typescript.md), on tests/fixtures/ts-library.
// Each lift runs in its own process, which takes a few seconds, so these run with the proofs.

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const LIB = path.join(ROOT, 'tests', 'fixtures', 'ts-library');
const PROFILE = path.join(LIB, 'profile');
const FILES = fs.readFileSync(path.join(LIB, 'files.txt'), 'utf8').split('\n').map((l) => l.trim()).filter(Boolean);
const tmp = (name) => fs.mkdtempSync(path.join(os.tmpdir(), `exegra-ts-${name}-`));
const read = (dir, rel) => fs.readFileSync(path.join(dir, rel), 'utf8');

// @evidence ts-plugin-round-trip
// Member names of well-known symbols carry the checker's symbol ids, so two lifts agree when each runs in a fresh process.
test('lifting is deterministic', () => {
  const list = path.join(tmp('list'), 'files.txt');
  fs.writeFileSync(list, FILES.join('\n'));
  const outs = [tmp('d1'), tmp('d2')];
  for (const out of outs) {
    const r = spawnSync(process.execPath, ['--stack-size=4000', path.join(ROOT, 'cli', 'exegra.js'), 'ts', 'lift', '--root', LIB, '--files', list, '--profile', PROFILE, '--out', out], { encoding: 'utf8' });
    assert.equal(r.status, 0, r.stdout + r.stderr);
  }
  for (const f of [...FILES.flatMap((x) => [`${x}.ir.json`, `${x}.spelling.json`]), 'census.json']) assert.equal(read(outs[1], f), read(outs[0], f), f);
});

// @evidence ts-plugin-round-trip
test('exegra ts lower reproduces the sources from a lifted spec directory', () => {
  const spec = tmp('spec');
  const low = tmp('low');
  const ts = (...args) => spawnSync(process.execPath, ['--stack-size=4000', path.join(ROOT, 'cli', 'exegra.js'), 'ts', ...args], { encoding: 'utf8' });
  assert.equal(ts('lift', '--root', LIB, '--files', path.join(LIB, 'files.txt'), '--profile', PROFILE, '--out', spec).status, 0);
  const r = ts('lower', '--spec', spec, '--profile', PROFILE, '--out', low);
  assert.equal(r.status, 0, r.stderr);
  assert.equal(JSON.parse(r.stdout.trim()).files, FILES.length);
  for (const f of FILES) assert.equal(read(low, f), read(LIB, f), f);
});

test('exegra ts version names the implementation and the IR version', () => {
  const r = spawnSync(process.execPath, [path.join(ROOT, 'cli', 'exegra.js'), 'ts', 'version'], { encoding: 'utf8' });
  assert.equal(r.status, 0);
  const v = JSON.parse(r.stdout.trim());
  assert.equal(v.implementation, 'exegra-ts');
  assert.equal(v.ir, '1.2.0');
  assert.equal(r.stdout.trim().split('\n').length, 1);
  const bad = spawnSync(process.execPath, [path.join(ROOT, 'cli', 'exegra.js'), 'ts', 'lift'], { encoding: 'utf8' });
  assert.equal(bad.status, 2);
});
