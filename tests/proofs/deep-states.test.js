// The proof file of a scenario whose reachable states are many deep terms (a lease-and-log protocol with
// a delayed append and a delayed lease, tests/fixtures/deep-states, 110 states): the list of visited states
// must elaborate in Lean. It exceeded Lean's default recursion depth and then its heartbeats, and the
// claim could not be proved (src/core/proof-export.js lifts both for that one definition).
//
// Needs Lake; without it the test is skipped with a message: a skip is not a pass.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { Project } from '../../src/core/project.js';
import { lakeAvailable, proveScenario } from '../../tools/prove.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const SPEC = path.join(HERE, '..', 'fixtures', 'deep-states', 'spec.jsonc');

// @evidence prove-accepts-deep-state-lists
test('prove checks a scenario whose visited states are deep terms', (t) => {
  if (!lakeAvailable()) { t.skip('lake is not on the PATH; the proof file was not checked'); return; }
  const project = new Project({ name: 'deep-states', specText: fs.readFileSync(SPEC, 'utf8'), layoutText: null });
  assert.ok(project.model, 'the fixture parses');
  const out = proveScenario(project.model, 'twr-stale-writer-log-late');
  const c = out.claims.find((x) => x.claimId === 'm-twr-stale-writer-cannot-append');
  assert.equal(c?.result, 'holds', JSON.stringify(c));
  assert.equal(c.states, 110);
});
