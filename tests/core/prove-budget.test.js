// The wall-clock budget of `exegra prove`: an explorer stop makes every claim incomplete. The explorer
// itself is not run here (it needs lake); the plan is built by hand.

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { incompleteResults } from '../../tools/prove.js';

const plan = {
  bound: 3,
  claims: [
    { claimId: 'inv-a', expr: 'x = 1' },
    { claimId: 'temp-b', expr: 'y = 2', temporal: { method: 'never' } },
  ],
};

// @evidence prove-wall-clock-budget
test('an explorer stop reads every claim incomplete with its reason and never holds', () => {
  for (const reason of ['time', 'crash']) {
    const results = incompleteResults(plan, reason, 'detail');
    assert.deepEqual(results.map((r) => r.claimId), ['inv-a', 'temp-b']);
    for (const r of results) {
      assert.equal(r.result, 'incomplete');
      assert.equal(r.reason, reason);
      assert.equal(r.explanation, 'detail');
      assert.notEqual(r.result, 'holds');
    }
  }
});
