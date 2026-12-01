// One worker of tools/claim-explorer.js: loads the Lean core and answers explorer calls ({fn, args}) one at a time.

import { parentPort } from 'node:worker_threads';
import { call, initLean } from '../src/core/lean.js';

await initLean();
parentPort?.on('message', (/** @type {{fn: string, args: any}} */ m) => {
  parentPort?.postMessage(call(m.fn, m.args));
});
