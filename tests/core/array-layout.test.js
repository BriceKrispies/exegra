// An inserted array item takes the layout of the array's items (src/core/text-edit.js insertInArray).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parseTree, findNodeAtLocation } from 'jsonc-parser';
import { insertInArray } from '../../src/core/text-edit.js';

/** @param {string} text @param {any} value */
function append(text, value) {
  const root = /** @type {any} */ (parseTree(text));
  const node = findNodeAtLocation(root, ['items']);
  return insertInArray(text, /** @type {any} */ (node), node?.children?.length ?? 0, value);
}

// One line per item stays one line per item; the other items are untouched.
// @evidence inserted-items-keep-array-layout
test('an item inserted among one-line items is written on one line', () => {
  const text = '{\n  "items": [\n    {"id":"a","n":1},\n    {"id":"b","n":2}\n  ]\n}\n';
  const out = append(text, { id: 'c', n: 3, tags: ['x'] });
  assert.equal(out, '{\n  "items": [\n    {"id":"a","n":1},\n    {"id":"b","n":2},\n    {"id":"c","n":3,"tags":["x"]}\n  ]\n}\n');
});

// Indented items stay indented.
// @evidence inserted-items-keep-array-layout
test('an item inserted among multi-line items is indented over several lines', () => {
  const text = '{\n  "items": [\n    {\n      "id": "a"\n    }\n  ]\n}\n';
  const out = append(text, { id: 'b' });
  assert.equal(out, '{\n  "items": [\n    {\n      "id": "a"\n    },\n    {\n      "id": "b"\n    }\n  ]\n}\n');
});
