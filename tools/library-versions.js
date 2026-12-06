#!/usr/bin/env node
// Record a released version of a model library (WG-6420, docs/model-libraries.md, "Versions").
//
//   node tools/library-versions.js --record <library>     add the library's current version to libraries/<id>/released.json
//   node tools/library-versions.js <library>              print what the current version declares
//
// libraries/<id>/released.json is {"library": "<id>", "versions": {"<version>": {"entities": [...], "payloads":
// {"<event>": "name:type,..."}}}}: the ids of the top-level entities each released version declared and the payload
// of each of its events. The import check refuses a later version of the same major version that no longer declares
// one of those entities or changes one of those payloads (library.breaking-change): that needs a new major version.
// Recording a version again that is already recorded with other content is refused: a released version is fixed.

import fs from 'node:fs';
import path from 'node:path';
import { parseArgs } from 'node:util';
import { LIBRARY_ROOT, readLibraryFile } from './workspace.js';
import { releaseEntry } from '../src/core/libraries.js';
import { parse as parseJsonc } from 'jsonc-parser';

const { values, positionals } = parseArgs({ options: { record: { type: 'boolean' } }, allowPositionals: true });
const id = positionals[0];
const lib = id ? readLibraryFile(id) : null;
if (!lib) { console.error(`usage: node tools/library-versions.js [--record] <library>  (a directory of ${path.relative(process.cwd(), LIBRARY_ROOT) || 'libraries'})`); process.exit(2); }
const version = parseJsonc(lib.text)?.library?.version;
const entry = releaseEntry(lib.text);
if (typeof version !== 'string' || !entry) { console.error(`${lib.file} has no version or is not a JSONC object.`); process.exit(1); }
if (!values.record) { console.log(JSON.stringify({ library: id, version, ...entry }, null, 2)); process.exit(0); }

const file = path.join(LIBRARY_ROOT, id, 'released.json');
const record = fs.existsSync(file) ? JSON.parse(fs.readFileSync(file, 'utf8')) : { library: id, versions: {} };
const before = record.versions[version];
if (before && JSON.stringify(before) !== JSON.stringify(entry)) {
  console.error(`Version ${version} of ${id} is already recorded with other content; a released version is fixed. Give the library a new version first.`);
  process.exit(1);
}
record.versions[version] = entry;
fs.writeFileSync(file, `${JSON.stringify(record, null, 2)}\n`);
console.log(`recorded ${id} ${version} (${entry.entities.length} entities, ${Object.keys(entry.payloads).length} events) in ${path.relative(process.cwd(), file)}`);
