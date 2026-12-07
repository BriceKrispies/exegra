#!/usr/bin/env node
// The golden SQL of docs/store-sql.md: every construct of tests/fixtures/store-sql/cases.json (query terms, a need,
// the writes, transaction control) and the statements of each request, lowered for SQLite and PostgreSQL.
//
//   node tools/store-sql-goldens.js            # compare with tests/fixtures/store-sql/goldens.json (exit 1 on a difference)
//   node tools/store-sql-goldens.js --write    # rewrite the goldens (review the diff)

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { depot, FIXTURE } from './store-sql-differential.js';
import { storeSchema, lowerQuery, lowerNeed, lowerWrite, lowerControl, DIALECTS, paramsText } from '../src/core/store-sql.js';
import { simulateRequest } from '../src/core/request-sim.js';
import { initLean } from '../src/core/lean.js';

export const GOLDENS = path.join(FIXTURE, 'goldens.json');

/** The golden text of every construct and request, by name and dialect. */
export function goldens() {
  const { model, cases } = depot();
  initLean();
  const schema = storeSchema(model);
  /** @type {Record<string, Record<string, string[]>>} */
  const out = {};
  /** @param {string} name @param {(d: any) => {sql: string, params: any[]}[]} f */
  const add = (name, f) => { out[name] = Object.fromEntries(DIALECTS.map((d) => [d, f(d).flatMap((l) => [l.sql, ...(l.params.length ? [`  ${paramsText(l, d)}`] : [])])])); };
  for (const q of cases.queries) add(`query ${q.name}`, (d) => [lowerQuery(model, schema, q.term, { dialect: d, ctx: { tenant: q.tenant ?? null, principal: q.as ?? null, tenantScoped: q.tenant !== undefined, rowAccess: [] }, output: true })]);
  add('need', (d) => [lowerNeed(schema, { record: 'reservation', field: 'id', value: { Text: 'r-1' } }, { dialect: d, ctx: { tenant: 't-a', principal: 'ann', tenantScoped: true, rowAccess: [] } })]);
  for (const w of cases.writes) add(`write ${w.name}`, (d) => [lowerWrite(schema, w.write, w.tenant, d)]);
  for (const c of cases.controls) add(`control ${c.name}`, (d) => [lowerControl(c.control, d)]);
  for (const rq of cases.requests) {
    out[`request ${rq.name}`] = Object.fromEntries(DIALECTS.map((d) => [d, simulateRequest(model, { contract: rq.contract, as: rq.as, tenant: rq.tenant, input: rq.input, state: cases.state }, { backend: d })
      .sql.requests[0].statements.flatMap((/** @type {any} */ s) => [s.sql, ...(s.paramsText ? [`  ${s.paramsText}`] : [])])]));
  }
  return out;
}

function main() {
  const now = goldens();
  if (process.argv.includes('--write')) {
    fs.writeFileSync(GOLDENS, `${JSON.stringify(now, null, 2)}\n`);
    console.log(`wrote ${Object.keys(now).length} constructs to ${path.relative(process.cwd(), GOLDENS)}`);
    return;
  }
  const was = JSON.parse(fs.readFileSync(GOLDENS, 'utf8'));
  const diff = Object.keys({ ...was, ...now }).filter((k) => JSON.stringify(was[k]) !== JSON.stringify(now[k]));
  for (const k of diff) console.log(`differs: ${k}`);
  console.log(diff.length ? `${diff.length} constructs differ` : `${Object.keys(now).length} constructs match`);
  process.exit(diff.length ? 1 : 0);
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
