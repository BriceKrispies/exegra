// The capture check of docs/store-sql.md: SQL captured from a real run, compared with the SQL the specification
// predicts for the same requests (the statements `exegra simulate --backend` gives). Two capture formats:
//
//   - sqlite-trace: what a SQLite trace callback (sqlite3_trace_v2, SQLITE_TRACE_STMT) or the shell's .trace writes,
//     one statement per entry ending in `;` at the end of a line, either as prepared (`?` placeholders, values not
//     captured) or expanded (sqlite3_expanded_sql: the values written in);
//   - pg-log: a PostgreSQL server log with log_statement = 'all', any log_line_prefix: `LOG:  statement: <sql>`
//     (simple protocol, values in the text) or `LOG:  execute <name>: <sql>` followed by
//     `DETAIL:  Parameters: $1 = '...', ...` (extended protocol), continuation lines indented by a tab.
//
// The comparison aligns the two sequences in order (a longest common subsequence) and reports every captured
// statement the prediction does not contain and every predicted statement the capture does not contain; a pair
// that is the same text with other values is named as such. Pure.

/** @typedef {{text: string, params: string[]|null, valuesInText: boolean, line: number, session: string|null}} Captured */
/** @typedef {{request: number, n: number, sql: string, params: any[], operation?: string}} Predicted */

/** One line of whitespace, no trailing semicolon. @param {string} s */
export const normalize = (s) => s.replace(/\s+/g, ' ').trim().replace(/;$/, '').trim();

/** The statements of a SQLite trace. @param {string} text @returns {Captured[]} */
export function parseSqliteTrace(text) {
  /** @type {Captured[]} */
  const out = [];
  let buf = [], start = 0;
  text.split(/\r?\n/).forEach((line, i) => {
    if (!buf.length) { if (!line.trim() || line.startsWith('-- ')) return; start = i + 1; }
    buf.push(line);
    if (/;\s*$/.test(line)) {
      const t = normalize(buf.join('\n'));
      out.push({ text: t, params: null, valuesInText: !/\?\d*/.test(t.replace(/'(?:[^']|'')*'/g, '')), line: start, session: null });
      buf = [];
    }
  });
  if (buf.length) { const t = normalize(buf.join('\n')); out.push({ text: t, params: null, valuesInText: !/\?/.test(t), line: start, session: null }); }
  return out;
}

/** The values of a DETAIL line: $1 = 'a''b', $2 = NULL. @param {string} s @returns {string[]} */
function parseParams(s) {
  /** @type {string[]} */
  const out = [];
  const re = /\$(\d+) = (NULL|'((?:[^']|'')*)')(?:, |$)/g;
  let m;
  while ((m = re.exec(s))) out[Number(m[1]) - 1] = m[2] === 'NULL' ? /** @type {any} */ (null) : m[3].replace(/''/g, "'");
  return out;
}

/** The statements of a PostgreSQL log written with log_statement = 'all'. @param {string} text @returns {Captured[]} */
export function parsePgLog(text) {
  /** @type {{level: string, msg: string, line: number, session: string|null}[]} */
  const msgs = [];
  text.split(/\r?\n/).forEach((line, i) => {
    if (line.startsWith('\t') && msgs.length) { msgs[msgs.length - 1].msg += `\n${line.slice(1)}`; return; }
    const m = /^(.*?)\b(LOG|DETAIL|STATEMENT|ERROR|WARNING|NOTICE|HINT|CONTEXT|FATAL|PANIC):  (.*)$/.exec(line);
    if (!m) return;
    const pid = /\[(\d+)\]/.exec(m[1]);
    msgs.push({ level: m[2], msg: m[3], line: i + 1, session: pid ? pid[1] : null });
  });
  /** @type {Captured[]} */
  const out = [];
  for (const x of msgs) {
    if (x.level === 'LOG') {
      const st = /^statement: ([\s\S]*)$/.exec(x.msg);
      const ex = /^execute [^:]*: ([\s\S]*)$/.exec(x.msg);
      if (st) out.push({ text: normalize(st[1]), params: null, valuesInText: true, line: x.line, session: x.session });
      else if (ex) out.push({ text: normalize(ex[1]), params: [], valuesInText: false, line: x.line, session: x.session });
    } else if (x.level === 'DETAIL' && /^parameters: /i.test(x.msg) && out.length && out[out.length - 1].params?.length === 0) {
      out[out.length - 1].params = parseParams(x.msg.replace(/^parameters: /i, ''));
    }
  }
  return out;
}

/** A predicted value as PostgreSQL logs a parameter sent as text. @param {any} v */
const pgText = (v) => (v === null ? null : String(v));

/** A predicted value as an SQL literal of the dialect's expanded text. @param {any} v @param {'sqlite'|'postgres'} d */
function lit(v, d) {
  if (v === null || v === undefined) return 'NULL';
  if (typeof v === 'boolean') return d === 'sqlite' ? (v ? '1' : '0') : (v ? 'TRUE' : 'FALSE');
  if (typeof v === 'number') return String(v);
  return `'${String(v).replace(/'/g, "''")}'`;
}

/** The predicted text with its values written in. @param {Predicted} p @param {'sqlite'|'postgres'} d */
export function expandPredicted(p, d) {
  let i = 0;
  if (d === 'postgres') return normalize(p.sql.replace(/\$(\d+)/g, (_, n) => lit(p.params[Number(n) - 1], d)));
  return normalize(p.sql.replace(/\?/g, () => lit(p.params[i++], d)));
}

/** The text of a statement with every value taken out, to tell a statement with other values from another statement. @param {string} s */
const shape = (s) => normalize(s).replace(/'(?:[^']|'')*'/g, '?').replace(/\$\d+|\?\d*/g, '?').replace(/\b\d+(\.\d+)?\b/g, '?').replace(/\b(TRUE|FALSE|NULL)\b/gi, '?');

/**
 * Whether a captured statement is a predicted one: the same text with the same values, as far as the capture shows
 * them (a prepared SQLite trace shows no values, so its text alone decides, and the match says so).
 * @param {Captured} c @param {Predicted} p @param {'sqlite'|'postgres'} d
 */
export function matches(c, p, d) {
  if (c.valuesInText) return c.text === expandPredicted(p, d);
  if (normalize(p.sql) !== c.text) return false;
  const got = c.params;
  if (got === null) return true;
  const want = p.params.map(pgText);
  return want.length === got.length && want.every((v, i) => v === got[i]);
}

/**
 * Compare a capture with the prediction.
 * @param {Captured[]} captured @param {Predicted[]} predicted @param {{dialect: 'sqlite'|'postgres', ignore?: RegExp[]}} opts
 *   ignore: captured statements to leave out of the comparison (session setup a system sends that no store
 *   operation states), listed apart in the result
 */
export function compareCapture(captured, predicted, opts) {
  const d = opts.dialect;
  const ignored = captured.filter((c) => (opts.ignore ?? []).some((re) => re.test(c.text)));
  const cap = captured.filter((c) => !ignored.includes(c));
  // Longest common subsequence, in order.
  const n = cap.length, m = predicted.length;
  const L = Array.from({ length: n + 1 }, () => new Array(m + 1).fill(0));
  for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--) L[i][j] = matches(cap[i], predicted[j], d) ? L[i + 1][j + 1] + 1 : Math.max(L[i + 1][j], L[i][j + 1]);
  /** @type {{captured: Captured, predicted: Predicted}[]} */
  const matched = [];
  /** @type {Captured[]} */
  const unpredicted = [];
  /** @type {Predicted[]} */
  const unseen = [];
  let i = 0, j = 0;
  while (i < n && j < m) {
    if (matches(cap[i], predicted[j], d)) { matched.push({ captured: cap[i], predicted: predicted[j] }); i++; j++; } else if (L[i + 1][j] >= L[i][j + 1]) unpredicted.push(cap[i++]); else unseen.push(predicted[j++]);
  }
  while (i < n) unpredicted.push(cap[i++]);
  while (j < m) unseen.push(predicted[j++]);
  const pShape = (/** @type {Predicted} */ p) => shape(p.sql);
  const unpredictedOut = unpredicted.map((c) => {
    const near = unseen.find((p) => pShape(p) === shape(c.text));
    return {
      line: c.line, session: c.session, text: c.text, ...(c.params ? { params: c.params } : {}),
      ...(near ? { near: { request: near.request, n: near.n, why: 'the same statement with other values' } } : {}),
    };
  });
  return {
    dialect: d,
    captured: captured.length, predicted: predicted.length, matched: matched.length,
    valuesUnchecked: matched.filter((x) => !x.captured.valuesInText && x.captured.params === null).length,
    ignored: ignored.map((c) => ({ line: c.line, text: c.text })),
    unpredicted: unpredictedOut,
    unseen: unseen.map((p) => ({ request: p.request, n: p.n, sql: p.sql, params: p.params, ...(p.operation ? { operation: p.operation } : {}) })),
    ok: unpredicted.length === 0 && unseen.length === 0,
  };
}

/**
 * The predicted statements of `exegra simulate --backend` results (the CLI's JSON, or its result), every request in
 * them in order, numbered 1, 2 ... across the results.
 * @param {any[]} results @returns {{dialect: 'sqlite'|'postgres', statements: Predicted[]}}
 */
export function predictedOf(results) {
  /** @type {Predicted[]} */
  const statements = [];
  let dialect = null, req = 0;
  for (const r0 of results) {
    const r = r0?.result ?? r0;
    if (!r?.sql) throw new Error('a result of exegra simulate --backend holds sql; this one does not');
    if (dialect && dialect !== r.sql.backend) throw new Error(`the results are for ${dialect} and ${r.sql.backend}; compare one backend at a time`);
    dialect = r.sql.backend;
    for (const q of r.sql.requests) { req++; for (const s of q.statements) statements.push({ request: req, n: s.n, sql: s.sql, params: s.params, operation: s.operation }); }
  }
  return { dialect: /** @type {any} */ (dialect), statements };
}
