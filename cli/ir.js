// `exegra ir <command>`: stored Spec IR modules in the compact encoding (docs/ir-compact.md).
//   ir encode <file|dir> [--out <file|dir>]   compact text; a directory is encoded tree for tree
//   ir decode <file|dir> [--out <file|dir>]   canonical text (sorted keys, two-space indent); one file without --out prints it
//   ir stats  <file|dir> [--root <src-dir>] [--max-ir-bytes <n>] [--rows <file.json>]
// Either encoding is read. Each command prints one JSON line (except decode of one file to stdout).
// Exit 0 ok, 1 failed (or a module over the size threshold), 2 usage.
import fs from 'node:fs';
import path from 'node:path';
import { canonicalIrText, encodeIr, irStats, readStoredIr, utf8Bytes } from '../src/core/ir-compact.js';

const USAGE = 'exegra ir encode|decode|stats <file|dir> [--out <path>] [--root <src-dir>] [--max-ir-bytes <n>] [--rows <file>]';
const SUFFIX = '.ir.json';
const MAX_IR_BYTES = 2_000_000;

/** @param {string[]} args */
function parse(args) {
  /** @type {Record<string, string>} */
  const opts = {};
  const rest = [];
  for (let i = 0; i < args.length; i++) {
    if (args[i].startsWith('--') && args[i + 1] !== undefined) opts[args[i].slice(2)] = args[++i];
    else rest.push(args[i]);
  }
  return { opts, rest };
}

/** Module files under a path: [absolute, relative] pairs, sorted. @param {string} p */
function modules(p) {
  if (fs.statSync(p).isFile()) return [[p, path.basename(p)]];
  /** @type {string[][]} */
  const out = [];
  /** @param {string} d */
  const walk = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const f = path.join(d, e.name);
      if (e.isDirectory()) walk(f);
      else if (e.name.endsWith(SUFFIX)) out.push([f, path.relative(p, f).split(path.sep).join('/')]);
    }
  };
  walk(p);
  return out.sort((a, b) => (a[1] < b[1] ? -1 : a[1] > b[1] ? 1 : 0));
}

/** @param {string} p @param {string} text */
function write(p, text) {
  fs.mkdirSync(path.dirname(p), { recursive: true });
  fs.writeFileSync(p, text);
}

/** @param {string} msg */
const usage = (msg) => Object.assign(new Error(msg), { usage: true });

/**
 * Run one `ir` command; returns the exit code.
 * @param {string[]} args
 * @param {{out?: (s: string) => void}} [io]
 */
export async function runIr(args, { out = (s) => process.stdout.write(s) } = {}) {
  const [cmd, ...more] = args;
  const { opts, rest } = parse(more);
  const print = (/** @type {any} */ v) => out(`${JSON.stringify(v)}\n`);
  try {
    if (!['encode', 'decode', 'stats'].includes(cmd)) throw usage(cmd ? `unknown ir command ${cmd}` : 'give an ir command');
    if (rest.length !== 1) throw usage('give one module file or directory');
    const input = path.resolve(rest[0]);
    if (!fs.existsSync(input)) throw new Error(`${rest[0]} does not exist`);
    const single = fs.statSync(input).isFile();
    const files = modules(input);
    const target = opts.out ? path.resolve(opts.out) : undefined;
    if (cmd !== 'stats' && !single && !target) throw usage('a directory needs --out');

    if (cmd === 'encode' || cmd === 'decode') {
      if (cmd === 'decode' && single && !target) {
        out(canonicalIrText(readStoredIr(fs.readFileSync(input, 'utf8'))));
        return 0;
      }
      let before = 0, after = 0;
      for (const [abs, rel] of files) {
        const text = fs.readFileSync(abs, 'utf8');
        const m = readStoredIr(text);
        const canonical = canonicalIrText(m);
        let next = canonical;
        if (cmd === 'encode') {
          next = encodeIr(m);
          // Refuse to write a form that does not decode to the same module.
          if (canonicalIrText(readStoredIr(next)) !== canonical) throw new Error(`${rel}: the compact form does not decode to the module`);
        }
        before += utf8Bytes(text);
        after += utf8Bytes(next);
        if (target) write(single ? target : path.join(target, rel), next);
        else out(next);
      }
      if (target) print({ ok: true, command: `ir ${cmd}`, modules: files.length, bytesBefore: before, bytesAfter: after });
      return 0;
    }

    const max = opts['max-ir-bytes'] === undefined ? MAX_IR_BYTES : Number(opts['max-ir-bytes']);
    if (!Number.isInteger(max) || max < 0) throw usage('--max-ir-bytes is a whole number of bytes');
    const root = opts.root ? path.resolve(opts.root) : undefined;
    const rows = files.map(([abs, rel]) => {
      const text = fs.readFileSync(abs, 'utf8');
      const s = irStats(readStoredIr(text));
      const src = root ? path.join(root, rel.slice(0, -SUFFIX.length)) : undefined;
      const lines = src && fs.existsSync(src) ? fs.readFileSync(src, 'utf8').split('\n').filter((l) => l.trim()).length : undefined;
      return { module: rel, storedBytes: utf8Bytes(text), ...s, ...(lines ? { sourceLines: lines, compactBytesPerLine: Math.round((10 * s.compactBytes) / lines) / 10 } : {}) };
    });
    if (opts.rows) write(path.resolve(opts.rows), `${JSON.stringify(rows, null, 2)}\n`);
    const sum = (/** @type {(r: any) => number} */ f) => rows.reduce((n, r) => n + (f(r) ?? 0), 0);
    const lines = sum((r) => r.sourceLines);
    const compact = sum((r) => r.compactBytes);
    const worst = [...rows].sort((a, b) => b.compactBytes - a.compactBytes)[0];
    const oversized = max > 0 ? rows.filter((r) => r.compactBytes > max).map((r) => ({ module: r.module, bytes: r.compactBytes })) : [];
    print({
      ok: !oversized.length, command: 'ir stats', modules: rows.length,
      canonicalBytes: sum((r) => r.canonicalBytes), minifiedBytes: sum((r) => r.minifiedBytes), compactBytes: compact,
      ...(lines ? { sourceLines: lines, compactBytesPerLine: Math.round((10 * compact) / lines) / 10 } : {}),
      worst: worst ? { module: worst.module, canonicalBytes: worst.canonicalBytes, compactBytes: worst.compactBytes } : null,
      max, oversized,
    });
    return oversized.length ? 1 : 0;
  } catch (e) {
    const err = /** @type {any} */ (e);
    print({ ok: false, command: cmd ? `ir ${cmd}` : null, error: err.message, ...(err.usage ? { usage: USAGE } : {}) });
    return err.usage ? 2 : 1;
  }
}
