// A minimal PostgreSQL client over the frontend/backend protocol (version 3.0), for the fidelity harness of the
// model libraries (tools/library-fidelity.js) and the SQL tools of docs/store-sql.md. It speaks the simple query
// protocol (Query) and, for statements with bound parameters, the extended protocol with the unnamed statement and
// portal (Parse, Bind, Describe, Execute, Sync; every parameter sent as text, its type inferred by the server, as a
// driver does): startup, trust, cleartext, MD5 or SCRAM-SHA-256 authentication, and the replies (rows as text, the
// command tag, errors with their SQLSTATE). Notices (NoticeResponse, a LOG message included when the session sets
// client_min_messages to log) go to the `onNotice` callback with their fields. One connection runs one query at a
// time; a query that blocks on a lock simply has not answered yet, which is what the harness observes. Node-only
// (node:net, node:crypto); no dependency.

import net from 'node:net';
import { createHash, createHmac, pbkdf2Sync, randomBytes } from 'node:crypto';

/** An error the server sent: `code` is its SQLSTATE. */
export class PgError extends Error {
  /** @param {Record<string, string>} fields */
  constructor(fields) {
    super(fields.M ?? 'PostgreSQL error');
    this.name = 'PgError';
    this.code = fields.C ?? '';
    this.severity = fields.S ?? '';
    this.fields = fields;
  }
}

/** @param {string} url postgres://user:password@host:port/database */
export function parsePgUrl(url) {
  const u = new URL(url);
  return { host: u.hostname, port: Number(u.port || 5432), user: decodeURIComponent(u.username), password: decodeURIComponent(u.password), database: u.pathname.replace(/^\//, '') || decodeURIComponent(u.username) };
}

const int32 = (/** @type {number} */ n) => { const b = Buffer.alloc(4); b.writeInt32BE(n); return b; };
/** @param {string} type one character, or '' for the startup message @param {Buffer} body */
const message = (type, body) => Buffer.concat([type ? Buffer.from(type, 'ascii') : Buffer.alloc(0), int32(body.length + 4), body]);
const cstr = (/** @type {string} */ s) => Buffer.concat([Buffer.from(s, 'utf8'), Buffer.from([0])]);

/**
 * Open a connection. Resolves once the server is ready for a query; rejects with a PgError when it refuses
 * (too many connections, no such database, authentication).
 * @param {{host: string, port: number, user: string, password: string, database: string, onNotice?: (fields: Record<string, string>) => void}} opts
 */
export function connect(opts) {
  return new Promise((resolve, reject) => {
    const socket = net.createConnection({ host: opts.host, port: opts.port });
    let buf = Buffer.alloc(0);
    /** @type {{nonce: string, clientFirstBare: string, salted?: Buffer, authMessage?: string}|null} */
    let scram = null;
    let ready = false;
    /** @type {{resolve: (r: any) => void, reject: (e: any) => void, rows: string[][], fields: string[], tag: string, error: PgError|null}|null} */
    let current = null;
    /** @type {{sql: string, params?: (string|null)[], resolve: (r: any) => void, reject: (e: any) => void}[]} */
    const queue = [];
    let closed = false;

    const conn = {
      /** Run one SQL text (it may hold several statements); resolves with the last result or rejects with the error. @param {string} sql */
      query(sql) {
        return new Promise((res, rej) => { queue.push({ sql, resolve: res, reject: rej }); pump(); });
      },
      /**
       * Run one statement with bound parameters through the extended protocol (the unnamed statement and portal),
       * each parameter as text or null; resolves with its result or rejects with the error.
       * @param {string} sql @param {(string|null)[]} params
       */
      execute(sql, params) {
        return new Promise((res, rej) => { queue.push({ sql, params, resolve: res, reject: rej }); pump(); });
      },
      close() {
        if (closed) return;
        closed = true;
        try { socket.write(message('X', Buffer.alloc(0))); } catch { /* already gone */ }
        socket.end();
      },
      /** Destroy the socket without a Terminate message: the server sees the client vanish. */
      kill() { closed = true; socket.destroy(); },
      get closed() { return closed; },
    };

    function pump() {
      if (!ready || current || !queue.length) return;
      const q = /** @type {any} */ (queue.shift());
      current = { resolve: q.resolve, reject: q.reject, rows: [], fields: [], tag: '', error: null };
      if (!q.params) { socket.write(message('Q', cstr(q.sql))); return; }
      const int16 = (/** @type {number} */ n) => { const b = Buffer.alloc(2); b.writeInt16BE(n); return b; };
      const values = q.params.map((v) => (v === null ? int32(-1) : Buffer.concat([int32(Buffer.byteLength(v, 'utf8')), Buffer.from(v, 'utf8')])));
      socket.write(Buffer.concat([
        message('P', Buffer.concat([cstr(''), cstr(q.sql), int16(0)])),
        message('B', Buffer.concat([cstr(''), cstr(''), int16(0), int16(q.params.length), ...values, int16(0)])),
        message('D', Buffer.concat([Buffer.from('P', 'ascii'), cstr('')])),
        message('E', Buffer.concat([cstr(''), int32(0)])),
        message('S', Buffer.alloc(0)),
      ]));
    }

    socket.on('connect', () => {
      const params = Buffer.concat([cstr('user'), cstr(opts.user), cstr('database'), cstr(opts.database), cstr('client_encoding'), cstr('UTF8'), Buffer.from([0])]);
      socket.write(message('', Buffer.concat([int32(196608), params])));
    });
    socket.on('error', (e) => { if (!ready) reject(e); else if (current) { current.reject(e); current = null; } });
    socket.on('close', () => {
      closed = true;
      if (current) { current.reject(new Error('connection closed')); current = null; }
      for (const q of queue.splice(0)) q.reject(new Error('connection closed'));
    });
    socket.on('data', (chunk) => {
      buf = Buffer.concat([buf, /** @type {Buffer} */ (chunk)]);
      while (buf.length >= 5) {
        const type = String.fromCharCode(buf[0]);
        const len = buf.readInt32BE(1);
        if (buf.length < len + 1) break;
        const body = buf.subarray(5, len + 1);
        buf = buf.subarray(len + 1);
        handle(type, body);
      }
    });

    /** @param {Buffer} body */
    function errorFields(body) {
      /** @type {Record<string, string>} */
      const f = {};
      let i = 0;
      while (i < body.length && body[i] !== 0) {
        const k = String.fromCharCode(body[i]);
        const end = body.indexOf(0, i + 1);
        f[k] = body.subarray(i + 1, end).toString('utf8');
        i = end + 1;
      }
      return f;
    }

    /** @param {string} type @param {Buffer} body */
    function handle(type, body) {
      if (type === 'R') {
        const kind = body.readInt32BE(0);
        if (kind === 0) return; // AuthenticationOk
        if (kind === 3) { socket.write(message('p', cstr(opts.password))); return; }
        if (kind === 5) {
          const salt = body.subarray(4, 8);
          const inner = createHash('md5').update(opts.password + opts.user).digest('hex');
          const outer = createHash('md5').update(Buffer.concat([Buffer.from(inner), salt])).digest('hex');
          socket.write(message('p', cstr(`md5${outer}`)));
          return;
        }
        if (kind === 10) { // SASL: mechanisms
          const nonce = randomBytes(18).toString('base64');
          const clientFirstBare = `n=,r=${nonce}`;
          scram = { nonce, clientFirstBare };
          const first = Buffer.from(`n,,${clientFirstBare}`, 'utf8');
          socket.write(message('p', Buffer.concat([cstr('SCRAM-SHA-256'), int32(first.length), first])));
          return;
        }
        if (kind === 11 && scram) { // SASL continue: server-first-message
          const serverFirst = body.subarray(4).toString('utf8');
          const attrs = Object.fromEntries(serverFirst.split(',').map((kv) => [kv[0], kv.slice(2)]));
          if (!String(attrs.r).startsWith(scram.nonce)) { reject(new Error('SCRAM: server nonce does not extend the client nonce')); socket.destroy(); return; }
          const salted = pbkdf2Sync(opts.password, Buffer.from(attrs.s, 'base64'), Number(attrs.i), 32, 'sha256');
          const clientKey = createHmac('sha256', salted).update('Client Key').digest();
          const storedKey = createHash('sha256').update(clientKey).digest();
          const withoutProof = `c=biws,r=${attrs.r}`;
          const authMessage = `${scram.clientFirstBare},${serverFirst},${withoutProof}`;
          const signature = createHmac('sha256', storedKey).update(authMessage).digest();
          const proof = Buffer.from(clientKey.map((b, i) => b ^ signature[i]));
          scram.salted = salted;
          scram.authMessage = authMessage;
          socket.write(message('p', Buffer.from(`${withoutProof},p=${proof.toString('base64')}`, 'utf8')));
          return;
        }
        if (kind === 12 && scram?.salted) { // SASL final: verify the server's signature
          const v = Object.fromEntries(body.subarray(4).toString('utf8').split(',').map((kv) => [kv[0], kv.slice(2)])).v;
          const serverKey = createHmac('sha256', scram.salted).update('Server Key').digest();
          const expect = createHmac('sha256', serverKey).update(/** @type {string} */ (scram.authMessage)).digest('base64');
          if (v !== expect) { reject(new Error('SCRAM: the server signature does not verify')); socket.destroy(); }
          return;
        }
        reject(new Error(`unsupported authentication request ${kind}`));
        socket.destroy();
        return;
      }
      if (type === 'E') {
        const err = new PgError(errorFields(body));
        if (!ready) { reject(err); socket.destroy(); return; }
        if (current) current.error = err;
        return;
      }
      if (type === 'Z') {
        if (!ready) { ready = true; resolve(conn); pump(); return; }
        if (current) {
          const c = current;
          current = null;
          if (c.error) c.reject(c.error); else c.resolve({ rows: c.rows, fields: c.fields, tag: c.tag });
        }
        pump();
        return;
      }
      if (type === 'T' && current) {
        const n = body.readInt16BE(0);
        let i = 2;
        current.fields = [];
        for (let k = 0; k < n; k++) { const end = body.indexOf(0, i); current.fields.push(body.subarray(i, end).toString('utf8')); i = end + 1 + 18; }
        return;
      }
      if (type === 'D' && current) {
        const n = body.readInt16BE(0);
        let i = 2;
        /** @type {string[]} */
        const row = [];
        for (let k = 0; k < n; k++) {
          const len = body.readInt32BE(i); i += 4;
          if (len < 0) { row.push(/** @type {any} */ (null)); continue; }
          row.push(body.subarray(i, i + len).toString('utf8')); i += len;
        }
        current.rows.push(row);
        return;
      }
      if (type === 'C' && current) { current.tag = body.subarray(0, body.length - 1).toString('utf8'); return; }
      if (type === 'N') { opts.onNotice?.(errorFields(body)); return; }
      // S (parameter status), K (backend key), I (empty query), 1 2 n (parse, bind complete, no data): nothing to do.
    }
  });
}
