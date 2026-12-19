'use strict';
/* =====================================================================================================
   Arena Magic relay - a tiny "post office" that lets friends play together over the internet with a
   5-letter room code. No accounts, no database, NO dependencies (only Node's own modules).
   Everything lives in memory: restarting the server simply closes the rooms.

   Run:   node server.js        (the hosting service sets the PORT environment variable; default 8080)
   Check: open  https://YOUR-ADDRESS/health  in a browser: it prints {"ok":1,...}

   How it works. Everybody (the host and the friends) connects OUT to this server with a WebSocket, so no
   router settings, no port forwarding and no same-Wi-Fi are needed. The first text message says what you are:

     host   -> relay : "H"             open a room                     relay -> host   : "R CODE"
     friend -> relay : "J CODE"        join the room                   relay -> friend : "O"  (joined)
                                                                                         "N code" (no such room) | "N full" | "N rate" | "N busy"
     relay  -> host  : "O id"          friend <id> joined              "X id"  friend <id> left      "M id payload"  friend <id> sent a message
     host   -> relay : "T id payload"  to one friend                   "A payload" to all friends    "K id"  remove a friend
     friend -> relay : "D payload"     to the host                     relay -> friend : "M payload" a message from the host,  "X" the room closed
     relay  -> any   : "P"             heartbeat (every 10 s)

   The relay never looks inside a payload (it is the game's own JSON text). Safety limits are in LIM below.
   ===================================================================================================== */
const http = require('http');
const crypto = require('crypto');

const env = (k, d) => (process.env[k] !== undefined && process.env[k] !== '' && Number.isFinite(Number(process.env[k])) ? Number(process.env[k]) : d);
const PORT = env('PORT', 8080);
const LIM = {
  rooms: env('MAX_ROOMS', 150),           // rooms at the same time
  friends: 9,                             // per room (the host is the 10th player, as in the game)
  sockets: env('MAX_SOCKETS', 600),       // connections at the same time
  frame: 64 * 1024,                       // biggest message (bytes) accepted and forwarded
  friendMsg: env('FRIEND_MSG', 8 * 1024), // biggest message a FRIEND may send to the host (the game's own ones are far smaller than 1 KB)
  rate: env('MSG_RATE', 150),             // messages per second one connection may send on average
  burst: env('MSG_BURST', 400),           // ...and in a short burst
  connPerMin: env('CONN_PER_MIN', 40),    // new connections per minute from one address
  badPerMin: env('BAD_PER_MIN', 15),      // wrong room codes per minute from one address
  helloMs: 10000,                         // a connection must say H or J within this time
  idleRoomMs: env('IDLE_ROOM_MS', 30 * 60 * 1000),   // a room nobody uses for 30 minutes is closed
  deadMs: env('DEAD_MS', 45000),          // a connection that sends nothing (not even a pong) for this long is dropped
  beatMs: env('BEAT_MS', 10000),          // heartbeat interval
  slowBytes: env('SLOW_BYTES', 512 * 1024),       // a connection this far behind stops receiving position snapshots (a friend), or the friends' position updates are not passed on (the host)
  hardBytes: env('HARD_BYTES', 4 * 1024 * 1024)   // ...and a friend is dropped when it is this far behind (when the HOST is this far behind, the friend that keeps sending is dropped)
};
const GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
const ALPHA = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';   // no I, L, O, 0, 1: nothing to mix up when a code is read aloud

const rooms = new Map();    // code -> { code, host, friends: Map(id -> peer), next, active }
const peers = new Set();
const ipConn = new Map(), ipBad = new Map();
const started = Date.now();
let served = 0;
const bytes = { in: 0, out: 0 };   // for /health: how much traffic went through

/* ---------------------------------------------------------------- WebSocket frames (RFC 6455) */
function frame(op, payload) {
  const n = payload.length; let h;
  if (n < 126) { h = Buffer.allocUnsafe(2); h[1] = n; }
  else if (n < 65536) { h = Buffer.allocUnsafe(4); h[1] = 126; h.writeUInt16BE(n, 2); }
  else { h = Buffer.allocUnsafe(10); h[1] = 127; h.writeUInt32BE(0, 2); h.writeUInt32BE(n, 6); }
  h[0] = 0x80 | op;
  return Buffer.concat([h, payload]);
}
const textFrame = s => frame(1, Buffer.from(s, 'utf8'));
const closeFrame = (code, why) => { const r = Buffer.from(why || '', 'utf8').subarray(0, 100), b = Buffer.allocUnsafe(2 + r.length); b.writeUInt16BE(code, 0); r.copy(b, 2); return frame(8, b); };

function write(p, buf) { if (p.dead) return; bytes.out += buf.length; try { p.sock.write(buf); } catch (e) { } }
function send(p, s) { write(p, textFrame(s)); }
/* the two kinds of traffic that may be dropped for a slow connection: position snapshots (they are sent 20 times a second anyway) */
const droppable = s => s.startsWith('{"t":"snap"');
function toPeer(q, payloadStr, buf) {
  if (q.dead) return;
  const behind = q.sock.writableLength;
  if (behind > LIM.hardBytes) return kill(q, 1013, 'too slow');
  if (behind > LIM.slowBytes && droppable(payloadStr)) return;
  write(q, buf);
}

function kill(p, code, why) {
  if (p.dead) return;
  try { p.sock.write(closeFrame(code || 1000, why)); } catch (e) { }
  try { p.sock.end(); } catch (e) { }
  setTimeout(() => { try { p.sock.destroy(); } catch (e) { } }, 1500).unref();
  gone(p);
}
/* called exactly once per connection, whatever way it ended */
function gone(p) {
  if (p.dead) return; p.dead = true; peers.delete(p); clearTimeout(p.helloT);
  const room = p.room; if (!room) return;
  if (p.role === 'h') {
    rooms.delete(room.code);
    for (const q of room.friends.values()) { send(q, 'X'); kill(q, 1000, 'room closed'); }
    room.friends.clear();
  } else if (p.role === 'c') {
    if (room.friends.get(p.id) === p) { room.friends.delete(p.id); send(room.host, 'X ' + p.id); }
  }
}

function newPeer(sock, ip, head) {
  const p = { sock, ip, buf: Buffer.alloc(0), frag: null, role: '', room: null, id: 0, last: Date.now(), tok: LIM.burst, tokAt: Date.now(), dead: false, helloT: null };
  peers.add(p);
  sock.setNoDelay(true); sock.setKeepAlive(true, 30000); sock.setTimeout(0);
  sock.on('data', d => { try { onData(p, d); } catch (e) { log('frame error: ' + e.message); kill(p, 1011, 'error'); } });
  sock.on('error', () => { });
  sock.on('close', () => gone(p));
  p.helloT = setTimeout(() => { if (!p.role) kill(p, 1008, 'hello'); }, LIM.helloMs); p.helloT.unref();
  if (head && head.length) onData(p, head);
  return p;
}

function onData(p, chunk) {
  bytes.in += chunk.length;
  p.buf = p.buf.length ? Buffer.concat([p.buf, chunk]) : chunk;
  for (; ;) {
    if (p.dead) return;
    const b = p.buf; if (b.length < 2) return;
    const fin = !!(b[0] & 0x80), op = b[0] & 0x0f, masked = !!(b[1] & 0x80);
    if (b[0] & 0x70) return kill(p, 1002, 'extensions');     // we never negotiate any
    let len = b[1] & 0x7f, off = 2;
    if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; }
    else if (len === 127) { if (b.length < 10) return; if (b.readUInt32BE(2)) return kill(p, 1009, 'big'); len = b.readUInt32BE(6); off = 10; }
    if (!masked) return kill(p, 1002, 'unmasked');           // a browser always masks
    if (len > LIM.frame) return kill(p, 1009, 'big');
    if (b.length < off + 4 + len) return;                    // the rest has not arrived yet
    const data = Buffer.allocUnsafe(len);
    for (let i = 0, o = off + 4; i < len; i++) data[i] = b[o + i] ^ b[off + (i & 3)];
    p.buf = b.subarray(off + 4 + len); p.last = Date.now();
    if (op >= 8) {                                            // control frames
      if (!fin || len > 125) return kill(p, 1002, 'control');
      if (op === 8) { try { p.sock.write(closeFrame(len >= 2 ? data.readUInt16BE(0) : 1000)); } catch (e) { } try { p.sock.end(); } catch (e) { } gone(p); return; }
      if (op === 9) write(p, frame(10, data));
      continue;                                               // pong: nothing to do (p.last is fresh)
    }
    if (op === 0) {                                           // continuation of a fragmented message
      if (!p.frag) return kill(p, 1002, 'order');
      p.frag.len += len; if (p.frag.len > LIM.frame) return kill(p, 1009, 'big');
      p.frag.parts.push(data);
      if (fin) { const all = Buffer.concat(p.frag.parts); p.frag = null; message(p, all.toString('utf8')); }
    } else if (op === 1) {
      if (p.frag) return kill(p, 1002, 'order');
      if (fin) message(p, data.toString('utf8')); else p.frag = { parts: [data], len };
    } else return kill(p, 1003, 'text only');                 // binary frames are not used by the game
  }
}

/* ---------------------------------------------------------------- rooms */
function take(p) {                                            // token bucket: stops a flood from one connection
  const now = Date.now(); p.tok = Math.min(LIM.burst, p.tok + (now - p.tokAt) * LIM.rate / 1000); p.tokAt = now;
  if (p.tok < 1) return false; p.tok--; return true;
}
function newCode() {
  for (let k = 0; k < 50; k++) { let c = ''; for (let i = 0; i < 5; i++) c += ALPHA[crypto.randomInt(ALPHA.length)]; if (!rooms.has(c)) return c; }
  return '';
}
function badJoin(p, why) {                                    // a wrong code: slow down guessing
  const now = Date.now(), r = ipBad.get(p.ip) || { n: 0, t: now };
  if (now - r.t > 60000) { r.n = 0; r.t = now; } r.n++; ipBad.set(p.ip, r);
  send(p, 'N ' + (r.n > LIM.badPerMin ? 'rate' : why)); kill(p, 1000, 'no');
}
function message(p, s) {
  if (!take(p)) return kill(p, 1008, 'too fast');
  if (!p.role) {
    if (s === 'H') {
      if (rooms.size >= LIM.rooms) { send(p, 'N busy'); return kill(p, 1000, 'busy'); }
      const code = newCode(); if (!code) { send(p, 'N busy'); return kill(p, 1000, 'busy'); }
      p.role = 'h'; p.room = { code, host: p, friends: new Map(), next: 1, active: Date.now() }; rooms.set(code, p.room);
      send(p, 'R ' + code); return;
    }
    if (s.startsWith('J ')) {
      const ban = ipBad.get(p.ip); if (ban && ban.n > LIM.badPerMin && Date.now() - ban.t < 60000) { send(p, 'N rate'); return kill(p, 1000, 'rate'); }
      const room = rooms.get(s.slice(2).trim().toUpperCase());
      if (!room) return badJoin(p, 'code');
      if (room.friends.size >= LIM.friends) { send(p, 'N full'); return kill(p, 1000, 'full'); }
      p.role = 'c'; p.room = room; p.id = room.next++; room.friends.set(p.id, p); room.active = Date.now();
      send(p, 'O'); send(room.host, 'O ' + p.id); return;
    }
    return kill(p, 1002, 'hello');
  }
  const room = p.room; room.active = Date.now(); served++;
  if (p.role === 'c') {                                        // friend -> host
    if (s.charCodeAt(0) === 68 /* D */ && s.charCodeAt(1) === 32) {
      if (s.length > LIM.friendMsg) return kill(p, 1009, 'big');                           // a real game client never sends this much: it is not one
      const behind = room.host.sock.writableLength;                                        // how much the HOST has not read yet
      if (behind > LIM.hardBytes) return kill(p, 1013, 'host too slow');                   // the host cannot keep up: stop THIS friend, the host stays
      if (behind > LIM.slowBytes && s.startsWith('D {"t":"in"')) return;                   // position updates are sent 25 times a second anyway: drop them
      send(room.host, 'M ' + p.id + ' ' + s.slice(2));
    } else if (s === 'H' || s[0] === 'J') kill(p, 1002, 'order');
    return;
  }
  switch (s.charCodeAt(0)) {                                   // host -> friends
    case 84: { /* T id payload */ const i = s.indexOf(' ', 2); if (s.charCodeAt(1) !== 32 || i < 3) break; const q = room.friends.get(Number(s.slice(2, i))); if (q) { const pay = s.slice(i + 1); toPeer(q, pay, textFrame('M ' + pay)); } break; }
    case 65: { /* A payload */ if (s.charCodeAt(1) !== 32) break; const pay = s.slice(2), buf = textFrame('M ' + pay); for (const q of room.friends.values()) toPeer(q, pay, buf); break; }
    case 75: { /* K id */ const q = room.friends.get(Number(s.slice(2))); if (q) { send(q, 'X'); kill(q, 1000, 'removed'); } break; }
  }
}

/* ---------------------------------------------------------------- http + upgrade */
const clientIp = (req, sock) => { const xf = String(req.headers['x-forwarded-for'] || '').split(',').map(x => x.trim()).filter(Boolean); return xf.length ? xf[xf.length - 1] : (sock.remoteAddress || '?'); };
function allowConn(ip) { const now = Date.now(), r = ipConn.get(ip) || { n: 0, t: now }; if (now - r.t > 60000) { r.n = 0; r.t = now; } r.n++; ipConn.set(ip, r); return r.n <= LIM.connPerMin; }

const server = http.createServer((req, res) => {
  const path = String(req.url || '/').split('?')[0];
  if (path === '/health') {
    res.writeHead(200, { 'content-type': 'application/json', 'access-control-allow-origin': '*', 'cache-control': 'no-store' });
    res.end(JSON.stringify({ ok: 1, rooms: rooms.size, peers: peers.size, up: Math.round((Date.now() - started) / 1000), inKB: Math.round(bytes.in / 1024), outKB: Math.round(bytes.out / 1024) })); return;
  }
  res.writeHead(200, { 'content-type': 'text/plain; charset=utf-8', 'cache-control': 'no-store' });
  res.end('Arena Magic relay is running.\n');
});
server.on('upgrade', (req, sock, head) => {
  const key = req.headers['sec-websocket-key'], ip = clientIp(req, sock);
  sock.on('error', () => { });
  if (req.method !== 'GET' || !/websocket/i.test(String(req.headers.upgrade || '')) || !key || req.headers['sec-websocket-version'] !== '13') { sock.end('HTTP/1.1 400 Bad Request\r\nConnection: close\r\n\r\n'); return; }
  if (peers.size >= LIM.sockets || !allowConn(ip)) { sock.end('HTTP/1.1 503 Service Unavailable\r\nConnection: close\r\nRetry-After: 30\r\n\r\n'); return; }
  const accept = crypto.createHash('sha1').update(key + GUID).digest('base64');
  sock.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
  newPeer(sock, ip, head);
});
server.on('clientError', (e, sock) => { try { sock.end('HTTP/1.1 400 Bad Request\r\n\r\n'); } catch (x) { } });

/* ---------------------------------------------------------------- housekeeping */
const log = m => console.log(new Date().toISOString() + ' ' + m);
let beat = 0;
setInterval(() => {
  const now = Date.now(); beat++;
  for (const p of [...peers]) {
    if (now - p.last > LIM.deadMs) { kill(p, 1001, 'timeout'); continue; }
    send(p, 'P'); if (beat % 2 === 0) write(p, frame(9, Buffer.alloc(0)));   // app heartbeat every beat, WebSocket ping every second beat
  }
  for (const r of [...rooms.values()]) if (now - r.active > LIM.idleRoomMs) { log('closing idle room ' + r.code); kill(r.host, 1001, 'idle'); }
}, LIM.beatMs).unref();
setInterval(() => { const now = Date.now(); for (const m of [ipConn, ipBad]) for (const [k, r] of m) if (now - r.t > 120000) m.delete(k); log('rooms ' + rooms.size + ' peers ' + peers.size + ' messages ' + served); }, 5 * 60 * 1000).unref();
process.on('uncaughtException', e => log('uncaught: ' + (e && e.stack || e)));
process.on('unhandledRejection', e => log('unhandled: ' + e));
const stop = () => { for (const p of [...peers]) kill(p, 1001, 'restart'); setTimeout(() => process.exit(0), 300); };
process.on('SIGTERM', stop); process.on('SIGINT', stop);

if (require.main === module) server.listen(PORT, '0.0.0.0', () => log('Arena Magic relay listening on port ' + PORT));
module.exports = { server, rooms, peers, LIM, ALPHA, ipBad, ipConn };
