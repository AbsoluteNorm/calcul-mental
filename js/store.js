// Persistence + cloud sync.
// Data model (identical locally, in the Claude artifact database and in a GitHub gist):
//   session  = { id, m (mode), lb (label), t0, t1, dev, a: [ {i: "6.12", t: ms, d: ms, g: 0|1|2} ] }
//   prefs    = { key: { v: value, t: updatedAt } }   (merged key by key, last writer wins)
// Sessions are only ever written by the device that created them, and attempts are merged
// by union, so devices can work offline and converge without conflicts.

const LS = 'calcul-mental.v1';
const GIST_FILE = 'calcul-mental.json';
const now = () => Date.now();
export const rid = (n = 10) => Array.from(crypto.getRandomValues(new Uint8Array(n)), b => 'abcdefghijklmnopqrstuvwxyz0123456789'[b % 36]).join('');

export const S = { sessions: new Map(), prefs: {}, dev: '', gist: null, ver: 0, localOk: true };
export const sync = { kind: 'local', state: 'idle', msg: '', last: 0 };

const subs = new Set();
const syncSubs = new Set();
export const onChange = fn => (subs.add(fn), () => subs.delete(fn));
export const onSync = fn => (syncSubs.add(fn), () => syncSubs.delete(fn));
function changed() { S.ver++; for (const f of subs) { try { f(); } catch (e) { console.error(e); } } }
function setSync(state, msg = '') {
  sync.state = state; sync.msg = msg;
  if (state === 'ok') sync.last = now();
  for (const f of syncSubs) { try { f(); } catch (e) { console.error(e); } }
}

// ---------- local ----------
function lsRead() { try { return JSON.parse(localStorage.getItem(LS) || 'null'); } catch { return null; } }
function lsWrite() {
  try {
    localStorage.setItem(LS, JSON.stringify({ dev: S.dev, sessions: Object.fromEntries(S.sessions), prefs: S.prefs, gist: S.gist }));
    S.localOk = true;
  } catch { S.localOk = false; }
}
let saveT = 0;
function saveLocal() { clearTimeout(saveT); saveT = setTimeout(lsWrite, 250); }
export function flushLocal() { clearTimeout(saveT); lsWrite(); }

export function initLocal() {
  const o = lsRead() || {};
  S.dev = o.dev || rid(6);
  for (const s of Object.values(o.sessions || {})) if (validSession(s)) S.sessions.set(s.id, s);
  S.prefs = o.prefs || {};
  S.gist = o.gist || null;
  lsWrite();
}

export function pref(k, d) { const p = S.prefs[k]; return p && 'v' in p ? p.v : d; }
export function setPref(k, v) {
  S.prefs[k] = { v, t: now() };
  saveLocal(); remote?.pushPrefs(); changed();
}
export function saveSession(s) {
  S.sessions.set(s.id, s);
  saveLocal(); remote?.pushSession(s.id); changed();
}

// ---------- merge ----------
function validSession(s) { return s && typeof s.id === 'string' && Array.isArray(s.a) && typeof s.t0 === 'number'; }
const aKey = x => x.i + '@' + x.t;
function mergeSession(s) {
  if (!validSession(s)) return false;
  const resetAt = pref('resetAt', 0);
  if (s.t0 < resetAt) return false;
  const a = s.a.filter(x => x && typeof x.i === 'string' && typeof x.t === 'number' && [0, 1, 2].includes(x.g));
  const cur = S.sessions.get(s.id);
  if (!cur) { S.sessions.set(s.id, { ...s, a }); return true; }
  const have = new Set(cur.a.map(aKey));
  const add = a.filter(x => !have.has(aKey(x)));
  const t1 = Math.max(cur.t1 || 0, s.t1 || 0);
  if (!add.length && t1 === (cur.t1 || 0)) return false;
  const all = cur.a.concat(add).sort((x, y) => x.t - y.t);
  S.sessions.set(s.id, { ...cur, a: all, t1 });
  return true;
}
function mergePrefs(p) {
  let ch = false;
  for (const [k, v] of Object.entries(p || {})) {
    if (!v || typeof v !== 'object' || typeof v.t !== 'number' || !('v' in v)) continue;
    const c = S.prefs[k];
    if (!c || v.t > c.t) { S.prefs[k] = v; ch = true; }
  }
  if (ch) purgeReset();
  return ch;
}
function purgeReset() {
  const r = pref('resetAt', 0);
  if (!r) return;
  for (const [id, s] of S.sessions) if (s.t0 < r) S.sessions.delete(id);
}
export function mergeAll({ sessions = [], prefs = {} }) {
  let ch = mergePrefs(prefs);
  for (const s of sessions) ch = mergeSession(s) || ch;
  if (ch) { saveLocal(); changed(); }
  return ch;
}
function snapshot() {
  const ids = [...S.sessions.keys()].sort();
  const sessions = {};
  for (const id of ids) sessions[id] = S.sessions.get(id);
  const prefs = {};
  for (const k of Object.keys(S.prefs).sort()) prefs[k] = S.prefs[k];
  return { v: 1, sessions, prefs };
}
export function exportJSON() { return JSON.stringify(snapshot()); }
export function importJSON(text) {
  const o = JSON.parse(text);
  if (!o || typeof o !== 'object' || !o.sessions) throw new Error('Fichier non reconnu');
  const before = S.sessions.size;
  mergeAll({ sessions: Object.values(o.sessions), prefs: o.prefs || {} });
  for (const s of Object.values(o.sessions)) if (S.sessions.has(s.id)) remote?.pushSession(s.id);
  remote?.pushPrefs();
  return S.sessions.size - before;
}
export async function resetAll() {
  const ids = [...S.sessions.keys()];
  S.prefs.resetAt = { v: now(), t: now() };
  S.sessions.clear();
  flushLocal();
  if (remote) await remote.reset(ids);
  changed();
}

// ---------- remote adapters ----------
let remote = null;

export async function startSync() {
  const inArtifact = typeof window.claude?.use === 'function';
  if (inArtifact) {
    sync.kind = 'claude';
    setSync('busy', 'Connexion au cloud Claude…');
    try { remote = await claudeAdapter(); } catch (e) { console.warn(e); remote = null; }
    if (!remote) { sync.kind = 'local'; setSync('off', 'Connecte-toi à Claude pour synchroniser'); }
    return;
  }
  if (S.gist?.token) {
    sync.kind = 'gist';
    remote = gistAdapter();
    remote.syncNow();
  } else {
    sync.kind = 'local';
    setSync('off', 'Progression enregistrée sur cet appareil');
  }
}
export function syncNow() { return remote?.syncNow?.(); }
export function canGist() { return typeof window.claude?.use !== 'function'; }

// Claude artifact database: one private document per session under data/users/<id>/
async function claudeAdapter() {
  const db = await window.claude.use('db');
  if (!db) return null;
  const user = await window.claude.use('user');
  const uid = user ? await user.id() : null;
  if (!uid) return null;
  const col = db.collection('data/users/' + uid);
  const remoteLen = new Map();
  let remotePrefs = '';
  let first = true;
  let dead = false;
  const timer = setTimeout(() => setSync('warn', 'Cloud injoignable pour le moment — tout est gardé ici'), 10000);

  const writers = new Map();
  function queue(docId, body, delay = 1200) {
    let w = writers.get(docId);
    if (!w) { w = { busy: false, again: false, t: 0, body: null }; writers.set(docId, w); }
    w.body = body;
    if (w.busy) { w.again = true; return; }
    clearTimeout(w.t);
    w.t = setTimeout(() => run(docId, w), delay);
  }
  async function run(docId, w, retry = true) {
    if (dead) return;
    w.busy = true; w.again = false;
    const body = w.body();
    try {
      if (body === null) await col.doc(docId).delete();
      else await col.doc(docId).set(body);
      if (!first) setSync('ok');
    } catch (e) {
      const code = e?.code || 'unavailable';
      if (code === 'unavailable' && retry) { w.busy = false; setTimeout(() => run(docId, w, false), 1500 + Math.random() * 2500); return; }
      if (code === 'quota_exceeded') setSync('err', 'Espace cloud plein : exporte puis réinitialise tes données');
      else if (code === 'revoked' || code === 'not_granted') { dead = true; setSync('off', 'Synchronisation indisponible dans cette vue'); }
      else setSync('warn', 'Enregistrement cloud différé');
    }
    w.busy = false;
    if (w.again) { w.again = false; w.t = setTimeout(() => run(docId, w), 600); }
  }
  function flushAll() {
    for (const [docId, w] of writers) if (!w.busy && w.t) { clearTimeout(w.t); w.t = 0; run(docId, w); }
  }
  document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'hidden') flushAll(); });

  const sessionBody = id => () => { const s = S.sessions.get(id); return s ? { ...s, dev: s.dev || S.dev } : null; };
  const prefsBody = () => ({ p: S.prefs, t: now() });

  function uploadMissing() {
    for (const [id, s] of S.sessions) if ((remoteLen.get(id) ?? -1) < s.a.length) queue('s-' + id, sessionBody(id), 300);
    if (JSON.stringify(S.prefs) !== remotePrefs && Object.keys(S.prefs).length) queue('prefs', prefsBody, 300);
  }

  col.onSnapshot(snap => {
    const sessions = [];
    let prefs = {};
    remoteLen.clear();
    for (const d of snap.docs) {
      const v = d.data() || {};
      if (d.id === 'prefs') { prefs = v.p || {}; remotePrefs = JSON.stringify(v.p || {}); }
      else if (d.id.startsWith('s-')) { sessions.push(v); remoteLen.set(v.id, Array.isArray(v.a) ? v.a.length : 0); }
    }
    mergeAll({ sessions, prefs });
    if (!snap.metadata.fromCache) {
      clearTimeout(timer);
      if (first) { first = false; uploadMissing(); }
      if (sync.state !== 'err') setSync('ok');
    }
  }, err => {
    clearTimeout(timer);
    dead = err?.code === 'revoked';
    setSync(dead ? 'off' : 'err', dead ? 'Synchronisation indisponible dans cette vue' : 'Synchronisation interrompue — recharge la page');
  });

  return {
    pushSession(id) { queue('s-' + id, sessionBody(id)); },
    pushPrefs() { queue('prefs', prefsBody, 800); },
    syncNow() { uploadMissing(); flushAll(); },
    async reset(ids) {
      for (const id of ids) queue('s-' + id, () => null, 50);
      queue('prefs', prefsBody, 50);
      flushAll();
    },
  };
}

// GitHub gist: one private gist holding the whole snapshot (standalone PWA only)
function gistAdapter() {
  const API = 'https://api.github.com';
  let running = null, again = false, t = 0;
  async function gh(path, opt = {}) {
    const r = await fetch(API + path, {
      ...opt,
      headers: { Authorization: 'Bearer ' + S.gist.token, Accept: 'application/vnd.github+json', ...(opt.body ? { 'Content-Type': 'application/json' } : {}) },
    });
    if (r.status === 401) throw new Error('Jeton GitHub refusé (expiré ou sans le droit « gist »)');
    if (r.status === 404) { const e = new Error('Gist introuvable'); e.code = 404; throw e; }
    if (!r.ok) throw new Error('GitHub a répondu ' + r.status);
    return r.json();
  }
  async function locate() {
    if (S.gist.id) return;
    for (let page = 1; page <= 5; page++) {
      const list = await gh(`/gists?per_page=100&page=${page}`);
      const g = list.find(g => g.files && g.files[GIST_FILE]);
      if (g) { S.gist.id = g.id; flushLocal(); return; }
      if (list.length < 100) break;
    }
    const g = await gh('/gists', { method: 'POST', body: JSON.stringify({ description: 'Calcul mental — progression synchronisée', public: false, files: { [GIST_FILE]: { content: exportJSON() } } }) });
    S.gist.id = g.id; flushLocal();
  }
  async function once() {
    setSync('busy', 'Synchronisation…');
    await locate();
    let g;
    try { g = await gh('/gists/' + S.gist.id); }
    catch (e) { if (e.code === 404) { S.gist.id = ''; await locate(); g = await gh('/gists/' + S.gist.id); } else throw e; }
    const f = g.files?.[GIST_FILE];
    let text = f?.content || '';
    if (f?.truncated && f.raw_url) text = await (await fetch(f.raw_url)).text();
    if (text) { try { const o = JSON.parse(text); mergeAll({ sessions: Object.values(o.sessions || {}), prefs: o.prefs || {} }); } catch { /* corrupt remote: overwrite */ } }
    const mine = exportJSON();
    if (mine !== text) await gh('/gists/' + S.gist.id, { method: 'PATCH', body: JSON.stringify({ files: { [GIST_FILE]: { content: mine } } }) });
    S.gist.last = now(); flushLocal();
    setSync('ok');
  }
  async function syncNow() {
    if (running) { again = true; return running; }
    running = (async () => {
      try { await once(); } catch (e) { setSync('err', e.message || 'Synchronisation impossible'); }
      running = null;
      if (again) { again = false; setTimeout(syncNow, 500); }
    })();
    return running;
  }
  document.addEventListener('visibilitychange', () => {
    if (document.visibilityState === 'visible' && now() - (S.gist?.last || 0) > 120000) syncNow();
  });
  const soon = () => { clearTimeout(t); t = setTimeout(syncNow, 4000); };
  return { pushSession: soon, pushPrefs: soon, syncNow, async reset() { await syncNow(); } };
}

export async function connectGist(token) {
  S.gist = { token: token.trim(), id: '', last: 0 };
  flushLocal();
  sync.kind = 'gist';
  remote = gistAdapter();
  await remote.syncNow();
  return sync.state === 'ok';
}
export function disconnectGist() {
  S.gist = null; flushLocal();
  remote = null; sync.kind = 'local';
  setSync('off', 'Progression enregistrée sur cet appareil');
}
