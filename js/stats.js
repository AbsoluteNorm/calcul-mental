// Derived statistics: per-exercise spaced-repetition state, daily/weekly aggregates, recommendations.
export const DAY = 864e5;
// Leitner boxes: days before the next review
export const INTERVALS = [0, 1, 3, 7, 15, 30, 60];
export const STATUS = {
  new: { label: 'Nouveau', cls: 'new' },
  ko: { label: 'À revoir', cls: 'ko' },
  weak: { label: 'Fragile', cls: 'weak' },
  ok: { label: 'Acquis', cls: 'ok' },
  master: { label: 'Maîtrisé', cls: 'master' },
};
export const STATUS_ORDER = ['master', 'ok', 'weak', 'ko', 'new'];
const FAMILY = /\.G\d+$/;   // ids of generated families
export const GRADE = [{ label: 'Raté', cls: 'g0' }, { label: 'Hésitant', cls: 'g1' }, { label: 'Réussi', cls: 'g2' }];

export function dayKey(t) {
  const d = new Date(t);
  return d.getFullYear() + '-' + String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0');
}
export function startOfDay(t = Date.now()) { const d = new Date(t); d.setHours(0, 0, 0, 0); return d.getTime(); }
export function startOfWeek(t) { const d = new Date(startOfDay(t)); const wd = (d.getDay() + 6) % 7; d.setDate(d.getDate() - wd); return d.getTime(); }

export function compute(sessions) {
  const att = [];
  for (const s of sessions.values()) for (const a of s.a) att.push(a);
  att.sort((x, y) => x.t - y.t);
  const st = new Map();
  const days = new Map();
  for (const a of att) {
    let o = st.get(a.i);
    if (!o) { o = { n: 0, g: [0, 0, 0], tSum: 0, best: 0, box: 0, last: 0, lastG: -1, h: [] }; st.set(a.i, o); }
    o.n++; o.g[a.g]++; o.tSum += a.d;
    if (a.g === 2 && (!o.best || a.d < o.best)) o.best = a.d;
    if (a.g === 2) {
      // a generated family (new numbers at every draw) moves up once a day at most:
      // five draws in a row are one session, not five spaced reviews
      const day = dayKey(a.t);
      if (!(FAMILY.test(a.i) && o.up === day)) { o.box = o.n === 1 ? 2 : Math.min(o.box + 1, INTERVALS.length - 1); o.up = day; }
    } else if (a.g === 1) o.box = o.box <= 2 ? 1 : o.box - 1;
    else { o.box = 0; o.up = null; }
    o.last = a.t; o.lastG = a.g; o.h.push(a);
    const k = dayKey(a.t);
    let d = days.get(k);
    if (!d) { d = { n: 0, g: [0, 0, 0], ms: 0 }; days.set(k, d); }
    d.n++; d.g[a.g]++; d.ms += a.d;
  }
  for (const o of st.values()) {
    o.due = o.last + INTERVALS[o.box] * DAY;
    o.avg = o.tSum / o.n;
    o.status = o.lastG === 0 ? 'ko' : o.box <= 1 ? 'weak' : o.box <= 3 ? 'ok' : 'master';
  }
  return { att, st, days };
}

export function statusOf(C, id) { return C.st.get(id)?.status || 'new'; }
export function isDue(C, id, t = Date.now()) { const o = C.st.get(id); return !!o && o.due <= t; }

export function streak(C, t = Date.now()) {
  let n = 0;
  const d = new Date(startOfDay(t));
  if (!C.days.has(dayKey(d.getTime()))) d.setDate(d.getDate() - 1);
  while (C.days.has(dayKey(d.getTime()))) { n++; d.setDate(d.getDate() - 1); }
  return n;
}
export function bestStreak(C) {
  const keys = [...C.days.keys()].sort();
  let best = 0, cur = 0, prev = null;
  for (const k of keys) {
    const t = new Date(k + 'T12:00:00').getTime();
    cur = prev !== null && Math.round((t - prev) / DAY) === 1 ? cur + 1 : 1;
    best = Math.max(best, cur); prev = t;
  }
  return best;
}

// Weeks from the first attempt to now, counting both ends.
export function weeksActive(C, t = Date.now()) {
  if (!C.att.length) return 1;
  return Math.round((startOfWeek(t) - startOfWeek(C.att[0].t)) / (7 * DAY)) + 1;
}

export function weekly(C, weeks = 12, t = Date.now()) {
  const w0 = startOfWeek(t) - (weeks - 1) * 7 * DAY;
  const out = Array.from({ length: weeks }, (_, i) => ({ t: w0 + i * 7 * DAY, n: 0, ok: 0, mid: 0, ms: 0 }));
  for (const a of C.att) {
    if (a.t < w0) continue;
    const i = Math.floor((startOfWeek(a.t) - w0) / (7 * DAY) + 0.01);
    const w = out[i]; if (!w) continue;
    w.n++; w.ms += a.d; if (a.g === 2) w.ok++; if (a.g === 1) w.mid++;
  }
  return out;
}

export function agg(list) {
  const r = { n: 0, g: [0, 0, 0], ms: 0 };
  for (const a of list) { r.n++; r.g[a.g]++; r.ms += a.d; }
  r.rate = r.n ? r.g[2] / r.n : 0;
  r.avg = r.n ? r.ms / r.n : 0;
  return r;
}

const shuffle = arr => { for (let i = arr.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [arr[i], arr[j]] = [arr[j], arr[i]]; } return arr; };
export { shuffle };

// Review priority: failed first, then how overdue relative to the interval, then low box.
export function reviewScore(o, t = Date.now()) {
  const over = (t - o.due) / Math.max(DAY, INTERVALS[o.box] * DAY);
  return (o.lastG === 0 ? 100 : 0) + (o.lastG === 1 ? 20 : 0) + over * 10 - o.box;
}

// Recommended mix: due reviews, then new calculations from chapters already started and easier
// levels first, then the weakest already-seen ones.
// New calculations give way as reviews pile up (40 %, then 20 % past one session's worth, none past
// two), so the backlog shrinks instead of growing. Failed ones come first among the reviews but take
// at most 60 % of them, so that overdue calculations that are still known get their turn.
export function recommend(C, pool, N) {
  const t = Date.now();
  const due = pool.filter(it => isDue(C, it.id, t)).sort((a, b) => reviewScore(C.st.get(b.id), t) - reviewScore(C.st.get(a.id), t));
  const fresh = pool.filter(it => !C.st.has(it.id));
  const started = new Set(pool.filter(it => C.st.has(it.id)).map(it => it.c));
  const nextLevel = new Map();
  for (const it of fresh) nextLevel.set(it.c, Math.min(nextLevel.get(it.c) ?? 9, it.l));
  const freshScored = shuffle(fresh.slice()).sort((a, b) =>
    (started.has(b.c) - started.has(a.c)) || (a.l - b.l));
  const share = due.length >= 2 * N ? 0 : due.length >= N ? 0.2 : 0.4;
  const nDue = Math.min(due.length, N - Math.min(Math.round(N * share), fresh.length));
  const ko = due.filter(it => C.st.get(it.id).lastG === 0), known = due.filter(it => C.st.get(it.id).lastG !== 0);
  const nKoDue = Math.min(ko.length, Math.max(nDue - known.length, Math.ceil(nDue * 0.6)));
  const picked = ko.slice(0, nKoDue).concat(known.slice(0, nDue - nKoDue));
  const nNew = Math.min(N - picked.length, freshScored.length);
  // take new ones spread over a few chapters, not 10 from the same one
  const byCh = new Map();
  for (const it of freshScored) { if (!byCh.has(it.c)) byCh.set(it.c, []); byCh.get(it.c).push(it); }
  const chs = [...byCh.keys()].sort((a, b) => (started.has(b) - started.has(a)) || (nextLevel.get(a) - nextLevel.get(b))).slice(0, 4);
  const newPicked = [];
  while (newPicked.length < nNew && chs.some(c => byCh.get(c).length)) {
    for (const c of chs) { const L = byCh.get(c); if (L.length && newPicked.length < nNew) newPicked.push(L.shift()); }
  }
  picked.push(...newPicked);
  if (picked.length < N) {
    const ids = new Set(picked.map(it => it.id));
    const rest = pool.filter(it => !ids.has(it.id)).sort((a, b) => {
      const A = C.st.get(a.id), B = C.st.get(b.id);
      return (A ? A.box : -1) - (B ? B.box : -1) || (A ? A.last : 0) - (B ? B.last : 0);
    });
    picked.push(...rest.slice(0, N - picked.length));
  }
  return {
    items: shuffle(picked),
    nDue: picked.filter(it => isDue(C, it.id, t) && C.st.get(it.id).lastG !== 0).length,
    nKo: picked.filter(it => C.st.get(it.id)?.lastG === 0).length,
    nNew: picked.filter(it => !C.st.has(it.id)).length,
    backlog: due.length,
    freshLeft: fresh.length,
  };
}
