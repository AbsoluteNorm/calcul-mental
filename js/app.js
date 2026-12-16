import * as store from './store.js';
import { S, pref, setPref, sync } from './store.js';
import * as ST from './stats.js';
import { GENERATORS } from './gen.js';
import { BASES } from './gen-bases.js';
import { PARTS } from './parts/index.js';
import { TIPS, NTIPS } from './tips.js';
import * as SND from './sound.js';

{
const $ = (s, r = document) => r.querySelector(s);
const view = $('#view');
const HUES = [0, 262, 285, 305, 328, 350, 18, 40, 62, 85, 135, 158, 178, 198, 218, 235, 248,
  274, 295, 316, 339, 4, 29, 51, 73, 110, 146, 168, 188, 208, 226,
  254, 270, 288, 308, 330, 22, 44, 96, 122, 148, 170, 190, 210, 230, 70, 352];   // one per chapter
const MACROS = {
  '\\ch': '\\operatorname{ch}', '\\sh': '\\operatorname{sh}', '\\th': '\\operatorname{th}', '\\tr': '\\operatorname{tr}',
  '\\rg': '\\operatorname{rg}', '\\Vect': '\\operatorname{Vect}', '\\Sp': '\\operatorname{Sp}', '\\Re': '\\operatorname{Re}',
  '\\Im': '\\operatorname{Im}', '\\PGCD': '\\operatorname{PGCD}', '\\dd': '\\mathrm{d}', '\\R': '\\mathbb{R}', '\\C': '\\mathbb{C}',
  '\\N': '\\mathbb{N}', '\\Z': '\\mathbb{Z}', '\\Q': '\\mathbb{Q}', '\\K': '\\mathbb{K}',
  '\\Ker': '\\operatorname{Ker}', '\\Cov': '\\operatorname{Cov}', '\\Card': '\\operatorname{Card}', '\\Id': '\\operatorname{Id}',
  '\\suit': '\\sim', '\\tp': '{#1}^{\\top}',   // the two notations that depend on the track: see NOTA
};
// "X follows the law" and the transpose are not written the same way in the two tracks the app serves
const NOTA = {
  mp: { name: 'MPSI / MP', ex: 'X\\sim\\mathcal{B}(n,p),\\quad A^{\\top}', macros: { '\\suit': '\\sim', '\\tp': '{#1}^{\\top}' } },
  ecg: { name: 'ECG', ex: 'X\\hookrightarrow\\mathcal{B}(n,p),\\quad {}^{t}\\!A', macros: { '\\suit': '\\hookrightarrow', '\\tp': '{}^{t}\\!{#1}' } },
};
// A family or a chapter that belongs to one track only says so at the end of its title
const TRACKS = { all: 'Les deux', mp: 'MPSI / MP', ecg: 'ECG' };
const trackOfTitle = t => (/\((MPSI\/MP|MP)\)$/.test(t) ? 'mp' : /\(ECG\)$/.test(t) ? 'ecg' : '');
const GROUPS = [
  { name: 'Calcul matriciel', ch: [1, 2, 3, 4, 5] },
  { name: 'Analyse', ch: [6, 7, 8, 9] },
  { name: 'Suites et équations', ch: [10, 11] },
  { name: 'Polynômes', ch: [12] },
  { name: 'Intégration', ch: [13, 14, 15, 16] },
  { name: 'Bases du calcul', ch: [17, 18, 19, 20] },
  { name: 'Fonctions usuelles', ch: [21, 22, 23] },
  { name: 'Complexes, sommes, arithmétique', ch: [24, 25, 26] },
  { name: 'Séries, permutations, géométrie', ch: [27, 28, 29, 30] },
  { name: 'Algèbre linéaire', ch: [31, 32, 33, 34, 35] },
  { name: 'Dénombrement', ch: [36, 37] },
  { name: 'Probabilités', ch: [38, 39, 40, 41, 42, 43, 44, 45, 46] },
];
const MODES = {
  reco: { name: 'Recommandée', ico: 'i-wave', h: 262, text: 'Révisions dues, erreurs récentes et nouveaux calculs, dosés pour toi.' },
  random: { name: 'Aléatoire', ico: 'i-play', h: 40, text: 'Tirage au hasard dans les chapitres et niveaux choisis.' },
  gen: { name: 'Infini', ico: 'i-inf', h: 158, text: 'Des nombres nouveaux à chaque tirage. Les types de calcul que tu maîtrises le moins reviennent plus souvent.' },
  sprint: { name: 'Sprint chrono', ico: 'i-clock', h: 18, text: 'Le plus de calculs possible en un temps limité.' },
  book: { name: 'Dans l’ordre', ico: 'i-book', h: 198, text: 'Parcours du programme, chapitre après chapitre.' },
  review: { name: 'Révision des erreurs', ico: 'i-redo', h: 350, text: 'Seulement les calculs ratés ou fragiles, les plus urgents d’abord.' },
  fav: { name: 'Favoris', ico: 'i-heart', h: 328, text: 'Les calculs que tu as marqués d’un cœur.' },
};
const LABEL = { ...Object.fromEntries(Object.entries(MODES).map(([k, v]) => [k, v.name])), single: 'Calcul isolé', retry: 'Reprise des erreurs', prop: 'Proposition' };
// where a calculation comes from: the book, bonus ones written in its style, or a generated family
const SRC = { book: 'Livre', bonus: 'Bonus', gen: 'Générés' };
const SRC_KEYS = Object.keys(SRC);
const defCfg = () => ({ mode: 'reco', inc: [], exc: [], subs: [], lv: [1, 2, 3], src: SRC_KEYS.slice(), st: 'all', n: 15, dur: 5 });
const DEF_TARGETS = { 1: 45, 2: 90, 3: 150 };

let DATA, ITEMS = [], BYID = new Map(), CH = {};
let route = 'accueil';
let X = null;               // live session
let B = null;               // builder config
let tick = 0;
const openCh = new Set();    // open chapters in the catalogue
const openTip = new Set();   // open chapters in the tips
let DAILY = null;            // the day's calculation on the home screen
let dayTick = 0;
let catFilter = 'all';

// ---------- helpers ----------
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const ic = (id, cls = '') => `<svg class="${cls}" aria-hidden="true"><use href="#${id}"/></svg>`;
const stars = l => `<span class="stars lv${l}" aria-label="${l} étoile${l > 1 ? 's' : ''}">${ic('i-star').repeat(l)}</span>`;
const pct = x => Math.round(x * 100) + ' %';
const now = () => Date.now();
const hueStyle = c => `style="--h:${HUES[c]}"`;
function fmt(ms) {
  const s = Math.round(ms / 1000);
  if (s < 60) return s + ' s';
  const m = Math.floor(s / 60), r = s % 60;
  if (m < 60) return m + ' min' + (r ? ' ' + String(r).padStart(2, '0') : '');
  return Math.floor(m / 60) + ' h ' + String(m % 60).padStart(2, '0');
}
const clock = ms => { const s = Math.max(0, Math.floor(ms / 1000)); return Math.floor(s / 60) + ':' + String(s % 60).padStart(2, '0'); };
const dateFmt = new Intl.DateTimeFormat('fr-FR', { weekday: 'long', day: 'numeric', month: 'long' });
const shortFmt = new Intl.DateTimeFormat('fr-FR', { weekday: 'short', day: 'numeric', month: 'short' });
const timeFmt = new Intl.DateTimeFormat('fr-FR', { hour: '2-digit', minute: '2-digit' });
const plural = (n, a, b) => n + ' ' + (n > 1 ? b : a);

const rcache = new Map();
let rnota = '';   // the notation the cached renders were made with
const nota = () => (NOTA[pref('nota')] ? pref('nota') : 'mp');
function tex(src) {
  if (!window.katex) return `<code>${esc(src)}</code>`;
  try { return window.katex.renderToString('\\displaystyle ' + src, { macros: { ...MACROS, ...NOTA[nota()].macros }, throwOnError: false, strict: false }); }
  catch { return `<code>${esc(src)}</code>`; }
}
function rich(s) {
  if (!s) return '';
  const nt = nota();   // changed by a button, a sync from another device or an import
  if (nt !== rnota) { rcache.clear(); rnota = nt; }
  let h = rcache.get(s);
  if (h) return h;
  const parts = [];
  let buf = '', math = false;
  for (let i = 0; i < s.length; i++) {
    const c = s[i];
    if (c === '$' && s[i - 1] !== '\\') { parts.push([math, buf]); buf = ''; math = !math; } else buf += c;
  }
  parts.push([math, buf]);
  h = parts.map(([m, t]) => (m ? tex(t) : esc(t))).join('');
  if (rcache.size > 4000) rcache.clear();   // generated statements are new strings at every draw
  rcache.set(s, h);
  return h;
}
function fitMath(root = document) {
  for (const el of root.querySelectorAll('.math')) {
    el.style.fontSize = '';
    const k = el.clientWidth / el.scrollWidth;
    if (k < 1) el.style.fontSize = Math.max(0.55, k * 0.98) * parseFloat(getComputedStyle(el).fontSize) + 'px';
  }
}
// Animations play when a page is entered, not when it is merely refreshed, and never if the
// system asks for reduced motion.
const motion = () => !matchMedia('(prefers-reduced-motion: reduce)').matches;
function countUp(root) {
  if (!motion()) return;
  for (const el of root.querySelectorAll('[data-n]')) {
    const to = +el.dataset.n, node = el.firstChild;
    if (!(to > 0) || node?.nodeType !== 3) continue;
    const t0 = performance.now(), dur = 450 + Math.min(450, to * 10);
    const step = t => {
      const k = Math.min(1, Math.max(0, (t - t0) / dur));
      node.nodeValue = Math.round(to * (1 - (1 - k) ** 3));
      if (k < 1 && el.isConnected) requestAnimationFrame(step);
    };
    node.nodeValue = '0'; requestAnimationFrame(step);
  }
}
let toastT;
function toast(msg) {
  const t = $('#toast'); t.textContent = msg; t.classList.add('on');
  clearTimeout(toastT); toastT = setTimeout(() => t.classList.remove('on'), 2600);
}
// Sounds: 0 none, 1 the rare moments (end of a sprint or a session, daily goal, record), 2 also a click at each answer shown
const sndLevel = () => pref('snd', 1);
const sfx = (name, min = 1) => { if (sndLevel() >= min) SND.play(name); };
// What a saved attempt deserves: the daily goal just reached, or a personal best. nBefore: today's count before it.
let recAt = 0;
function cheer(it, d, record, nBefore) {
  const goal = pref('goal', 20);
  if (nBefore < goal && nBefore + 1 >= goal) { toast(`Objectif du jour atteint : ${goal} calculs` + (record ? ` · record sur ${it.id}` : '')); sfx('goal'); }
  else if (record) {
    toast('Nouveau record sur ' + it.id + ' : ' + fmt(d));
    if (Date.now() - recAt > 60e3) { recAt = Date.now(); sfx('record'); }   // every record has its toast, but the sound stays rare
  }
}
let Cver = -1, Cc = null;
const stats = () => { if (Cver !== S.ver) { Cc = ST.compute(S.sessions); Cver = S.ver; } return Cc; };
const targets = () => ({ ...DEF_TARGETS, ...pref('targets', {}) });
const targetMs = it => (targets()[it.l] || 60) * 1000;
const isFav = id => !!pref('f:' + id, false);
const progOff = () => pref('progOff', []);
// the chosen track hides what belongs to the other one only (it stays in the catalogue)
const track = () => (TRACKS[pref('track')] ? pref('track') : 'all');
const trackOff = (it, tr = track()) => tr !== 'all' && !!it.tk && it.tk !== tr;
const chHidden = c => { const tr = track(); return tr !== 'all' && ITEMS.every(it => it.c !== c || trackOff(it, tr)); };
const progItems = () => { const off = progOff(), tr = track(); return ITEMS.filter(it => !off.includes(it.c) && !trackOff(it, tr)); };
const subKey = it => it.c + '|' + (it.s || '');
const srcOf = it => (it.g ? 'gen' : it.b ? 'bonus' : 'book');
// A generated family has one id and one line of statistics, and new numbers at every draw.
const SAMPLE = new Map();    // the example shown outside sessions
const draw = it => { const r = it.make(); return { q: r.q, a: r.a, h: r.h }; };
const sample = (it, again = false) => { if (again || !SAMPLE.has(it.id)) SAMPLE.set(it.id, draw(it)); return SAMPLE.get(it.id); };
const face = (it, inst) => (it.g ? inst || sample(it) : it);   // statement, answer and hint to display
const lineOf = it => (it.g ? it.t : it.q);                      // one line in a list
const consigneOf = it => it.k ?? CH[it.c].consigne;
const srcTag = it => (it.g ? `<span class="tag">${ic('i-inf')}généré</span>` : it.b ? '<span class="tag">bonus</span>' : '');

// ---------- sheet / dialogs ----------
function openSheet(html, cls = '') {
  const sh = $('#sheet');
  sh.innerHTML = `<div class="panel ${cls}${sh.hidden ? '' : ' still'}" role="dialog" aria-modal="true">${html}</div>`;
  sh.hidden = false;
  fitMath(sh);
  sh.querySelector('button, [href], input')?.focus({ preventScroll: true });
}
function closeSheet() { const sh = $('#sheet'); sh.hidden = true; sh.innerHTML = ''; dlgResolve?.(false); dlgResolve = null; }
let dlgResolve = null;
function confirmDlg({ title, text, ok = 'Confirmer', cancel = 'Annuler', danger = false }) {
  return new Promise(res => {
    openSheet(`<div class="pbody"><h2>${esc(title)}</h2><p class="muted">${text}</p>
      <div class="row" style="justify-content:flex-end"><button class="btn" data-act="dlg-no">${esc(cancel)}</button>
      <button class="btn ${danger ? 'hot' : 'primary'}" data-act="dlg-yes">${esc(ok)}</button></div></div>`);
    dlgResolve = res;
  });
}

// ---------- item detail ----------
function openItem(id, inst) {
  const it = BYID.get(id); if (!it) return;
  if (it.g && inst) SAMPLE.set(id, inst);
  const v = face(it), k = consigneOf(it);
  const ch = CH[it.c], o = stats().st.get(id), fav = isFav(id);
  const st = ST.STATUS[o?.status || 'new'];
  const hist = o ? o.h.slice(-14).map(a => `<i class="${ST.GRADE[a.g].cls}" title="${ST.GRADE[a.g].label}, ${shortFmt.format(a.t)}">${clock(a.d)}</i>`).join('') : '';
  openSheet(`<div class="qcard ch" ${hueStyle(it.c)}>
    <div class="qband"><div class="t"><i>${it.id}</i><span>${esc(ch.title)}${it.s ? ' · <span class="sub">' + rich(it.s) + '</span>' : ''}${srcTag(it)}</span></div>
      <div class="row">${stars(it.l)}<button class="btn icon ghost" style="color:#fff" data-act="close" aria-label="Fermer">${ic('i-x')}</button></div></div>
    <div class="qbody">
      ${it.g ? `<p class="fam-note"><b>${rich(it.t)}</b><span>Un exemple parmi une infinité : les nombres changent à chaque tirage, la réponse est calculée par l’app.</span></p>` : ''}
      ${k ? `<p class="consigne">${rich(k)}</p>` : ''}
      <div class="math">${rich(v.q)}</div>
      <div id="detAns"><button class="btn block reveal-btn" data-act="det-reveal">Afficher la réponse</button></div>
      <div class="spread"><span class="pill"><span class="dot" style="background:var(--st-${st.cls})"></span>${st.label}</span>
        <span class="small muted">${o ? `${plural(o.n, 'essai', 'essais')} · ${pct(o.g[2] / o.n)} réussis · moyenne ${fmt(o.avg)}${o.best ? ' · record ' + fmt(o.best) : ''}` : it.g ? 'Jamais travaillée' : 'Jamais travaillé'}</span></div>
      ${hist ? `<div class="histline" aria-label="Derniers essais">${hist}</div>` : ''}
      <div class="row"><button class="btn primary" data-act="practice" data-id="${id}">${ic('i-play')}${it.g ? '5 tirages de cette famille' : 'S’entraîner sur ce calcul'}</button>
        ${it.g ? `<button class="btn" data-act="det-again" data-id="${id}">${ic('i-redo')}Autre exemple</button>` : ''}
        <button class="btn" data-act="fav" data-id="${id}" aria-pressed="${fav}">${ic(fav ? 'i-heart-f' : 'i-heart', fav ? 'fav-on' : '')}${fav ? 'Favori' : 'Ajouter aux favoris'}</button>
        ${X ? '' : `<a class="btn ghost" href="#conseils" data-act="tips-ch" data-c="${it.c}">${ic('i-bulb')}Conseils du chapitre</a>`}</div>
    </div></div>`, 'qcard');
}
const hintHTML = (it, lab = 'Idée') => `<div class="hint">${ic('i-bulb')}<div><b>${lab} :</b> ${rich(it.h)}</div></div>`;
function answerHTML(it, extra = '', withHint = true) {
  return `<div class="answer"><p class="lab">${ic('i-check')}Réponse${extra}</p><div class="math">${rich(it.a)}</div>
    ${it.h && withHint ? hintHTML(it) : ''}</div>`;
}

// ---------- pools & queues ----------
function cfgStatus(cfg) { return cfg.mode === 'review' ? 'review' : cfg.mode === 'fav' ? 'fav' : cfg.st; }
function poolFor(cfg, base = ITEMS) {
  const C = stats(), t = now(), stf = cfgStatus(cfg), tr = track();
  const subCh = new Set(cfg.subs.map(s => +s.split('|')[0]));
  const src = cfg.mode === 'gen' ? ['gen'] : cfg.src?.length ? cfg.src : SRC_KEYS;
  return base.filter(it => {
    if (trackOff(it, tr)) return false;
    if (!src.includes(srcOf(it))) return false;
    if (cfg.inc.length && !cfg.inc.includes(it.c)) return false;
    if (cfg.exc.includes(it.c)) return false;
    if (subCh.has(it.c) && !cfg.subs.includes(subKey(it))) return false;
    if (!cfg.lv.includes(it.l)) return false;
    const s = ST.statusOf(C, it.id);
    switch (stf) {
      case 'new': return s === 'new';
      case 'seen': return s !== 'new';
      case 'review': return s === 'ko' || s === 'weak';
      case 'due': return ST.isDue(C, it.id, t);
      case 'fav': return isFav(it.id);
      default: return true;
    }
  });
}
function buildQueue(cfg) {
  const C = stats();
  const pool = poolFor(cfg);
  const n = cfg.n || pool.length;
  switch (cfg.mode) {
    case 'reco': return ST.recommend(C, pool, n).items.map(it => it.id);
    case 'book': return pool.slice(0, n).map(it => it.id);
    case 'sprint': return ST.shuffle(pool.slice()).map(it => it.id);
    case 'gen': {
      // draws with replacement: weaker families more often, never the same twice in a row,
      // and a family already drawn gives way to the others
      if (!cfg.n || !pool.length) return ST.shuffle(pool.slice()).map(it => it.id);
      const W = { ko: 5, weak: 4, new: 3, ok: 2, master: 1 };
      const w = pool.map(it => W[ST.statusOf(C, it.id)]), out = [];
      while (out.length < cfg.n) {
        const ws = w.map((x, j) => (pool.length > 1 && pool[j].id === out[out.length - 1] ? 0 : x));
        let r = Math.random() * ws.reduce((a, b) => a + b, 0), j = 0;
        while (j < ws.length - 1 && (r -= ws[j]) >= 0) j++;
        if (!ws[j]) j = ws.findIndex(x => x > 0);
        out.push(pool[j].id); w[j] /= 2;
      }
      return out;
    }
    case 'review': {
      const t = now();
      return ST.shuffle(pool.slice().sort((a, b) => ST.reviewScore(C.st.get(b.id), t) - ST.reviewScore(C.st.get(a.id), t)).slice(0, n)).map(it => it.id);
    }
    default: return ST.shuffle(pool.slice()).slice(0, n).map(it => it.id);
  }
}
function cfgLabel(cfg) {
  const chs = cfg.inc.length ? cfg.inc : null;
  let where = chs ? chs.map(c => CH[c].title).join(', ') : 'tous chapitres';
  if (chs && chs.length > 2) where = plural(chs.length, 'chapitre', 'chapitres');
  if (!chs && cfg.exc.length) where += ' sauf ' + cfg.exc.length;
  return (MODES[cfg.mode]?.name || 'Session') + ' · ' + where;
}
function startFromCfg(cfg, label) {
  const ids = buildQueue(cfg);
  if (!ids.length) { toast('Aucun calcul ne correspond à ces critères.'); return; }
  startSession({ ids, mode: cfg.mode, label: label || cfgLabel(cfg), sprintMin: cfg.mode === 'sprint' ? cfg.dur : 0, pool: cfg.mode === 'sprint' ? ids.slice() : null });
}

// ---------- session engine ----------
function startSession({ ids, mode, label, sprintMin = 0, pool = null }) {
  closeSheet();
  dayAbandon();
  X = {
    ids, mode, label, pool, i: 0, results: [], paused: false, done: false, timeUp: false,
    rec: { id: store.rid(), m: mode, lb: label, t0: now(), t1: now(), dev: S.dev, a: [] },
    sprint: sprintMin ? { total: sprintMin * 60000, used: 0, since: now() } : null,
    scratch: pref('scratch', false), q: null,
  };
  $('#session').hidden = false;
  document.body.style.overflow = 'hidden';
  nextQ();
  clearInterval(tick); tick = setInterval(onTick, 200);
}
const qElapsed = () => X.q ? X.q.acc + (X.q.since ? now() - X.q.since : 0) : 0;
const sprintLeft = () => X.sprint.total - (X.sprint.used + (X.sprint.since ? now() - X.sprint.since : 0));
function nextQ() {
  if (X.i >= X.ids.length) {
    if (X.sprint && X.pool?.length) X.ids = X.ids.concat(ST.shuffle(X.pool.slice()));
    else return finish();
  }
  const it = BYID.get(X.ids[X.i]);
  X.q = { id: it.id, acc: 0, since: X.paused ? 0 : now(), revealed: false, d: 0, inst: it.g ? draw(it) : null };
  renderQ(true);
}
function reveal() {
  if (!X?.q || X.q.revealed || X.paused) return;
  X.q.acc = qElapsed(); X.q.since = 0; X.q.d = X.q.acc; X.q.revealed = true;
  sfx('click', 2);
  X.q.fx = true;
  renderQ(false);
  X.q.fx = false;
}
function hint() {
  if (!X?.q || X.q.revealed || X.q.hint || X.paused || X.busy || !face(BYID.get(X.q.id), X.q.inst).h) return;
  X.q.hint = true;
  renderQ(false);
}
function grade(g) {
  if (!X?.q?.revealed || X.done || X.busy) return;
  if (g === 2 && X.q.hint) return; // with the hint, « hésitant » at best
  const it = BYID.get(X.q.id), C = stats(), o = C.st.get(it.id);
  const a = { i: it.id, t: now(), d: Math.round(X.q.d / 100) * 100, g };
  const record = g === 2 && o?.best && a.d < o.best;
  X.rec.a.push(a); X.rec.t1 = a.t;
  X.results.push({ id: it.id, d: a.d, g, inst: X.q.inst });
  const nBefore = C.days.get(ST.dayKey(a.t))?.n || 0;
  store.saveSession({ ...X.rec, a: X.rec.a.slice() });
  cheer(it, a.d, record, nBefore);
  X.combo = g === 2 ? (X.combo || 0) + 1 : 0;   // successes in a row
  X.i++;
  advance(g);
}
function skip() {
  if (!X?.q || X.done || X.busy) return;
  X.results.push({ id: X.q.id, skip: true });
  X.i++;
  advance();
}
// The card leaves before the next one enters; inputs are ignored meanwhile.
function advance(g) {
  const cur = X, card = $('#session .qcard');
  const next = () => { if (X !== cur || X.done) return; X.busy = false; if (X.timeUp) finish(); else nextQ(); };
  if (!motion() || !card) return next();
  X.busy = true;
  card.classList.add('leave', g == null ? 'sk' : 'g' + g);
  setTimeout(next, 170);
}
function pause() {
  if (!X || X.done || X.paused) return;
  if (X.q && X.q.since) { X.q.acc = qElapsed(); X.q.since = 0; }
  if (X.sprint?.since) { X.sprint.used += now() - X.sprint.since; X.sprint.since = 0; }
  X.paused = true; renderQ(false);
}
function resume() {
  if (!X?.paused) return;
  X.paused = false;
  if (X.q && !X.q.revealed) X.q.since = now();
  if (X.sprint && !X.timeUp) X.sprint.since = now();
  renderQ(false);
}
function onTick() {
  if (!X || X.done) return;
  const el = $('#clk');
  if (X.sprint) {
    const left = sprintLeft(), sec = Math.ceil(left / 1000);
    if (!X.timeUp && sec >= 1 && sec <= 5 && sec !== X.sprint.beep) { X.sprint.beep = sec; sfx('tick'); }   // the last five seconds
    if (left <= 0 && !X.timeUp) {
      sfx('timeup');
      X.timeUp = true; X.sprint.used = X.sprint.total; X.sprint.since = 0;
      if (!X.results.length && !X.q?.revealed) { reveal(); }
      toast('Temps écoulé : termine ce calcul.');
      renderQ(false);
    }
    if (el) el.textContent = clock(Math.max(0, left));
    const bar = $('#sbar'); if (bar) bar.style.width = (100 * Math.max(0, left) / X.sprint.total) + '%';
  } else if (el) el.textContent = clock(qElapsed());
}
async function quit() {
  if (!X) return;
  if (X.done) return closeSession();
  const n = X.results.filter(r => !r.skip).length;
  if (!n) return closeSession();
  pause();
  const ok = await confirmDlg({ title: 'Terminer la session ?', text: `Tes ${plural(n, 'réponse est enregistrée', 'réponses sont enregistrées')}. Tu verras le bilan.`, ok: 'Voir le bilan', cancel: 'Continuer' });
  closeSheet();
  if (ok) finish(); else resume();
}
function closeSession() {
  clearInterval(tick);
  X = null;
  $('#session').hidden = true; $('#session').innerHTML = '';
  document.body.style.overflow = '';
  render();
}

function sessionTop(fresh) {
  let prog;
  if (X.sprint) prog = `<div class="s-prog sprint"><b id="sbar" style="width:${100 * Math.max(0, sprintLeft()) / X.sprint.total}%"></b></div>`;
  else if (X.ids.length <= 60) {
    prog = '<div class="s-prog">' + X.ids.map((id, k) => {
      const r = X.results[k];
      return `<i class="${r ? (r.skip ? 'sk' : 'g' + r.g) : k === X.i ? 'cur' : ''}${fresh && k === X.i - 1 ? ' just' : ''}"></i>`;
    }).join('') + '</div>';
  } else prog = `<div class="s-prog sprint"><b style="width:${100 * X.i / X.ids.length}%;background:var(--accent)"></b></div>`;
  const cnt = X.sprint ? plural(X.results.filter(r => !r.skip).length, 'fait', 'faits') : `${Math.min(X.i + 1, X.ids.length)} / ${X.ids.length}`;
  return `<div class="s-top">
    <button class="btn icon ghost" data-act="s-quit" aria-label="Terminer la session">${ic('i-x')}</button>
    ${prog}${X.combo >= 3 ? `<span class="combo${fresh ? ' pop' : ''}" title="${X.combo} réussis d’affilée">${ic('i-flame')}${X.combo}</span>` : ''}<span class="s-count">${cnt}</span>
    <span class="s-clock" id="clk" ${X.timeUp ? 'style="color:var(--ko)"' : ''}>${X.sprint ? clock(Math.max(0, sprintLeft())) : clock(qElapsed())}</span>
    <button class="btn icon ghost" data-act="s-pause" aria-label="Pause">${ic('i-pause')}</button></div>`;
}
function renderQ(fresh) {
  const box = $('#session');
  const it = BYID.get(X.q.id), ch = CH[it.c], o = stats().st.get(it.id), q = X.q;
  const v = face(it, q.inst), k = consigneOf(it);
  const tgt = targetMs(it);
  const speed = q.revealed ? (q.d <= tgt ? ` · ${fmt(q.d)}, dans l'objectif` : ` · ${fmt(q.d)} (objectif ${fmt(tgt)})`) : '';
  const fav = isFav(it.id);
  const meta = o ? `${it.g ? 'Type de calcul déjà travaillé' : 'Déjà vu'} <b>${o.n}</b> fois · dernier essai : <b>${ST.GRADE[o.lastG].label.toLowerCase()}</b>${o.best ? ` · record <b>${fmt(o.best)}</b>` : ''}` : `<b>${it.g ? 'Nouveau type de calcul' : 'Nouveau calcul'}</b>`;
  const prevScratch = box.querySelector('canvas');
  box.innerHTML = `${sessionTop(fresh)}
  <div class="s-main">
    <article class="qcard ch ${fresh ? 'enter' : ''}" ${hueStyle(it.c)}>
      <div class="qband"><div class="t"><i>${it.id}</i><span>${esc(ch.title)}${it.s ? ' · <span class="sub">' + rich(it.s) + '</span>' : ''}${srcTag(it)}</span></div>${stars(it.l)}</div>
      <div class="qbody">
        ${k ? `<p class="consigne">${rich(k)}</p>` : ''}
        <div class="math">${rich(v.q)}</div>
        ${v.h && q.hint ? hintHTML(v, 'Coup de pouce') : ''}
        ${v.h && !q.hint && !q.revealed ? `<button class="btn ghost hint-btn" data-act="s-hint">${ic('i-bulb')}Coup de pouce <span class="kbd">I</span></button>` : ''}
        ${q.revealed ? answerHTML(v, speed, !q.hint) : ''}
      </div>
    </article>
    ${X.scratch ? `<div class="scratch"><span class="ph">Une ligne de notes, au plus (stylet ou doigt)</span><canvas></canvas><button class="btn ghost clr" data-act="s-clear">Effacer</button></div>` : ''}
    <p class="s-meta">${meta} · objectif ${fmt(tgt)}</p>
  </div>
  <div class="s-actions">
    ${q.revealed
      ? `<div class="grades${q.fx ? ' in' : ''}">
          <button class="grade g0" data-act="grade" data-g="0">Raté<small>à revoir vite <span class="kbd">1</span></small></button>
          <button class="grade g1" data-act="grade" data-g="1">Hésitant<small>juste mais laborieux <span class="kbd">2</span></small></button>
          <button class="grade g2" data-act="grade" data-g="2" ${q.hint ? 'disabled' : ''}>Réussi<small>${q.hint ? 'coup de pouce utilisé' : 'net et rapide <span class="kbd">3</span>'}</small></button></div>`
      : `<button class="btn primary big block" data-act="s-reveal">Afficher la réponse <span class="kbd">Espace</span></button>`}
    <div class="s-tools">
      <button class="btn ghost" data-act="s-skip" ${q.revealed ? 'disabled' : ''}>${ic('i-skip')}Passer</button>
      <button class="btn ghost" data-act="s-scratch" aria-pressed="${X.scratch}">${ic('i-pen')}${X.scratch ? 'Masquer' : 'Notes'}</button>
      <button class="btn ghost" data-act="fav" data-id="${it.id}" aria-pressed="${fav}">${ic(fav ? 'i-heart-f' : 'i-heart', fav ? 'fav-on' : '')}<span>Favori</span></button>
    </div>
  </div>
  ${X.paused ? `<div class="paused"><h2>En pause</h2><p class="muted">Le chrono est arrêté.</p><button class="btn primary big" data-act="s-resume">Reprendre</button></div>` : ''}`;
  fitMath(box);
  if (X.scratch) setupScratch(box.querySelector('.scratch canvas'), fresh ? null : prevScratch);
  if (fresh) box.scrollTop = 0;
}
function setupScratch(cv, prev) {
  const dpr = window.devicePixelRatio || 1;
  const r = cv.getBoundingClientRect();
  cv.width = r.width * dpr; cv.height = r.height * dpr;
  const g = cv.getContext('2d');
  if (prev && prev.width) g.drawImage(prev, 0, 0);
  g.scale(dpr, dpr); g.lineCap = 'round'; g.lineJoin = 'round';
  g.strokeStyle = getComputedStyle(document.documentElement).getPropertyValue('--ink').trim() || '#000';
  let last = null;
  cv.addEventListener('pointerdown', e => { cv.setPointerCapture(e.pointerId); last = [e.offsetX, e.offsetY]; cv.parentElement.querySelector('.ph')?.remove(); });
  cv.addEventListener('pointermove', e => {
    if (!last) return;
    g.lineWidth = e.pointerType === 'pen' ? 1 + 2.4 * (e.pressure || .5) : 2.2;
    g.beginPath(); g.moveTo(...last); g.lineTo(e.offsetX, e.offsetY); g.stroke();
    last = [e.offsetX, e.offsetY];
  });
  const up = () => { last = null; };
  cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up);
}

function finish() {
  if (!X || X.done) return;
  if (X.q && !X.q.revealed && X.q.since) { X.q.acc = qElapsed(); X.q.since = 0; }
  X.done = true; clearInterval(tick);
  const res = X.results.filter(r => !r.skip);
  if (!res.length) return closeSession();
  const C = stats();
  const n = res.length, g = [0, 0, 0];
  let ms = 0, fast = null;
  for (const r of res) { g[r.g]++; ms += r.d; if (r.g === 2 && (!fast || r.d < fast.d)) fast = r; }
  const score = (g[2] + 0.5 * g[1]) / n;
  const R = 54, L = 2 * Math.PI * R;
  let off = 0;
  const arcs = [[2, 'var(--ok)'], [1, 'var(--mid)'], [0, 'var(--ko)']].map(([k, col]) => {
    const len = L * g[k] / n; const s = `<circle r="${R}" cx="64" cy="64" fill="none" stroke="${col}" stroke-width="14" stroke-dasharray="${Math.max(0, len - (g[k] && g[k] < n ? 3 : 0))} ${L}" stroke-dashoffset="${-off}"/>`;
    off += len; return g[k] ? s : '';
  }).join('');
  const retry = res.filter(r => r.g < 2).map(r => r.id);
  const msg = score >= .9 ? 'Impressionnant !' : score >= .75 ? 'Très bonne session' : score >= .5 ? 'Bon travail, continue' : 'Les erreurs d’aujourd’hui sont les réflexes de demain';
  $('#session').innerHTML = `<div class="s-main sum" style="align-content:start;max-width:860px">
    <div class="sum-hero">
      <div class="ring"><svg viewBox="0 0 128 128"><circle r="${R}" cx="64" cy="64" fill="none" stroke="var(--panel-2)" stroke-width="14"/>${arcs}</svg>
        <div class="lab"><b data-n="${Math.round(100 * g[2] / n)}">${Math.round(100 * g[2] / n)}<small style="font-size:20px">%</small></b><span>réussis</span></div></div>
      <div class="stack" style="gap:12px"><h1>${msg}</h1><p class="muted">${esc(X.label)}</p>
        <div class="kpis">
          <div class="kpi"><b style="color:var(--ok)" data-n="${g[2]}">${g[2]}</b><span>réussis</span></div>
          <div class="kpi"><b style="color:var(--mid)" data-n="${g[1]}">${g[1]}</b><span>hésitants</span></div>
          <div class="kpi"><b style="color:var(--ko)" data-n="${g[0]}">${g[0]}</b><span>ratés</span></div>
          <div class="kpi"><b data-n="${n}">${n}</b><span>calculs</span></div>
          <div class="kpi"><b>${fmt(ms)}</b><span>de réflexion</span></div>
          <div class="kpi"><b>${fmt(ms / n)}</b><span>par calcul</span></div>
        </div></div>
    </div>
    <div class="row">
      ${retry.length ? `<button class="btn hot big" data-act="retry" data-ids="${retry.join(',')}">${ic('i-redo')}${retry.length > 1 ? `Refaire les ${retry.length} erreurs` : 'Refaire l’erreur'}</button>` : ''}
      <button class="btn primary big" data-act="s-again">${ic('i-play')}Nouvelle session</button>
      <button class="btn big" data-act="s-close">Terminer</button>
    </div>
    <div class="section-h"><h2>Détail</h2><p>${fast ? `Plus rapide : ${fast.id} en ${fmt(fast.d)}` : ''}</p></div>
    <div class="reslist">${res.map(r => {
      const it = BYID.get(r.id), o = C.st.get(r.id), slow = r.d > targetMs(it);
      return `<button class="res" data-act="item" data-id="${r.id}" ${r.inst ? `data-k="${X.results.indexOf(r)}"` : ''}><i style="background:var(--${['ko', 'mid', 'ok'][r.g]})"></i>
        <div class="q"><span class="id">${r.id} · ${esc(CH[it.c].title)}</span><div class="mini">${rich(face(it, r.inst).q)}</div></div>
        <span class="tm">${fmt(r.d)}<small style="color:var(--${slow ? 'ko' : 'ink-3'})">${slow ? 'au-delà de l’objectif' : ST.GRADE[r.g].label}</small>${o?.n > 1 ? `<small>moy. ${fmt(o.avg)}</small>` : ''}</span></button>`;
    }).join('')}</div>
  </div>`;
  $('#session').scrollTop = 0;
  countUp($('#session'));
  if (score >= .8 && n >= 5) confetti();
  if (n >= 3) sfx(score >= .8 && n >= 5 ? 'great' : 'done');
}
function confetti() {
  const box = document.createElement('div'); box.className = 'confetti';
  box.innerHTML = Array.from({ length: 70 }, () => `<i style="left:${Math.random() * 100}%;background:oklch(.7 .18 ${HUES[1 + Math.floor(Math.random() * (HUES.length - 1))]});animation-delay:${Math.random() * .5}s;transform:rotate(${Math.random() * 360}deg)"></i>`).join('');
  document.body.appendChild(box); setTimeout(() => box.remove(), 2600);
}

// ---------- views ----------
function chBadge(c, cls = '') { return `<i class="${cls}">${c}</i>`; }
function ringSVG(val, max, col = 'var(--accent)') {
  const R = 50, L = 2 * Math.PI * R, k = Math.min(1, max ? val / max : 0);
  return `<svg viewBox="0 0 120 120"><circle r="${R}" cx="60" cy="60" fill="none" stroke="var(--panel-2)" stroke-width="12"/>
    <circle r="${R}" cx="60" cy="60" fill="none" stroke="${col}" stroke-width="12" stroke-linecap="round" stroke-dasharray="${L * k} ${L}"/></svg>`;
}

function proposals() {
  const C = stats(), t = now(), prog = progItems(), off = progOff();
  const out = [];
  const due = prog.filter(it => ST.isDue(C, it.id, t));
  if (due.length) out.push({ ico: 'i-redo', h: 350, title: `${plural(due.length, 'calcul', 'calculs')} à réviser`, text: 'Leur date de révision est arrivée. Les ratés passent en premier.', prop: { ...defCfg(), mode: 'random', st: 'due', exc: off, n: Math.min(20, due.length) } });
  const chs = DATA.chapters.filter(c => !off.includes(c.n) && !chHidden(c.n));
  const chAgg = chs.map(c => {
    const list = C.att.filter(a => BYID.get(a.i)?.c === c.n && a.t > t - 60 * ST.DAY);
    const A = ST.agg(list);
    const items = prog.filter(it => it.c === c.n);
    const seen = items.filter(it => C.st.has(it.id)).length;
    const tg = list.length ? list.reduce((s, a) => s + a.d / targetMs(BYID.get(a.i)), 0) / list.length : 0;
    return { c, A, seen, total: items.length, slow: tg, fam: items.every(it => it.g) };
  });
  const weak = chAgg.filter(x => x.A.n >= 6 && x.A.rate < .75).sort((a, b) => a.A.rate - b.A.rate)[0];
  if (weak) out.push({ ico: 'i-wave', h: HUES[weak.c.n], title: `Point faible : ${weak.c.title}`, text: `${pct(weak.A.rate)} de réussite sur tes ${weak.A.n} derniers essais. Une session ciblée ?`, prop: { ...defCfg(), mode: 'reco', inc: [weak.c.n], n: 12 } });
  const slow = chAgg.filter(x => x.A.n >= 6 && x.slow > 1.15 && x !== weak).sort((a, b) => b.slow - a.slow)[0];
  if (slow) out.push({ ico: 'i-clock', h: HUES[slow.c.n], title: `Gagner en vitesse : ${slow.c.title}`, text: `Tu mets en moyenne ${Math.round(slow.slow * 100)} % du temps cible. Sprint de 5 minutes sur ce chapitre.`, prop: { ...defCfg(), mode: 'sprint', inc: [slow.c.n], st: 'seen', dur: 5 } });
  const fresh = chAgg.filter(x => x.seen === 0).sort((a, b) => a.c.n - b.c.n)[0];
  if (fresh && fresh.fam) out.push({ ico: 'i-inf', h: HUES[fresh.c.n], title: `À découvrir : ${fresh.c.title}`, text: `${fresh.total} types de calcul aux nombres tirés au hasard, jamais travaillés. On commence par les ★.`, prop: { ...defCfg(), mode: 'gen', inc: [fresh.c.n], lv: [1], n: 10 } });
  else if (fresh) out.push({ ico: 'i-book', h: HUES[fresh.c.n], title: `À découvrir : ${fresh.c.title}`, text: `${fresh.total} calculs jamais travaillés. On commence par les ★.`, prop: { ...defCfg(), mode: 'book', inc: [fresh.c.n], st: 'new', lv: [1], n: 10 } });
  if (chs.length) out.splice(Math.min(2, out.length), 0, { ico: 'i-inf', h: 158, title: 'Calculs à l’infini', text: `${NFAM} types de calcul aux nombres tirés au hasard : jamais deux fois le même énoncé.`, prop: { ...defCfg(), mode: 'gen', exc: off, n: 15 } });
  const l2 = ST.agg(C.att.filter(a => BYID.get(a.i)?.l === 2));
  if (l2.n >= 15 && l2.rate >= .7) out.push({ ico: 'i-star', h: 18, title: 'Défi ★★★', text: `${pct(l2.rate)} de réussite en ★★ : place aux calculs très difficiles.`, prop: { ...defCfg(), mode: 'random', lv: [3], exc: off, n: 8 } });
  const nFav = prog.filter(it => isFav(it.id)).length;
  if (nFav) out.push({ ico: 'i-heart', h: 328, title: `Tes favoris (${nFav})`, text: 'Les calculs que tu as mis de côté.', prop: { ...defCfg(), mode: 'fav', n: 0 } });
  if (out.length < 3) out.push({ ico: 'i-clock', h: 40, title: 'Sprint de 3 minutes', text: 'Tout le programme, au hasard. Combien en feras-tu ?', prop: { ...defCfg(), mode: 'sprint', exc: off, dur: 3 } });
  if (out.length < 3) out.push({ ico: 'i-play', h: 198, title: 'Dans l’ordre du programme', text: 'Reprendre le parcours chapitre par chapitre.', prop: { ...defCfg(), mode: 'book', exc: off, st: 'new', n: 15 } });
  return out.slice(0, 4);
}
let PROPS = [], RECO = null;
const FAMILIES = GENERATORS.concat(BASES, PARTS);
let NEX = 0, NBON = 0, NFAM = 0;   // fixed calculations (book and bonus), bonus ones among them, generated families

// ---------- home: the day's calculation, the week, the opening line ----------
// One generated family a day, the same on every device: the date picks it among the easier
// families of the program. Its state lives here because the home screen is rebuilt after each save.
const DAY_LABEL = 'Calcul du jour';
const hash = s => { let h = 2166136261; for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619); return h >>> 0; };
function dayPool() {
  const fam = ITEMS.filter(it => it.g && it.l <= 2), off = progOff(), tr = track();
  const mine = fam.filter(it => !off.includes(it.c) && !trackOff(it, tr));
  return mine.length ? mine : fam;
}
function daily(t = now()) {
  const day = ST.dayKey(t), busy = DAILY && (DAILY.phase === 'run' || DAILY.phase === 'shown');
  const sig = track() + '|' + progOff().join(',');   // a change of track or of program draws the day's family again
  if (!busy && (DAILY?.day !== day || (DAILY.phase === 'idle' && DAILY.sig !== sig))) {
    const pool = dayPool(), it = pool[hash(day) % pool.length];
    DAILY = { day, sig, id: it.id, main: it.id, inst: null, phase: 'idle', acc: 0, since: 0, d: 0, g: -1 };
  }
  if (DAILY.phase === 'idle') {   // already done today, here or on another device?
    // the day's family, or else the first one done today: the pool was another one then (track, program, version)
    const done = [...S.sessions.values()].filter(s => s.lb === DAY_LABEL && ST.dayKey(s.t0) === DAILY.day && BYID.has(s.a[0]?.i)).sort((a, b) => a.t0 - b.t0);
    const a = (done.find(s => s.a[0].i === DAILY.main) || done[0])?.a[0];
    if (a) Object.assign(DAILY, { id: a.i, main: a.i, phase: 'done', d: a.d, g: a.g });
  }
  return DAILY;
}
const dayElapsed = () => DAILY.acc + (DAILY.since ? now() - DAILY.since : 0);
function dayTicker() {
  clearInterval(dayTick);
  dayTick = setInterval(() => {
    if (DAILY?.phase !== 'run') return clearInterval(dayTick);
    const el = $('#dayClk'); if (el) el.textContent = clock(dayElapsed());
  }, 250);
}
// A statement seen and left unanswered is dropped: the next draw has new numbers.
function dayAbandon() {
  if (DAILY?.phase !== 'run' && DAILY?.phase !== 'shown') return;
  clearInterval(dayTick);
  DAILY = null;
}
function dayRun(id) {
  const D = daily();
  DAILY = { ...D, id, inst: draw(BYID.get(id)), phase: 'run', acc: 0, since: now(), d: 0, g: -1 };
  dayPaint(); dayTicker();
}
function dayReveal() {
  const D = DAILY; if (D?.phase !== 'run') return;
  D.acc = dayElapsed(); D.since = 0; D.d = Math.round(D.acc / 100) * 100; D.phase = 'shown';
  sfx('click', 2);
  clearInterval(dayTick);
  dayPaint(true);
}
function dayGrade(g) {
  const D = DAILY; if (D?.phase !== 'shown') return;
  const it = BYID.get(D.id), C = stats(), o = C.st.get(it.id), t = now();
  const record = g === 2 && o?.best && D.d < o.best, nBefore = C.days.get(ST.dayKey(t))?.n || 0;
  D.g = g; D.phase = 'done';
  store.saveSession({ id: store.rid(), m: 'single', lb: DAY_LABEL, t0: t - D.d, t1: t, dev: S.dev, a: [{ i: it.id, t, d: D.d, g }] });
  cheer(it, D.d, record, nBefore);
  dayPaint(true);
}
function dayPaint(fx = false) {
  const el = $('#daily'); if (!el) return;
  view.classList.remove('anim');   // the new card must not replay the page's entrance
  el.outerHTML = dailyHTML(fx);
  fitMath($('#daily'));
}
function dailyHTML(fx = false) {
  const D = daily(), it = BYID.get(D.id), tgt = targetMs(it);
  let body;
  if (D.phase === 'idle') {
    body = `<h3 class="fam">${rich(it.t)}</h3>
      <p class="small muted">Un seul calcul, aux nombres tirés à l’instant. Le chrono part quand tu affiches l’énoncé ; le résultat compte dans ton objectif et ta série.</p>
      <div class="row"><button class="btn primary big" data-act="day-start">${ic('i-play')}Voir l’énoncé</button><span class="small muted">objectif ${fmt(tgt)}</span></div>`;
  } else if (D.phase === 'done') {
    const R = [['i-x', 'Raté', 'Il reviendra vite dans tes révisions.'], ['i-wave', 'Hésitant', 'Juste mais laborieux : il reviendra bientôt.'],
      ['i-check', 'Réussi', D.d <= tgt ? `Dans l’objectif de ${fmt(tgt)}.` : `Au-delà de l’objectif de ${fmt(tgt)} : la vitesse viendra.`]][D.g];
    body = `<h3 class="fam">${rich(it.t)}</h3>
      <div class="day-done g${D.g}${fx ? ' fx' : ''}"><span class="badge">${ic(R[0])}</span><div><b>${R[1]} · ${fmt(D.d)}</b><span>${R[2]}</span></div></div>
      <div class="row"><button class="btn primary" data-act="day-next">${ic('i-redo')}Un autre calcul</button>
        <button class="btn" data-act="practice" data-id="${it.id}">5 tirages de cette famille</button></div>`;
  } else {
    const v = D.inst, k = consigneOf(it), shown = D.phase === 'shown';
    const speed = shown ? (D.d <= tgt ? ` · ${fmt(D.d)}, dans l'objectif` : ` · ${fmt(D.d)} (objectif ${fmt(tgt)})`) : '';
    body = `${k ? `<p class="consigne">${rich(k)}</p>` : ''}<div class="math">${rich(v.q)}</div>
      ${shown ? `${answerHTML(v, speed)}
        <div class="grades${fx ? ' in' : ''}">
          <button class="grade g0" data-act="day-grade" data-g="0">Raté<small>à revoir vite <span class="kbd">1</span></small></button>
          <button class="grade g1" data-act="day-grade" data-g="1">Hésitant<small>juste mais laborieux <span class="kbd">2</span></small></button>
          <button class="grade g2" data-act="day-grade" data-g="2">Réussi<small>net et rapide <span class="kbd">3</span></small></button></div>`
    : `<div class="day-run"><button class="btn primary big" data-act="day-reveal">Afficher la réponse <span class="kbd">Espace</span></button><span class="s-clock" id="dayClk">${clock(dayElapsed())}</span></div>`}`;
  }
  return `<article class="qcard daily ch" id="daily" ${hueStyle(it.c)} aria-label="${DAY_LABEL}">
    <div class="qband"><div class="t"><i>${it.id}</i><span>${D.id === D.main ? DAY_LABEL : 'Calcul en plus'} · ${esc(CH[it.c].title)}</span></div>${stars(it.l)}</div>
    <div class="qbody">${body}</div></article>`;
}
const tipHTML = (tip, tag = 'h4') => `<div class="tip"><${tag}>${rich(tip.t)}</${tag}><p>${rich(tip.x)}</p>${tip.e ? `<div class="tip-ex"><span>Exemple</span><div>${rich(tip.e)}</div></div>` : ''}</div>`;
// The day's tip comes from the chapter of the day's calculation.
function tipOfDay() {
  const D = daily(), c = BYID.get(D.main).c, list = TIPS[c] || TIPS[0];
  return `<article class="card tipday ch" ${hueStyle(c)}>
    <p class="eyebrow">${ic('i-bulb')}Conseil du jour<span>${esc(CH[c].title)}</span></p>
    ${tipHTML(list[hash(D.day + '#') % list.length], 'h3')}
    <a class="btn" href="#conseils" data-act="tips-ch" data-c="${c}">Les ${list.length} conseils du chapitre${ic('i-chev')}</a></article>`;
}
// Monday to Sunday of the current week: one bar a day, against the daily goal.
function weekStrip(C, t, goal) {
  const d0 = new Date(ST.startOfWeek(t)), todayK = ST.dayKey(t);
  const days = Array.from({ length: 7 }, (_, k) => {
    const d = new Date(d0); d.setDate(d0.getDate() + k);
    const key = ST.dayKey(d.getTime()), v = C.days.get(key);
    return { d, key, n: v?.n || 0, ms: v?.ms || 0, future: d.getTime() > t };
  });
  const max = Math.max(goal, ...days.map(x => x.n));
  const total = days.reduce((s, x) => s + x.n, 0), ms = days.reduce((s, x) => s + x.ms, 0), active = days.filter(x => x.n).length;
  return `<div class="week">
    <div class="week-h"><h3>Cette semaine</h3><span>${total ? `${plural(total, 'calcul', 'calculs')} · ${fmt(ms)} · ${active} jour${active > 1 ? 's' : ''} sur 7` : 'Pas encore de calcul'}</span></div>
    <div class="week-bars" style="--g:${(goal / max).toFixed(3)}"><i class="goal" data-l="${goal}" title="Objectif : ${goal} calculs par jour"></i>${days.map((x, k) => {
      const tip = `${shortFmt.format(x.d)} : ${x.n ? plural(x.n, 'calcul', 'calculs') + ', ' + fmt(x.ms) + (x.n >= goal ? ', objectif atteint' : '') : x.future ? 'à venir' : 'aucun calcul'}`;
      return `<button class="wd${x.n ? '' : ' zero'}${x.n >= goal ? ' hit' : ''}${x.future ? ' future' : ''}${x.key === todayK ? ' now' : ''}" style="--k:${(x.n / max).toFixed(3)};--i:${k}" data-act="heat" data-tip="${esc(tip)}" aria-label="${esc(tip)}"><span class="n">${x.n || ''}</span><b></b><span class="d">${'LMMJVSD'[k]}</span></button>`;
    }).join('')}</div></div>`;
}
// One sentence about what is going on right now, the most useful first; nothing on a first visit.
function homeLine(C, t, today, goal, strk, nDue) {
  if (!C.att.length) return null;
  const gap = Math.round((ST.startOfDay(t) - ST.startOfDay(C.att[C.att.length - 1].t)) / ST.DAY);
  if (gap >= 3) return ['i-wave', `De retour après ${gap} jours. ${nDue ? plural(nDue, 'révision t’attend', 'révisions t’attendent') + ' : la session recommandée les reprend en douceur.' : 'Le calcul du jour suffit pour relancer la machine.'}`];
  if (!today.n && strk >= 2) return ['i-flame', `${strk} jours de suite. Un calcul aujourd’hui, même celui du jour, et la série continue.`];
  for (let k = C.att.length - 1; k >= 0 && C.att[k].t > t - 2 * ST.DAY; k--) {   // a record beaten in the last two days
    const a = C.att[k], it = BYID.get(a.i);
    if (!it || a.g !== 2) continue;
    const before = C.st.get(a.i).h.filter(b => b.t < a.t && b.g === 2);
    if (!before.length || before.some(b => b.d <= a.d)) continue;
    const ago = Math.round((ST.startOfDay(t) - ST.startOfDay(a.t)) / ST.DAY);
    return ['i-star', `Record battu ${['aujourd’hui', 'hier', 'avant-hier'][ago] || 'récemment'} sur ${a.i} (${CH[it.c].title}) : ${fmt(a.d)}.`];
  }
  if (today.n >= goal) return ['i-check', `Objectif du jour atteint : ${today.n} calculs, ${pct(today.g[2] / today.n)} réussis${strk >= 2 ? `, ${strk}ᵉ jour de suite` : ''}.`];
  if (!today.n && nDue) return ['i-redo', `${plural(nDue, 'révision est arrivée', 'révisions sont arrivées')} à échéance : la session recommandée commence par ${nDue > 1 ? 'elles' : 'elle'}.`];
  const w0 = ST.startOfWeek(t), p0 = ST.startOfWeek(w0 - 3 * ST.DAY);   // this week against the last one, at the same point
  let nW = 0, nP = 0;
  for (let k = C.att.length - 1; k >= 0 && C.att[k].t >= p0; k--) { const at = C.att[k].t; if (at >= w0) nW++; else if (at - p0 <= t - w0) nP++; }
  if (nP > 0 && nW > nP) return ['i-chart', `Déjà ${nW} calculs cette semaine, contre ${nP} à ce stade la semaine dernière.`];
  const best = [...chRates(C, t, 30)].filter(([, r]) => r.n >= 8 && r.ok / r.n >= .8).sort((a, b) => b[1].ok / b[1].n - a[1].ok / a[1].n || b[1].n - a[1].n)[0];
  if (best) return ['i-star', `Ton chapitre le plus solide en ce moment : ${CH[best[0]].title}, ${pct(best[1].ok / best[1].n)} de réussite sur 30 jours.`];
  return null;
}
// attempts and successes per chapter over the last days
function chRates(C, t, days) {
  const m = new Map();
  for (let k = C.att.length - 1; k >= 0 && C.att[k].t > t - days * ST.DAY; k--) {
    const a = C.att[k], c = BYID.get(a.i)?.c;
    if (!c) continue;
    let r = m.get(c);
    if (!r) m.set(c, r = { n: 0, ok: 0 });
    r.n++; if (a.g === 2) r.ok++;
  }
  return m;
}

function viewHome() {
  const C = stats(), t = now(), prog = progItems();
  const today = C.days.get(ST.dayKey(t)) || { n: 0, g: [0, 0, 0], ms: 0 };
  const goal = pref('goal', 20);
  const strk = ST.streak(C, t);
  const week = ST.agg(C.att.filter(a => a.t > t - 7 * ST.DAY));
  const nMaster = ITEMS.filter(it => C.st.get(it.id)?.status === 'master').length;
  const nSeen = C.st.size, nDue = prog.filter(it => ST.isDue(C, it.id, t)).length;
  const N = 15;
  RECO = ST.recommend(C, prog.length ? prog : ITEMS, N);
  PROPS = proposals();
  const h = new Date().getHours();
  const first = !C.att.length;
  const line = homeLine(C, t, today, goal, strk, nDue);
  const standaloneHint = store.canGist() && !matchMedia('(display-mode: standalone)').matches && /iPad|iPhone|Macintosh/.test(navigator.userAgent) && 'ontouchend' in document;
  return `
  <header class="hello"><div><h1>${h < 5 || h >= 18 ? 'Bonsoir' : 'Bonjour'}</h1><p>${esc(dateFmt.format(t))} · ${first ? `${NEX} calculs et ${NFAM} familles générées à l’infini t’attendent` : `${nSeen} / ${ITEMS.length} déjà travaillés`}</p>
      ${line ? `<p class="hello-msg ${line[0]}">${ic(line[0])}<span>${esc(line[1])}</span></p>` : ''}</div>
    <div class="today"><span class="pill fire${strk ? ' on' : ''}">${ic('i-flame')}${strk ? plural(strk, 'jour', 'jours') + ' de suite' : 'Lance ta série'}</span>
    <span class="pill">${ic('i-clock')}${fmt(today.ms)} aujourd'hui</span></div></header>
  ${standaloneHint ? `<p class="note" style="margin-bottom:16px">Pour l'installer : bouton <b>Partager</b> de Safari, puis <b>Sur l'écran d'accueil</b>.</p>` : ''}
  <section class="hero">
    <div class="reco">
      <div class="stack" style="gap:8px"><h2>${first ? 'Première session' : 'Session recommandée'}</h2>
        <p>${first ? 'Quinze calculs pour faire connaissance, en commençant par les plus accessibles. Note-toi honnêtement : l’app s’adapte.' : 'Calculée d’après tes erreurs, tes temps et le calendrier de révision.'}</p></div>
      <div class="deck" aria-hidden="true">${RECO.items.map((it, k) => `<i class="ch" style="--h:${HUES[it.c]};--i:${k}" title="${it.id}"></i>`).join('')}</div>
      <div class="mix"><span><b>${RECO.nDue}</b>révisions</span><span><b>${RECO.nKo}</b>à retravailler</span><span><b>${RECO.nNew}</b>nouveaux</span><span><b>${RECO.items.length}</b>au total</span></div>
      ${backlogNote(RECO)}
      <div class="row"><button class="btn primary big" data-act="go-reco">${ic('i-play')}Commencer</button><a class="btn ghost" style="color:#dfe3ff" href="#entrainer">Personnaliser</a></div>
    </div>
    ${dailyHTML()}
    <div class="card ring-card">
      <div class="ring-row"><div class="ring">${ringSVG(today.n, goal, today.n >= goal ? 'var(--ok)' : 'var(--accent)')}<div class="lab"><b class="num" data-n="${today.n}">${today.n}</b><span>sur ${goal}</span></div></div>
        <div><h3>Objectif du jour</h3><p class="small muted">${today.n >= goal ? 'Atteint. Bravo !' : today.n ? `Encore ${plural(goal - today.n, 'calcul', 'calculs')} pour l’atteindre.` : `${goal} calculs, réglable dans Réglages.`}</p></div></div>
      ${weekStrip(C, t, goal)}
      <div class="kpis">
        <div class="kpi"><b>${week.n ? pct(week.rate) : '—'}</b><span>réussite (7 jours)</span></div>
        <div class="kpi"><b>${week.n ? fmt(week.avg) : '—'}</b><span>par calcul (7 jours)</span></div>
        <div class="kpi"><b data-n="${nMaster}">${nMaster}</b><span>calculs maîtrisés</span></div>
        <div class="kpi"><b data-n="${nDue}">${nDue}</b><span>révisions dues</span></div>
      </div>
    </div>
    ${tipOfDay()}
  </section>
  <div class="section-h"><h2>Propositions</h2><p>D'après tes résultats et ton programme</p></div>
  <div class="props">${PROPS.map((p, k) => `<button class="prop ch" ${`style="--h:${p.h}"`} data-act="prop" data-k="${k}"><span class="ico">${ic(p.ico)}</span><b>${esc(p.title)}</b><span>${esc(p.text)}</span></button>`).join('')}</div>
  <div class="section-h"><h2>Carte de maîtrise</h2><p>${nMaster} maîtrisés · ${nSeen - nMaster} en cours · touche une case pour ouvrir le calcul</p></div>
  <div class="card raise">${mosaic(C, t)}
    <div class="legend">${ST.STATUS_ORDER.map(k => `<span><i style="background:var(--st-${k})"></i>${ST.STATUS[k].label}</span>`).join('')}<span><i style="box-shadow:inset 0 0 0 2px var(--ink);background:var(--st-ok)"></i>Révision due</span>
      <span class="shapes"><i></i>livre<i class="bon"></i>bonus<i class="fam"></i>famille générée</span></div>
  </div>`;
}
function backlogNote(r) {
  const waiting = r.backlog - r.nDue - r.nKo;
  if (waiting <= 0) return '';
  const n = plural(r.backlog, 'révision', 'révisions');
  return `<p class="backlog">${r.nNew || !r.freshLeft
    ? `${n} en attente : voici les plus urgentes.`
    : `Pas de nouveaux calculs pour l’instant : on rattrape d’abord tes ${n} en attente.`}</p>`;
}
function mosaic(C, t) {
  return `<div class="mosaic">${DATA.chapters.map(c => `<div class="mrow ch" ${hueStyle(c.n)}>
    <a class="name" href="#catalogue" data-act="open-ch" data-c="${c.n}">${chBadge(c.n)}${esc(c.title)}</a>
    <div class="tiles">${ITEMS.filter(it => it.c === c.n).map(it => {
      const o = C.st.get(it.id); const s = o?.status || 'new';
      return `<button class="tile ${s}${o && o.due <= t ? ' due' : ''}${it.g ? ' fam' : it.b ? ' bon' : ''}" data-act="item" data-id="${it.id}" aria-label="${it.id}, ${ST.STATUS[s].label}" title="${it.id} · ${ST.STATUS[s].label}"></button>`;
    }).join('')}</div></div>`).join('')}</div>`;
}

// builder
function viewTrain() {
  if (!B) B = { ...defCfg(), ...structuredClone(pref('builder', {})) };
  const C = stats();
  const chChip = c => {
    const st = B.inc.includes(c.n) ? 'inc' : B.exc.includes(c.n) ? 'exc' : '';
    return `<button class="chip ch ${st}${chHidden(c.n) ? ' na' : ''}" ${hueStyle(c.n)} data-act="b-ch" data-c="${c.n}" aria-label="${esc(c.title)}${st === 'inc' ? ', inclus' : st === 'exc' ? ', exclu' : ''}">
      <span class="sw"></span>${c.n}. ${esc(c.title)}<span class="mark">${st === 'inc' ? '✓' : st === 'exc' ? '✕' : ''}</span></button>`;
  };
  const withSubs = DATA.chapters.filter(c => c.subs.length);
  const srcN = k => ITEMS.filter(it => srcOf(it) === k).length;
  const counts = n => B.mode === 'sprint' ? '' : `<div class="seg" role="group" aria-label="Nombre de calculs">${[10, 15, 20, 30, 50, 0].map(v => `<button data-act="b-n" data-v="${v}" aria-pressed="${B.n === v}">${v || (B.mode === 'gen' ? '1 par famille' : 'Tous')}</button>`).join('')}</div>`;
  return `
  <header class="hello"><div><h1>S'entraîner</h1><p>Choisis un mode, puis affine les chapitres, les types de calcul et les niveaux.</p></div></header>
  <div class="modes">${Object.entries(MODES).map(([k, m]) => `<button class="mode ch" style="--h:${m.h}" data-act="b-mode" data-m="${k}" aria-pressed="${B.mode === k}">
    <span class="ico">${ic(m.ico)}</span><b>${m.name}</b><span class="d">${m.text}</span></button>`).join('')}</div>
  <p class="mode-desc">${MODES[B.mode].text}</p>
  <div class="section-h"><h2>Filtres</h2><button class="btn ghost" data-act="b-reset">Tout réinitialiser</button></div>
  <div class="card filters">
    <div><h3>Chapitres <small>1 toucher = seulement ceux-là · 2 = exclu · 3 = neutre</small></h3>
      <div class="chips" style="margin-bottom:12px">${GROUPS.map((g, k) => `<button class="chip" data-act="b-group" data-k="${k}" aria-pressed="${B.inc.length && g.ch.every(c => B.inc.includes(c)) && B.inc.length === g.ch.length}">${esc(g.name)}</button>`).join('')}
        <button class="chip" data-act="b-all" aria-pressed="${!B.inc.length && !B.exc.length}">Tout le programme</button></div>
      <div class="chips">${DATA.chapters.map(chChip).join('')}</div></div>
    <div><h3>Types de calcul <small>sous-parties : n'en cocher aucune = tout le chapitre</small></h3>
      <div class="subs">${withSubs.map(c => `<details ${c.subs.some(s => B.subs.includes(c.n + '|' + s)) ? 'open' : ''}><summary class="ch" ${hueStyle(c.n)}><span class="chip ch" ${hueStyle(c.n)} style="min-height:28px;padding:2px 10px"><span class="sw"></span>${c.n}</span>${esc(c.title)}</summary>
        <div class="chips">${c.subs.map(s => `<button class="chip" data-act="b-sub" data-k="${esc(c.n + '|' + s)}" aria-pressed="${B.subs.includes(c.n + '|' + s)}">${rich(s)}</button>`).join('')}</div></details>`).join('')}</div></div>
    <div><h3>Source <small>le livre, des bonus dans le même style, des calculs générés à l’infini</small></h3>
      ${B.mode === 'gen' ? '<p class="muted small">Imposé par le mode « Infini » : uniquement les familles générées.</p>' : `<div class="chips">${SRC_KEYS.map(k => `<button class="chip" data-act="b-src" data-k="${k}" aria-pressed="${B.src.includes(k)}">${k === 'gen' ? ic('i-inf') : ''}${SRC[k]}<small>${srcN(k)}${k === 'gen' ? ' familles' : ''}</small></button>`).join('')}</div>`}</div>
    <div class="grid g2">
      <div><h3>Niveaux</h3><div class="chips">${[1, 2, 3].map(l => `<button class="chip" data-act="b-lv" data-l="${l}" aria-pressed="${B.lv.includes(l)}">${stars(l)}${['intermédiaire', 'difficile', 'très difficile'][l - 1]}</button>`).join('')}</div></div>
      <div><h3>Calculs</h3>${B.mode === 'review' || B.mode === 'fav' ? `<p class="muted small">Imposé par le mode « ${MODES[B.mode].name} ».</p>` : `<div class="seg" role="group" aria-label="Statut">${[['all', 'Tous'], ['new', 'Nouveaux'], ['seen', 'Déjà vus'], ['review', 'À revoir'], ['due', 'Révisions dues']].map(([v, l]) => `<button data-act="b-st" data-v="${v}" aria-pressed="${B.st === v}">${l}</button>`).join('')}</div>`}</div>
      <div><h3>${B.mode === 'sprint' ? 'Durée' : B.mode === 'gen' ? 'Nombre de tirages' : 'Nombre de calculs'}</h3>${B.mode === 'sprint' ? `<div class="seg" role="group" aria-label="Durée">${[3, 5, 10, 15, 20].map(v => `<button data-act="b-dur" data-v="${v}" aria-pressed="${B.dur === v}">${v} min</button>`).join('')}</div>` : counts()}</div>
      <div><h3>Options</h3><label class="switch"><span>Ligne de notes sous le calcul<br><small class="muted">pour l'Apple Pencil, comme « au plus une ligne de notes »</small></span><input type="checkbox" data-act="b-scratch" ${pref('scratch', false) ? 'checked' : ''}></label></div>
    </div>
  </div>
  <div class="launch"><div><div class="cnt" id="bCount"></div><div class="small" id="bLabel" style="opacity:.75"></div></div>
    <button class="btn big" data-act="b-start">${ic('i-play')}Lancer</button></div>`;
}
function updateCount() {
  const el = $('#bCount'); if (!el) return;
  const n = poolFor(B).length;
  const take = B.mode === 'sprint' ? n : Math.min(n, B.n || n);
  if (B.mode === 'gen') {
    el.textContent = plural(n ? B.n || n : 0, 'tirage', 'tirages');
    $('#bLabel').textContent = n ? `parmi ${plural(n, 'famille', 'familles')} · ${cfgLabel(B)}` : 'Aucune famille ne correspond';
  } else {
    el.textContent = B.mode === 'sprint' ? `${plural(n, 'calcul', 'calculs')} · ${B.dur} min` : `${plural(take, 'calcul', 'calculs')}`;
    $('#bLabel').textContent = n ? `${n} correspondent · ${cfgLabel(B)}` : 'Aucun calcul ne correspond';
  }
  // the element is rebuilt at every change of the filters: compare with what it showed before
  if (LASTCOUNT && !view.classList.contains('anim')) {
    if (LASTCOUNT[0] !== el.textContent) el.classList.add('bump');
    else if (LASTCOUNT[1] !== n) $('#bLabel').classList.add('bump');
  }
  LASTCOUNT = [el.textContent, n];
}
let LASTCOUNT = null;

// progress
function viewProgress() {
  const C = stats(), t = now();
  if (!C.att.length) return `<header class="hello"><div><h1>Progrès</h1></div></header>
    <div class="card empty">${ic('i-chart')}<h2>Pas encore de données</h2><p>Fais une première session : ton temps, tes réussites et tes points faibles apparaîtront ici.</p><button class="btn primary" data-act="go-reco">Commencer</button></div>`;
  const all = ST.agg(C.att);
  const sessionsN = S.sessions.size, nMast = ITEMS.filter(it => C.st.get(it.id)?.status === 'master').length;
  const chRows = DATA.chapters.map(c => {
    const items = ITEMS.filter(it => it.c === c.n);
    const cnt = { master: 0, ok: 0, weak: 0, ko: 0, new: 0 };
    for (const it of items) cnt[ST.statusOf(C, it.id)]++;
    const A = ST.agg(C.att.filter(a => BYID.get(a.i)?.c === c.n));
    return { c, cnt, A, total: items.length };
  });
  const lv = [1, 2, 3].map(l => ({ l, A: ST.agg(C.att.filter(a => BYID.get(a.i)?.l === l)) }));
  const seenItems = [...C.st.entries()].map(([id, o]) => ({ id, o, it: BYID.get(id) })).filter(x => x.it && !trackOff(x.it));
  const weak = seenItems.filter(x => x.o.g[0] + x.o.g[1] > 0).sort((a, b) => ((b.o.g[0] + .5 * b.o.g[1]) / b.o.n - (a.o.g[0] + .5 * a.o.g[1]) / a.o.n) || b.o.n - a.o.n).slice(0, 6);
  const slow = seenItems.slice().sort((a, b) => b.o.avg / targetMs(b.it) - a.o.avg / targetMs(a.it)).filter(x => x.o.avg > targetMs(x.it)).slice(0, 6);
  const hist = [...S.sessions.values()].sort((a, b) => b.t0 - a.t0).slice(0, 12);
  const row3 = A => { const n = A.n || 1; return `<div class="bar3"><i style="width:${100 * A.g[2] / n}%;background:var(--ok)"></i><i style="width:${100 * A.g[1] / n}%;background:var(--mid)"></i><i style="width:${100 * A.g[0] / n}%;background:var(--ko)"></i></div>`; };
  const resRow = x => `<button class="res" data-act="item" data-id="${x.id}"><i style="background:var(--st-${x.o.status})"></i>
      <div class="q"><span class="id">${x.id} · ${esc(CH[x.it.c].title)} ${stars(x.it.l)}</span><div class="mini">${rich(lineOf(x.it))}</div></div>
      <span class="tm">${fmt(x.o.avg)}<small>${x.o.g[2]}/${x.o.n} réussis</small></span></button>`;
  return `
  <header class="hello"><div><h1>Progrès</h1><p>${plural(sessionsN, 'session', 'sessions')} · ${plural(all.n, 'calcul', 'calculs')} · série record : ${plural(ST.bestStreak(C), 'jour', 'jours')}</p></div></header>
  <div class="kpi-row">
    <div class="card kpi"><b data-n="${C.st.size}">${C.st.size}<small class="muted" style="font-size:16px"> / ${ITEMS.length}</small></b><span>calculs travaillés</span></div>
    <div class="card kpi"><b>${pct(all.rate)}</b><span>des calculs réussis</span></div>
    <div class="card kpi"><b>${fmt(all.avg)}</b><span>temps moyen par calcul</span></div>
    <div class="card kpi"><b>${fmt(all.ms)}</b><span>temps de réflexion total</span></div>
    <div class="card kpi"><b data-n="${nMast}">${nMast}</b><span>maîtrisés</span></div>
  </div>
  <div class="section-h"><h2>Activité</h2><p>18 dernières semaines</p></div>
  <div class="card">${heatmap(C, t)}</div>
  <div class="grid g2" style="margin-top:14px">
    <div class="card"><h3>Réussite par semaine</h3><p class="small muted">part des calculs notés « réussi »</p><div class="fig" id="figRate"></div></div>
    <div class="card"><h3>Temps moyen par calcul</h3><p class="small muted">par semaine, en secondes</p><div class="fig" id="figTime"></div></div>
  </div>
  <div class="section-h"><h2>Par chapitre</h2><p>état de maîtrise · réussite · temps moyen</p></div>
  <div class="card raise"><div class="chrows">${chRows.map(r => `<button class="chrow ch" ${hueStyle(r.c.n)} data-act="open-ch" data-c="${r.c.n}">
      <span class="nm">${chBadge(r.c.n)}${esc(r.c.title)}</span>
      <span class="stackbar" title="${ST.STATUS_ORDER.map(k => r.cnt[k] + ' ' + ST.STATUS[k].label.toLowerCase()).join(', ')}">${ST.STATUS_ORDER.map(k => r.cnt[k] ? `<i class="${k}" style="flex:${r.cnt[k]}"></i>` : '').join('')}</span>
      <span class="v">${r.A.n ? pct(r.A.rate) : '—'}<small>${r.A.n} essais</small></span>
      <span class="v">${r.A.n ? fmt(r.A.avg) : '—'}<small>${r.cnt.master + r.cnt.ok}/${r.total} acquis</small></span></button>`).join('')}</div>
    <div class="legend">${ST.STATUS_ORDER.map(k => `<span><i style="background:var(--st-${k})"></i>${ST.STATUS[k].label}</span>`).join('')}</div></div>
  <div class="grid g2" style="margin-top:14px">
    <div class="card"><h3 style="margin-bottom:8px">Par niveau</h3>${lv.map(x => `<div class="lvrow">${stars(x.l)}<div><div class="meter"><b style="width:${100 * x.A.rate}%;background:var(--l${x.l})"></b></div><span class="tiny muted">${x.A.n ? `${pct(x.A.rate)} réussis sur ${x.A.n}` : 'pas encore travaillé'}</span></div><span class="v num" style="text-align:right">${x.A.n ? fmt(x.A.avg) : '—'}<br><span class="tiny muted">cible ${fmt(targets()[x.l] * 1000)}</span></span></div>`).join('')}</div>
    <div class="card"><h3 style="margin-bottom:10px">Dernières sessions</h3><div class="hist">${hist.map(s => { const A = ST.agg(s.a); return `<div class="h"><div><b class="small">${esc(s.lb || LABEL[s.m] || 'Session')}</b><div class="tiny muted">${esc(shortFmt.format(s.t0))} à ${timeFmt.format(s.t0)} · ${plural(A.n, 'calcul', 'calculs')}</div>${row3(A)}</div><span class="num">${A.n ? pct(A.rate) : '—'}<br><span class="tiny muted">${fmt(A.ms)}</span></span></div>`; }).join('')}</div></div>
  </div>
  <div class="grid g2" style="margin-top:14px">
    <div><div class="section-h" style="margin-top:12px"><h2>Points faibles</h2><button class="btn ghost" data-act="weak-go" data-ids="${weak.map(x => x.id).join(',')}" ${weak.length ? '' : 'disabled'}>Les travailler</button></div><div class="reslist">${weak.map(resRow).join('') || '<p class="muted">Aucune erreur pour l’instant.</p>'}</div></div>
    <div><div class="section-h" style="margin-top:12px"><h2>Les plus lents</h2><button class="btn ghost" data-act="weak-go" data-ids="${slow.map(x => x.id).join(',')}" ${slow.length ? '' : 'disabled'}>Les travailler</button></div><div class="reslist">${slow.map(resRow).join('') || '<p class="muted">Tout est dans tes temps cibles.</p>'}</div></div>
  </div>`;
}
function heatmap(C, t) {
  const weeks = 18;
  const d0 = new Date(ST.startOfDay(t)); const wd = (d0.getDay() + 6) % 7;
  const start = new Date(d0); start.setDate(start.getDate() - wd - (weeks - 1) * 7);
  const cells = [];
  for (let k = 0; k < weeks * 7; k++) {
    const d = new Date(start); d.setDate(start.getDate() + k);
    if (d.getTime() > t) { cells.push('<i class="f"></i>'); continue; }
    const wave = `style="--k:${Math.floor(k / 7) + (k % 7) * 0.5}"`;   // enters column after column
    const v = C.days.get(ST.dayKey(d.getTime()));
    const n = v?.n || 0, lev = n === 0 ? 0 : n < 5 ? 1 : n < 15 ? 2 : n < 30 ? 3 : 4;
    cells.push(`<i ${wave} data-v="${lev}" data-act="heat" data-tip="${esc(shortFmt.format(d))} : ${n ? plural(n, 'calcul', 'calculs') + ', ' + fmt(v.ms) : 'aucun calcul'}" title="${esc(shortFmt.format(d))} : ${n} calculs"></i>`);
  }
  // a month's name above the first week that starts in it; none on the first column if a name follows within 2 weeks
  const monthFmt = new Intl.DateTimeFormat('fr-FR', { month: 'short' });
  const months = [];
  for (let w = 0; w < weeks; w++) {
    const d = new Date(start); d.setDate(start.getDate() + 7 * w);
    const p = new Date(d); p.setDate(d.getDate() - 7);
    if (w === 0 ? d.getDate() <= 14 : p.getMonth() !== d.getMonth()) months.push(`<span style="grid-column:${w + 1}">${esc(monthFmt.format(d))}</span>`);
  }
  return `<div class="heatwrap">
    <div class="hm-months" aria-hidden="true">${months.join('')}</div>
    <div class="hm-days" aria-hidden="true">${['L', 'M', 'M', 'J', 'V', 'S', 'D'].map(d => `<span>${d}</span>`).join('')}</div>
    <div class="heat" role="img" aria-label="Calculs faits par jour sur 18 semaines">${cells.join('')}</div></div>
    <div class="legend"><span>moins</span>${[0, 1, 2, 3, 4].map(v => `<span><i style="background:${['var(--heat-0)', '#b6d5f8', '#6aabf1', '#257de0', '#0f4a96'][v]}"></i></span>`).join('')}<span>plus</span></div>`;
}
const charts = [];
function lineChart(el, pts, { fmtY, yMax, ticks }) {
  let first = view.classList.contains('anim');   // the line draws itself once, not at every resize
  const draw = () => {
    const W = el.clientWidth, H = el.clientHeight;
    if (!W) return;
    const m = { l: 40, r: 12, t: 12, b: 26 };
    const iw = W - m.l - m.r, ih = H - m.t - m.b;
    const x = i => m.l + (pts.length < 2 ? iw / 2 : iw * i / (pts.length - 1));
    const y = v => m.t + ih * (1 - v / yMax);
    const grid = ticks.map(v => `<g class="axis"><line x1="${m.l}" x2="${W - m.r}" y1="${y(v)}" y2="${y(v)}"/><text x="${m.l - 8}" y="${y(v) + 4}" text-anchor="end">${fmtY(v)}</text></g>`).join('');
    const every = pts.length <= 6 ? 1 : W < 520 ? 3 : 2;
    const xl = pts.map((p, i) => (i % every === (pts.length - 1) % every) ? `<g class="axis"><text x="${x(i)}" y="${H - 6}" text-anchor="middle">${esc(p.lab)}</text></g>` : '').join('');
    let path = '', seg = false;
    pts.forEach((p, i) => { if (p.v == null) { seg = false; return; } path += (seg ? 'L' : 'M') + x(i).toFixed(1) + ' ' + y(Math.min(p.v, yMax)).toFixed(1); seg = true; });
    const dots = pts.map((p, i) => p.v == null ? '' : `<circle cx="${x(i)}" cy="${y(Math.min(p.v, yMax))}" r="4.5" fill="var(--accent)" stroke="var(--panel)" stroke-width="2"/>`).join('');
    el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" class="${first ? 'draw' : ''}">${grid}${xl}<path d="${path}" pathLength="1" fill="none" stroke="var(--accent)" stroke-width="2.5" stroke-linejoin="round" stroke-linecap="round"/>${dots}
      <line id="xh" y1="${m.t}" y2="${m.t + ih}" stroke="var(--ink-3)" stroke-dasharray="3 3" visibility="hidden"/></svg><div class="tip" hidden></div>`;
    first = false;
    const svg = el.querySelector('svg'), tip = el.querySelector('.tip'), xh = el.querySelector('#xh');
    svg.addEventListener('pointermove', e => {
      const r = svg.getBoundingClientRect(); const px = e.clientX - r.left;
      let k = Math.round((px - m.l) / (iw / Math.max(1, pts.length - 1))); k = Math.max(0, Math.min(pts.length - 1, k));
      const p = pts[k];
      xh.setAttribute('x1', x(k)); xh.setAttribute('x2', x(k)); xh.setAttribute('visibility', 'visible');
      tip.hidden = false; tip.textContent = p.tip;
      tip.style.left = Math.max(60, Math.min(W - 60, x(k))) + 'px'; tip.style.top = (p.v == null ? m.t + ih / 2 : y(Math.min(p.v, yMax))) + 'px';
    });
    svg.addEventListener('pointerleave', () => { tip.hidden = true; xh.setAttribute('visibility', 'hidden'); });
  };
  const ro = new ResizeObserver(draw); ro.observe(el); charts.push(ro);
}
function mountCharts() {
  // from the first week of practice, at least 4 weeks so that one point is not a whole chart, at most 12
  const C = stats(), weeks = ST.weekly(C, Math.max(4, Math.min(12, ST.weeksActive(C))));
  const wl = w => new Intl.DateTimeFormat('fr-FR', { day: 'numeric', month: 'short' }).format(w.t);
  const fr = $('#figRate'), ft = $('#figTime');
  if (fr) lineChart(fr, weeks.map(w => ({ lab: wl(w), v: w.n ? 100 * w.ok / w.n : null, tip: w.n ? `Semaine du ${wl(w)} : ${pct(w.ok / w.n)} réussis (${w.n})` : `Semaine du ${wl(w)} : aucun calcul` })), { yMax: 100, ticks: [0, 25, 50, 75, 100], fmtY: v => v + '%' });
  if (ft) {
    const vals = weeks.map(w => w.n ? w.ms / w.n / 1000 : null);
    const mx = Math.max(30, ...vals.filter(v => v != null));
    const step = mx > 240 ? 120 : mx > 120 ? 60 : mx > 60 ? 30 : 15;
    const top = Math.ceil(mx / step) * step;
    const ticks = []; for (let v = 0; v <= top; v += step) ticks.push(v);
    lineChart(ft, weeks.map((w, i) => ({ lab: wl(w), v: vals[i], tip: w.n ? `Semaine du ${wl(w)} : ${fmt(w.ms / w.n)} par calcul` : `Semaine du ${wl(w)} : aucun calcul` })), { yMax: top, ticks, fmtY: v => v + 's' });
  }
}

// catalogue
function viewCatalogue() {
  const C = stats();
  const f = [['all', 'Tous'], ['ko', 'À revoir'], ['weak', 'Fragiles'], ['new', 'Nouveaux'], ['master', 'Maîtrisés'], ['fav', 'Favoris']];
  return `<header class="hello"><div><h1>Catalogue</h1><p>${NEX - NBON} calculs du livre, ${NBON} bonus dans le même style et ${NFAM} familles générées à l’infini, avec ton historique. Touche une ligne pour voir la réponse.</p></div></header>
  <div class="seg" role="group" aria-label="Filtrer" style="margin-bottom:16px">${f.map(([v, l]) => `<button data-act="cat-f" data-v="${v}" aria-pressed="${catFilter === v}">${l}</button>`).join('')}</div>
  <div class="stack cat-list" style="gap:12px">${DATA.chapters.map(c => {
    const items = catItems(c.n, C);
    const acq = ITEMS.filter(it => it.c === c.n && ['ok', 'master'].includes(ST.statusOf(C, it.id))).length;
    return `<details class="cat-ch ch" ${hueStyle(c.n)} data-c="${c.n}" ${openCh.has(c.n) ? 'open' : ''}>
      <summary><span class="n">${c.n}</span><div><h3>${esc(c.title)}</h3><p>${catFilter === 'all' ? SRC_KEYS.map(k => [k, items.filter(it => srcOf(it) === k).length]).filter(x => x[1]).map(([k, n]) => (k === 'book' ? plural(n, 'calcul', 'calculs') : k === 'bonus' ? n + ' bonus' : plural(n, 'famille', 'familles'))).join(' + ') : plural(items.length, 'ligne', 'lignes') + ' (filtrées)'} · ${acq} acquis</p></div>${ic('i-chev')}</summary>
      <div class="cat-items" data-c="${c.n}">${openCh.has(c.n) ? catList(c.n, C) : ''}</div></details>`;
  }).join('')}</div>`;
}
function catItems(c, C) {
  return ITEMS.filter(it => it.c === c && (catFilter === 'all' || (catFilter === 'fav' ? isFav(it.id) : ST.statusOf(C, it.id) === catFilter)));
}
const GRP = { book: 'Livre', bonus: 'Bonus · dans le style du livre', gen: 'Générés à l’infini · une ligne par type de calcul' };
function catList(c, C) {
  const items = catItems(c, C);
  if (!items.length) return '<p class="muted small" style="padding:8px">Aucun calcul dans ce filtre.</p>';
  let sub = null, grp = null;
  const tips = TIPS[c] ? `<a class="tips-link" href="#conseils" data-act="tips-ch" data-c="${c}">${ic('i-bulb')}<span>${TIPS[c].length} conseils pour aller plus vite sur ce chapitre</span>${ic('i-chev')}</a>` : '';
  return tips + items.map(it => {
    const o = C.st.get(it.id), s = o?.status || 'new', g = srcOf(it);
    let head = '';
    if (g !== grp) { head = `<div class="cat-grp">${g === 'gen' ? ic('i-inf') : ''}${GRP[g]}</div>`; grp = g; sub = null; }
    if (it.s && it.s !== sub) head += `<div class="cat-sub">${rich(it.s)}</div>`;
    sub = it.s;
    return `${head}<button class="item${trackOff(it) ? ' na' : ''}" data-act="item" data-id="${it.id}"><span class="id">${it.id}${stars(it.l)}</span>
      <span class="q">${rich(lineOf(it))}</span>
      <span class="st">${isFav(it.id) ? ic('i-heart-f', 'fav-on') : ''}${o ? `${o.g[2]}/${o.n} · ${fmt(o.avg)}` : ''}<i class="${s}" title="${ST.STATUS[s].label}"></i></span></button>`;
  }).join('');
}

// tips
function viewTips() {
  const R = chRates(stats(), now(), 60);
  const weak = [...R].filter(([c, r]) => TIPS[c] && r.n >= 6 && r.ok / r.n < .75).sort((a, b) => a[1].ok / a[1].n - b[1].ok / b[1].n).slice(0, 4);
  return `<header class="hello"><div><h1>Conseils</h1><p>${NTIPS} réflexes pour calculer plus vite et plus sûrement : une méthode générale, puis les techniques de chaque chapitre, avec des exemples vérifiés.</p></div></header>
  <div class="section-h"><h2>Méthode générale</h2><p>Valable pour tous les chapitres</p></div>
  <div class="tipgrid">${TIPS[0].map(tp => tipHTML(tp, 'h3')).join('')}</div>
  ${weak.length ? `<div class="section-h"><h2>Pour toi en ce moment</h2><p>Les chapitres où ta réussite est sous 75 % depuis deux mois</p></div>
    <div class="chips">${weak.map(([c, r]) => `<button class="chip ch inc" ${hueStyle(c)} data-act="tips-ch" data-c="${c}"><span class="sw"></span>${c}. ${esc(CH[c].title)}<small>${pct(r.ok / r.n)}</small></button>`).join('')}</div>` : ''}
  ${GROUPS.map(g => {
    const chs = g.ch.filter(c => CH[c] && TIPS[c]);
    return `<div class="section-h"><h2>${esc(g.name)}</h2><p>${chs.reduce((n, c) => n + TIPS[c].length, 0)} conseils</p></div>
    <div class="stack tip-list" style="gap:12px">${chs.map(c => {
      const r = R.get(c);
      return `<details class="cat-ch tip-ch ch" ${hueStyle(c)} data-c="${c}" ${openTip.has(c) ? 'open' : ''}>
        <summary><span class="n">${c}</span><div><h3>${esc(CH[c].title)}</h3><p>${TIPS[c].length} conseils${r && r.n >= 6 ? ` · ${pct(r.ok / r.n)} de réussite sur 60 jours` : ''}</p></div>${ic('i-chev')}</summary>
        <div class="tip-body">${openTip.has(c) ? tipList(c) : ''}</div></details>`;
    }).join('')}</div>`;
  }).join('')}`;
}
function tipList(c) {
  return `<div class="tips">${TIPS[c].map(tp => tipHTML(tp)).join('')}</div>
    <div class="row">${chHidden(c) ? '<span class="small muted">Chapitre de l’autre filière, écarté par le réglage «&nbsp;Ma&nbsp;filière&nbsp;».</span>'
      : `<button class="btn primary" data-act="tip-go" data-c="${c}">${ic('i-play')}S’entraîner sur ce chapitre</button>`}
      <a class="btn" href="#catalogue" data-act="open-ch" data-c="${c}">${ic('i-book')}Voir les calculs</a></div>`;
}

// settings
function syncCard() {
  const st = sync.state;
  const dotc = st === 'ok' ? 'ok' : st === 'busy' ? 'busy' : st === 'err' || st === 'warn' ? 'err' : '';
  const status = `<p class="row small"><span class="dot ${dotc}"></span>${esc(syncText())}</p>`;
  if (sync.kind === 'claude') return `<h2>${ic('i-cloud')} Synchronisation</h2>${status}
    <p class="muted">Ta progression est enregistrée dans ton espace privé de cette app, lié à ton compte Claude. Ouvre la même page sur ton iPad, ton iPhone ou ton ordinateur, connecté au même compte : tout se retrouve automatiquement, même ce que tu as fait hors ligne.</p>
    <p class="tiny muted">Personne d'autre ne voit ces données, même si tu partages la page.</p>`;
  if (!store.canGist()) return `<h2>${ic('i-cloud')} Synchronisation</h2>${status}<p class="muted">Connecte-toi à Claude pour retrouver ta progression sur tous tes appareils. En attendant, elle reste enregistrée dans ce navigateur.</p>`;
  if (S.gist?.token) return `<h2>${ic('i-cloud')} Synchronisation GitHub</h2>${status}
    <p class="muted">Ta progression est copiée dans un gist privé de ton compte GitHub, relu à chaque ouverture et après chaque session.</p>
    <div class="row"><button class="btn primary" data-act="gist-sync">Synchroniser maintenant</button><button class="btn" data-act="gist-off">Déconnecter cet appareil</button></div>`;
  return `<h2>${ic('i-cloud')} Synchronisation entre appareils</h2>${status}
    <p class="muted">Pour suivre tes progrès sur iPad et iPhone, l'app range ta progression dans un <b>gist privé</b> de ton compte GitHub (gratuit). Une fois par appareil :</p>
    <ol class="small muted" style="margin:0;padding-left:20px;display:grid;gap:4px"><li>sur github.com : Settings → Developer settings → Personal access tokens → <b>Tokens (classic)</b> → Generate new token ;</li><li>coche uniquement le droit <b>gist</b>, choisis « No expiration » ;</li><li>colle le jeton ci-dessous, sur chaque appareil.</li></ol>
    <label class="field">Jeton GitHub (droit « gist » seulement)<input type="password" id="ghTok" autocomplete="off" placeholder="ghp_…"></label>
    <div class="row"><button class="btn primary" data-act="gist-on">Connecter</button></div>
    <p class="tiny muted">Le jeton reste sur cet appareil et ne sert qu'à lire et écrire ce gist.</p>`;
}
function syncText() {
  const st = sync.state;
  if (st === 'ok') return 'Synchronisé' + (sync.last ? ' à ' + timeFmt.format(sync.last) : '');
  if (st === 'busy') return sync.msg || 'Synchronisation…';
  if (sync.msg) return sync.msg;
  return S.localOk ? 'Enregistré sur cet appareil' : 'Stockage local indisponible';
}
const SND_LIST = [['tick', 'Dernières secondes d’un sprint', 1], ['timeup', 'Fin du sprint', 1], ['done', 'Fin de session', 1], ['great', 'Très bonne session', 1],
  ['goal', 'Objectif du jour atteint', 1], ['record', 'Record battu', 1], ['click', 'Réponse affichée', 2]];
function viewSettings() {
  const off = progOff(), tg = targets(), goal = pref('goal', 20), snd = sndLevel(), tr = track(), nOff = ITEMS.filter(it => trackOff(it, tr)).length;
  return `<header class="hello"><div><h1>Réglages</h1><p>Synchronisation, programme, objectifs et sauvegardes.</p></div></header>
  <div class="stack">
    <section class="card stack" id="syncCard" style="gap:12px">${syncCard()}</section>
    <section class="card stack" style="gap:12px"><h2>Mon programme</h2><p class="muted">Les chapitres désactivés ne sont plus proposés dans la session recommandée ni dans les propositions (utile si tu ne les as pas encore vus en cours).</p>
      <div class="chips">${DATA.chapters.map(c => `<button class="chip ch ${off.includes(c.n) ? '' : 'inc'}${chHidden(c.n) ? ' na' : ''}" ${hueStyle(c.n)} data-act="prog" data-c="${c.n}" aria-pressed="${!off.includes(c.n)}"><span class="sw"></span>${c.n}. ${esc(c.title)}</button>`).join('')}</div>
      ${tr !== 'all' && DATA.chapters.some(c => chHidden(c.n)) ? `<p class="small muted">Estompés : les chapitres de l’autre filière, déjà écartés par le réglage « Ma filière » ci-dessous.</p>` : ''}</section>
    <section class="card stack" style="gap:12px" id="trackCard"><h2>Filière et notations</h2>
      <p class="muted">Les chapitres 31 à 46 (algèbre linéaire, dénombrement, probabilités) suivent deux programmes : MPSI / MP et ECG mathématiques approfondies. Ce qui n’appartient qu’à l’un des deux le dit à la fin de son titre : (MP), (MPSI/MP) ou (ECG).</p>
      <div><h3 style="margin-bottom:8px">Ma filière</h3><div class="seg" role="group" aria-label="Filière">${Object.entries(TRACKS).map(([v, l]) => `<button data-act="track" data-v="${v}" aria-pressed="${tr === v}">${l}</button>`).join('')}</div>
        <p class="small muted" style="margin-top:8px">${tr === 'all' ? 'Tout est proposé, quelle que soit la filière.' : `${plural(nOff, 'type de calcul réservé', 'types de calcul réservés')} à l’autre filière ${nOff > 1 ? 'ne sont plus proposés' : 'n’est plus proposé'} dans les sessions ; ${nOff > 1 ? 'ils restent' : 'il reste'} dans le catalogue.`}</p></div>
      <div><h3 style="margin-bottom:8px">Notations</h3><div class="seg" role="group" aria-label="Notations">${Object.entries(NOTA).map(([v, o]) => `<button data-act="nota" data-v="${v}" aria-pressed="${nota() === v}">${o.name}</button>`).join('')}</div>
        <p class="small" style="margin-top:8px">On écrit ${rich('$X\\suit\\mathcal{B}(n,p)$')} pour une loi et ${rich('$\\tp{A}$')} pour une transposée.</p></div></section>
    <section class="card stack" style="gap:12px"><h2>Objectifs</h2>
      <div><h3 style="margin-bottom:8px">Calculs par jour</h3><div class="seg">${[10, 20, 30, 50, 80].map(v => `<button data-act="goal" data-v="${v}" aria-pressed="${goal === v}">${v}</button>`).join('')}</div></div>
      <div><h3 style="margin-bottom:8px">Temps cible par calcul</h3><p class="small muted" style="margin-bottom:10px">Sert à repérer les calculs trop lents dans le bilan et les statistiques.</p>
        <div class="grid g3">${[1, 2, 3].map(l => `<label class="field"><span>${stars(l)} en secondes</span><input type="number" min="5" max="900" step="5" inputmode="numeric" data-act="target" data-l="${l}" value="${tg[l]}"></label>`).join('')}</div></div></section>
    <section class="card stack" style="gap:12px"><h2>${ic('i-sound')} Sons</h2>
      <p class="muted">Quelques sons courts et discrets, fabriqués par l’app elle-même : fin d’un sprint, fin d’une session, objectif du jour atteint, record battu. « Complets » ajoute un clic à chaque réponse affichée.</p>
      <div><div class="seg" role="group" aria-label="Sons">${['Coupés', 'Discrets', 'Complets'].map((l, v) => `<button data-act="snd" data-v="${v}" aria-pressed="${snd === v}">${l}</button>`).join('')}</div></div>
      ${snd ? `<div><h3 style="margin-bottom:8px">Écouter</h3><div class="chips">${SND_LIST.filter(x => x[2] <= snd).map(([k, l]) => `<button class="chip" data-act="snd-play" data-s="${k}">${ic('i-sound')}${l}</button>`).join('')}</div></div>` : ''}
      <p class="tiny muted">Le volume est celui de l’appareil. Sur iPhone et iPad, le mode silencieux coupe ces sons.</p></section>
    <section class="card stack" style="gap:12px"><h2>Sauvegarde</h2><p class="muted">Exporte toute ta progression dans un fichier texte (JSON), ou réimporte-la : les données sont fusionnées, rien n'est écrasé.</p>
      <div class="row"><button class="btn" data-act="export">Copier la sauvegarde</button>${store.canGist() ? '<button class="btn" data-act="export-file">Télécharger le fichier</button>' : ''}
        <label class="btn">Importer un fichier<input type="file" accept=".json,application/json,text/plain" data-act="import-file" hidden></label></div>
      <details><summary class="small" style="cursor:pointer;min-height:40px">Coller une sauvegarde</summary><textarea id="impTxt" placeholder='{"v":1,"sessions":…}'></textarea><button class="btn" style="margin-top:8px" data-act="import">Importer</button></details></section>
    <section class="card stack" style="gap:10px"><h2>Raccourcis clavier</h2><p class="small muted">Avec un clavier sur iPad : <span class="kbd">Espace</span> afficher la réponse · <span class="kbd">1</span> raté · <span class="kbd">2</span> hésitant · <span class="kbd">3</span> réussi · <span class="kbd">I</span> coup de pouce · <span class="kbd">→</span> passer · <span class="kbd">P</span> pause · <span class="kbd">Échap</span> terminer.</p></section>
    <section class="card stack" style="gap:10px"><h2>Tout effacer</h2><p class="muted">Supprime toutes les sessions et les réglages, sur tous tes appareils synchronisés.</p><div><button class="btn hot" data-act="reset">Réinitialiser ma progression</button></div></section>
    <p class="tiny muted">Énoncés et corrigés du livre : « Calcul mental — Entraînement intensif » (${NEX - NBON} calculs). Les ${NBON} bonus, les ${NFAM} familles générées et les ${NTIPS} conseils ont été écrits pour cette app ; les réponses sont recalculées par un logiciel de calcul formel. Les chapitres 17 à 30 (bases du calcul, fonctions usuelles, complexes, sommes, arithmétique, séries, permutations, produit scalaire, deux variables) ne contiennent que des familles générées, sur les thèmes d’un cahier de calcul de première année ; les chapitres 31 à 46 (algèbre linéaire, dénombrement, probabilités) aussi, d’après les programmes officiels de MPSI / MP et d’ECG mathématiques approfondies. Rendu des formules : KaTeX.</p>
  </div>`;
}

// ---------- routing & render ----------
const VIEWS = { accueil: viewHome, entrainer: viewTrain, progres: viewProgress, catalogue: viewCatalogue, conseils: viewTips, reglages: viewSettings };
function render(keepScroll = false) {
  if (!DATA) return;
  const y = scrollY;
  // on the home, a refresh keeps the day's card where it is, whatever changes above it
  const pin = keepScroll && route === 'accueil' ? $('#daily')?.getBoundingClientRect().top : null;
  charts.splice(0).forEach(ro => ro.disconnect());
  view.classList.toggle('anim', !keepScroll && motion());
  view.innerHTML = VIEWS[route]();
  for (const a of document.querySelectorAll('#tabs a')) { if (a.dataset.tab === route) a.setAttribute('aria-current', 'page'); else a.removeAttribute('aria-current'); }
  if (route === 'entrainer') updateCount();
  if (route === 'progres') mountCharts();
  fitMath(view);
  if (keepScroll) scrollTo(0, y + (pin != null && $('#daily') ? $('#daily').getBoundingClientRect().top - pin : 0)); else countUp(view);
}
function go() {
  const h = location.hash.replace('#', '');
  route = VIEWS[h] ? h : 'accueil';
  if (route !== 'accueil') dayAbandon();
  render();
  scrollTo(0, 0);
}
function syncPill() {
  const el = $('#syncPill');
  const st = sync.state;
  const dotc = st === 'ok' ? 'ok' : st === 'busy' ? 'busy' : st === 'err' || st === 'warn' ? 'err' : '';
  el.innerHTML = `${ic('i-cloud')}<span class="dot ${dotc}"></span><span>${esc(syncText())}</span>`;
  const card = $('#syncCard');
  if (card && !card.contains(document.activeElement)) card.innerHTML = syncCard();
}

// ---------- events ----------
const A = {
  close: closeSheet,
  'dlg-yes': () => { const r = dlgResolve; dlgResolve = null; r?.(true); },
  'dlg-no': () => { const r = dlgResolve; dlgResolve = null; r?.(false); closeSheet(); },
  item: el => openItem(el.dataset.id, el.dataset.k && X ? X.results[+el.dataset.k]?.inst : null),
  'det-reveal': () => { const sh = $('#sheet'); const id = sh.querySelector('[data-act="practice"]').dataset.id; $('#detAns').innerHTML = answerHTML(face(BYID.get(id))); fitMath(sh); },
  'det-again': el => { sample(BYID.get(el.dataset.id), true); openItem(el.dataset.id); $('#sheet .math')?.classList.add('swap'); },
  practice: el => {
    const id = el.dataset.id;
    if (BYID.get(id).g) startSession({ ids: Array(5).fill(id), mode: 'gen', label: 'Famille ' + id });
    else startSession({ ids: [id], mode: 'single', label: 'Calcul ' + id });
  },
  fav: el => {
    const id = el.dataset.id, v = !isFav(id);
    setPref('f:' + id, v);
    toast(v ? `${id} ajouté aux favoris` : `${id} retiré des favoris`);
    if (X && !X.done) renderQ(false); else if (!$('#sheet').hidden) openItem(id);
    if (v) document.querySelector(`${X && !X.done ? '#session' : '#sheet'} [data-act="fav"] svg`)?.classList.add('pop');
  },
  'go-reco': () => {
    const C = stats();
    const r = RECO && RECO.items.length ? RECO : ST.recommend(C, progItems(), 15);
    startSession({ ids: r.items.map(it => it.id), mode: 'reco', label: 'Session recommandée' });
  },
  prop: el => { const p = PROPS[+el.dataset.k]; if (p) startFromCfg({ ...defCfg(), ...p.prop }, p.title); },
  'open-ch': (el, e) => { e.preventDefault(); openCh.add(+el.dataset.c); catFilter = 'all'; location.hash = '#catalogue'; if (route === 'catalogue') render(); setTimeout(() => document.querySelector(`.cat-ch[data-c="${el.dataset.c}"]`)?.scrollIntoView({ block: 'start', behavior: 'smooth' }), 60); },
  'cat-f': el => { catFilter = el.dataset.v; render(true); },
  heat: el => toast(el.dataset.tip),
  'day-start': () => { if (daily().phase === 'idle') dayRun(DAILY.id); },
  'day-next': () => { const D = daily(); if (D.phase !== 'done') return; const pool = dayPool().filter(it => it.id !== D.id); if (pool.length) dayRun(pool[Math.floor(Math.random() * pool.length)].id); },
  'day-reveal': dayReveal,
  'day-grade': el => dayGrade(+el.dataset.g),
  'tips-ch': (el, e) => {
    e.preventDefault(); closeSheet();
    const c = +el.dataset.c;
    openTip.add(c); location.hash = '#conseils';
    if (route === 'conseils') render();
    setTimeout(() => document.querySelector(`.tip-ch[data-c="${c}"]`)?.scrollIntoView({ block: 'start', behavior: 'smooth' }), 60);
  },
  'tip-go': el => {   // ten calculations of the chapter; a chapter made of families only draws them with new numbers
    const c = +el.dataset.c, fam = ITEMS.filter(it => it.c === c).every(it => it.g);
    startFromCfg({ ...defCfg(), mode: fam ? 'gen' : 'reco', inc: [c], n: 10 }, 'Chapitre ' + c + ' · ' + CH[c].title);
  },
  'weak-go': el => { const ids = el.dataset.ids.split(',').filter(Boolean); if (ids.length) startSession({ ids: ST.shuffle(ids), mode: 'retry', label: 'Points faibles' }); },
  // builder
  'b-mode': el => { B.mode = el.dataset.m; if (B.mode === 'book' && B.n === 15) B.n = 0; render(true); },
  'b-ch': el => {
    const c = +el.dataset.c;
    if (B.inc.includes(c)) { B.inc = B.inc.filter(x => x !== c); B.exc.push(c); }
    else if (B.exc.includes(c)) B.exc = B.exc.filter(x => x !== c);
    else B.inc.push(c);
    render(true);
  },
  'b-group': el => { B.inc = GROUPS[+el.dataset.k].ch.slice(); B.exc = []; render(true); },
  'b-all': () => { B.inc = []; B.exc = []; B.subs = []; render(true); },
  'b-sub': el => {
    const k = el.dataset.k, c = +k.split('|')[0];
    if (B.subs.includes(k)) B.subs = B.subs.filter(x => x !== k);
    else { B.subs.push(k); B.exc = B.exc.filter(x => x !== c); if (B.inc.length && !B.inc.includes(c)) B.inc.push(c); }
    render(true);
  },
  'b-src': el => {
    const k = el.dataset.k, on = B.src.includes(k);
    if (on && B.src.length === 1) return toast('Garde au moins une source.');
    B.src = on ? B.src.filter(x => x !== k) : SRC_KEYS.filter(x => x === k || B.src.includes(x));
    render(true);
  },
  'b-lv': el => { const l = +el.dataset.l; B.lv = B.lv.includes(l) ? B.lv.filter(x => x !== l) : [...B.lv, l].sort(); render(true); },
  'b-st': el => { B.st = el.dataset.v; render(true); },
  'b-n': el => { B.n = +el.dataset.v; render(true); },
  'b-dur': el => { B.dur = +el.dataset.v; render(true); },
  'b-reset': () => { B = defCfg(); render(true); },
  'b-start': () => { setPref('builder', structuredClone(B)); startFromCfg(B); },
  // session
  's-quit': quit, 's-pause': pause, 's-resume': resume, 's-reveal': reveal, 's-skip': skip, 's-hint': hint,
  grade: el => grade(+el.dataset.g),
  's-scratch': () => { X.scratch = !X.scratch; renderQ(false); },
  's-clear': () => { const cv = $('#session .scratch canvas'); cv?.getContext('2d').clearRect(0, 0, cv.width, cv.height); },
  retry: el => startSession({ ids: ST.shuffle(el.dataset.ids.split(',')), mode: 'retry', label: 'Reprise des erreurs' }),
  's-again': () => { closeSession(); location.hash = '#entrainer'; },
  's-close': () => { closeSession(); location.hash = '#accueil'; },
  // settings
  prog: el => { const c = +el.dataset.c; const off = progOff(); setPref('progOff', off.includes(c) ? off.filter(x => x !== c) : [...off, c]); render(true); },
  goal: el => { setPref('goal', +el.dataset.v); render(true); },
  // a track brings its notations with it; they can still be chosen apart
  track: el => { const v = el.dataset.v; if (!TRACKS[v]) return; setPref('track', v); if (NOTA[v]) setPref('nota', v); render(true); },
  nota: el => { if (!NOTA[el.dataset.v]) return; setPref('nota', el.dataset.v); render(true); },
  snd: el => { const v = +el.dataset.v; setPref('snd', v); render(true); if (v) { SND.unlock(); SND.play(v === 2 ? 'click' : 'done'); } },
  'snd-play': el => { if (!SND.play(el.dataset.s)) toast('Le son n’a pas pu démarrer sur cet appareil.'); },
  export: async () => { try { await navigator.clipboard.writeText(store.exportJSON()); toast('Sauvegarde copiée dans le presse-papiers'); } catch { toast('Copie refusée par le navigateur'); } },
  'export-file': () => {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([store.exportJSON()], { type: 'application/json' }));
    a.download = 'calcul-mental-' + ST.dayKey(now()) + '.json'; a.click();
  },
  import: () => { try { const n = store.importJSON($('#impTxt').value); toast(`Import réussi (${plural(n, 'nouvelle session', 'nouvelles sessions')})`); render(true); } catch (e) { toast('Import impossible : ' + e.message); } },
  reset: async () => {
    const ok = await confirmDlg({ title: 'Tout effacer ?', text: 'Toutes tes sessions et tes réglages seront supprimés, sur tous tes appareils synchronisés. Pense à exporter une sauvegarde avant.', ok: 'Tout effacer', danger: true });
    closeSheet();
    if (ok) { await store.resetAll(); B = null; DAILY = null; toast('Progression réinitialisée'); render(); }
  },
  'gist-on': async () => {
    const tok = $('#ghTok')?.value || '';
    if (tok.trim().length < 20) return toast('Colle d’abord ton jeton GitHub');
    toast('Connexion à GitHub…');
    const ok = await store.connectGist(tok);
    toast(ok ? 'Synchronisation activée' : 'Échec : ' + sync.msg);
    render(true);
  },
  'gist-sync': () => store.syncNow(),
  'gist-off': () => { store.disconnectGist(); render(true); },
};
// audio may only start inside a gesture: every touch, click or key press wakes it up (before the action that plays)
for (const ev of ['touchend', 'click', 'keydown']) document.addEventListener(ev, () => { if (sndLevel()) SND.unlock(); }, { capture: true, passive: true });
document.addEventListener('click', e => {
  const el = e.target.closest('[data-act]');
  if (!el || el.tagName === 'INPUT') return;
  const f = A[el.dataset.act];
  if (f) f(el, e);
});
$('#sheet').addEventListener('click', e => { if (e.target.id === 'sheet') closeSheet(); });
document.addEventListener('change', e => {
  const el = e.target;
  if (el.dataset.act === 'b-scratch') setPref('scratch', el.checked);
  if (el.dataset.act === 'target') { const v = Math.max(5, Math.min(900, +el.value || 0)); setPref('targets', { ...targets(), [el.dataset.l]: v }); }
  if (el.dataset.act === 'import-file' && el.files[0]) {
    el.files[0].text().then(t => { const n = store.importJSON(t); toast(`Import réussi (${plural(n, 'nouvelle session', 'nouvelles sessions')})`); render(true); }).catch(err => toast('Import impossible : ' + err.message));
  }
});
document.addEventListener('toggle', e => {
  const d = e.target;
  if (!d.classList?.contains('cat-ch')) return;
  const c = +d.dataset.c;
  if (d.classList.contains('tip-ch')) {
    if (d.open) { openTip.add(c); const box = d.querySelector('.tip-body'); if (!box.innerHTML) { box.innerHTML = tipList(c); } } else openTip.delete(c);
    return;
  }
  if (d.open) { openCh.add(c); const box = d.querySelector('.cat-items'); if (!box.innerHTML) { box.innerHTML = catList(c, stats()); } }
  else openCh.delete(c);
}, true);
document.addEventListener('keydown', e => {
  if (e.metaKey || e.ctrlKey || e.altKey) return;
  if (!$('#sheet').hidden && e.key === 'Escape') { closeSheet(); return; }
  if (!X && route === 'accueil' && $('#sheet').hidden && !e.target.closest?.('button, a, input, textarea, select, summary')) {
    if (DAILY?.phase === 'run' && e.key === ' ') { e.preventDefault(); dayReveal(); return; }
    if (DAILY?.phase === 'shown' && ['1', '2', '3', ' '].includes(e.key)) { e.preventDefault(); if (e.key !== ' ') dayGrade(+e.key - 1); return; }
  }
  if (!X || X.done || !$('#sheet').hidden) return;
  if (X.paused) { if (e.key === ' ' || e.key === 'Enter' || e.key.toLowerCase() === 'p') { e.preventDefault(); resume(); } return; }
  if ((e.key === ' ' || e.key === 'Enter') && !X.q.revealed) { e.preventDefault(); reveal(); }
  else if (['1', '2', '3'].includes(e.key) && X.q.revealed) { e.preventDefault(); grade(+e.key - 1); }
  else if (e.key === 'ArrowRight' && !X.q.revealed) skip();
  else if (e.key.toLowerCase() === 'i' && !X.q.revealed) hint();
  else if (e.key.toLowerCase() === 'p') pause();
  else if (e.key === 'Escape') quit();
});
document.addEventListener('visibilitychange', () => {
  if (document.visibilityState === 'hidden') { if (X && !X.done) pause(); store.flushLocal(); }
  if (DAILY?.phase === 'run') {
    if (document.visibilityState === 'hidden') { DAILY.acc = dayElapsed(); DAILY.since = 0; } else if (!DAILY.since) DAILY.since = now();
  }
});
window.addEventListener('hashchange', go);
window.addEventListener('resize', () => { if (X && !X.done) fitMath($('#session')); });

let refreshT = 0;
store.onChange(() => {
  clearTimeout(refreshT);
  refreshT = setTimeout(() => {
    if (X || !DATA) return;
    if (route === 'accueil' || route === 'progres' || route === 'catalogue') {
      if (!$('#sheet').hidden) return;
      render(true);
    } else if (route === 'entrainer') updateCount();
  }, 400);
});
store.onSync(syncPill);

// ---------- boot ----------
async function boot() {
  store.initLocal();
  syncPill();
  try {
    const r = await fetch('data.json');
    DATA = await r.json();
  } catch {
    $('#bootMsg').textContent = 'Impossible de charger les calculs. Vérifie ta connexion puis recharge la page.';
    return;
  }
  // per chapter: the book's calculations, then the bonus ones, then the generated families
  const rank = it => (it.g ? 2 : it.b ? 1 : 0);
  const chTrack = Object.fromEntries(DATA.chapters.map(c => [c.n, trackOfTitle(c.title)]));
  ITEMS = DATA.items.concat(FAMILIES.map(g => ({ id: g.id, c: g.c, l: g.l, s: g.s, t: g.t, k: g.k, g: 1, make: () => g.make() })))
    .sort((a, b) => a.c - b.c || rank(a) - rank(b));
  for (const it of ITEMS) { const tk = chTrack[it.c] || (it.g ? trackOfTitle(it.t) : ''); if (tk) it.tk = tk; }
  NFAM = FAMILIES.length; NEX = ITEMS.length - NFAM; NBON = ITEMS.filter(it => it.b).length;
  for (const it of ITEMS) BYID.set(it.id, it);
  for (const c of DATA.chapters) CH[c.n] = c;
  // a group only shows the chapters that exist
  for (let k = GROUPS.length - 1; k >= 0; k--) { GROUPS[k].ch = GROUPS[k].ch.filter(c => CH[c]); if (!GROUPS[k].ch.length) GROUPS.splice(k, 1); }
  go();
  store.startSync();
  if ('serviceWorker' in navigator && store.canGist() && /^https:|^http:\/\/localhost/.test(location.href)) {
    try { navigator.serviceWorker.register('sw.js'); } catch { /* not available here */ }
  }
}
boot();
}
