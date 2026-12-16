// Shared parser for the chapter source files (src/chNN.txt).
//
// Format (one field per line, no escaping needed):
//   # 6 | Dérivées | Calculer f'(x) sur le domaine naturel de dérivabilité, sauf indication contraire.
//   ## Dérivées premières            <- subsection (optional), applies until the next ## or #
//   @ 6.1 | 1                        <- exercise id | level (1, 2 or 3 stars)
//   Q: $f(x)=x^x$                    <- statement: text, with math between $...$
//   A: $x^x(\ln x+1)$                <- answer
//   H: poser $X=x+\frac1x$           <- optional: the idea / method from the corrigé
// Bonus exercises (src/bonusNN.txt, ids like 6.B12) use the same format under a "# 6 | Dérivées" header;
// their extra fields V:, P:, M: and D: are read by tools/verify_bonus.py only.
// Lines starting with % are comments. A line starting with "+ " continues the previous field.

import fs from 'node:fs';

export const MACROS = {
  '\\ch': '\\operatorname{ch}',
  '\\sh': '\\operatorname{sh}',
  '\\th': '\\operatorname{th}',
  '\\tr': '\\operatorname{tr}',
  '\\rg': '\\operatorname{rg}',
  '\\Vect': '\\operatorname{Vect}',
  '\\Sp': '\\operatorname{Sp}',
  '\\Re': '\\operatorname{Re}',
  '\\Im': '\\operatorname{Im}',
  '\\PGCD': '\\operatorname{PGCD}',
  '\\dd': '\\mathrm{d}',
  '\\R': '\\mathbb{R}',
  '\\C': '\\mathbb{C}',
  '\\N': '\\mathbb{N}',
  '\\Z': '\\mathbb{Z}',
  '\\Q': '\\mathbb{Q}',
  '\\K': '\\mathbb{K}',
  '\\Ker': '\\operatorname{Ker}',
  '\\Cov': '\\operatorname{Cov}',
  '\\Card': '\\operatorname{Card}',
  '\\Id': '\\operatorname{Id}',
  '\\suit': '\\sim',
  '\\tp': '{#1}^{\\top}',
};

export function parseFile(file) {
  return parseText(fs.readFileSync(file, 'utf8'), file);
}

export function parseText(text, file = '?') {
  const chapters = [];
  const items = [];
  const errors = [];
  let ch = null, sub = '', cur = null, lastField = null;
  text.split(/\r?\n/).forEach((raw, i) => {
    const line = raw.replace(/\s+$/, '');
    const where = `${file}:${i + 1}`;
    if (!line.trim() || line.startsWith('%')) return;
    if (line.startsWith('## ')) { sub = line.slice(3).trim(); return; }
    if (line.startsWith('# ')) {
      const [n, title, consigne] = line.slice(2).split('|').map(s => s.trim());
      ch = { n: +n, title, consigne: consigne || '' };
      if (!ch.n || !title) errors.push(`${where}: bad chapter header`);
      chapters.push(ch); sub = ''; return;
    }
    if (line.startsWith('@')) {
      const [id, lv] = line.slice(1).split('|').map(s => s.trim());
      if (!ch) errors.push(`${where}: item before chapter header`);
      if (!/^\d+\.B?\d+$/.test(id)) errors.push(`${where}: bad id "${id}"`);
      if (!['1', '2', '3'].includes(lv)) errors.push(`${where}: bad level "${lv}" for ${id}`);
      if (ch && id.split('.')[0] != ch.n) errors.push(`${where}: id ${id} not in chapter ${ch.n}`);
      cur = { id, c: ch ? ch.n : 0, s: sub, l: +lv, q: '', a: '', h: '' };
      items.push(cur); lastField = null; return;
    }
    const m = line.match(/^([QAHVPMD]):\s?(.*)$/);
    if (m) {
      if (!cur) { errors.push(`${where}: field outside item`); return; }
      if ('VPMD'.includes(m[1])) { lastField = null; return; }
      const k = m[1].toLowerCase();
      if (cur[k]) errors.push(`${where}: duplicate ${m[1]} for ${cur.id}`);
      cur[k] = m[2].trim(); lastField = k; return;
    }
    if (line.startsWith('+ ') && cur && lastField) { cur[lastField] += ' ' + line.slice(2).trim(); return; }
    errors.push(`${where}: unrecognised line: ${line.slice(0, 60)}`);
  });
  for (const it of items) {
    if (!it.q) errors.push(`${it.id}: missing Q`);
    if (!it.a) errors.push(`${it.id}: missing A`);
    for (const k of ['q', 'a', 'h']) {
      const n = (it[k].match(/(?<!\\)\$/g) || []).length;
      if (n % 2) errors.push(`${it.id}: odd number of $ in ${k.toUpperCase()}`);
    }
  }
  return { chapters, items, errors };
}

// Split "text $math$ text" into segments.
export function segments(s) {
  const out = [];
  const parts = s.split(/(?<!\\)\$/);
  parts.forEach((p, i) => { if (p) out.push({ math: i % 2 === 1, t: p }); });
  return out;
}

export function renderRich(katex, s, errs, tag) {
  return segments(s).map(seg => {
    if (!seg.math) return seg.t.replace(/&/g, '&amp;').replace(/</g, '&lt;');
    try {
      return katex.renderToString('\\displaystyle ' + seg.t, { throwOnError: true, macros: { ...MACROS }, strict: false });
    } catch (e) {
      errs.push(`${tag}: ${e.message.split('\n')[0]}`);
      return `<span style="color:red">[ERR ${seg.t.replace(/</g, '&lt;')}]</span>`;
    }
  }).join('');
}
