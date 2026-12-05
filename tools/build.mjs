// Builds data.json from src/ch*.txt (the book; src/ch17-30.txt only declares the chapters made of generated
// families) and src/bonus*.txt (extra exercises, flagged b: 1),
// and validates every math span with KaTeX.
// Usage: node tools/build.mjs
import { createRequire } from 'node:module';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseFile, renderRich } from './lib.mjs';

const require = createRequire(import.meta.url);
const katex = require('katex');
const root = path.join(path.dirname(fileURLToPath(import.meta.url)), '..');
const all = fs.readdirSync(path.join(root, 'src'));
const files = all.filter(f => /^ch\d+(-\d+)?\.txt$/.test(f)).sort();
const bonusFiles = all.filter(f => /^bonus\d+\.txt$/.test(f)).sort();

const chapters = [], items = [], errors = [];
for (const f of files) {
  const r = parseFile(path.join(root, 'src', f));
  errors.push(...r.errors);
  for (const c of r.chapters) {
    const subs = [...new Set(r.items.filter(it => it.c === c.n && it.s).map(it => it.s))];
    chapters.push({ n: c.n, title: c.title, consigne: c.consigne, subs });
    renderRich(katex, c.consigne, errors, `chapter ${c.n} consigne`);
    subs.forEach(s => renderRich(katex, s, errors, `chapter ${c.n} sub "${s}"`));
  }
  for (const it of r.items) {
    for (const k of ['q', 'a', 'h']) renderRich(katex, it[k], errors, `${it.id} ${k}`);
    const o = { id: it.id, c: it.c, l: it.l, q: it.q, a: it.a };
    if (it.s) o.s = it.s;
    if (it.h) o.h = it.h;
    items.push(o);
  }
}
chapters.sort((a, b) => a.n - b.n);
for (const f of bonusFiles) {
  const r = parseFile(path.join(root, 'src', f));
  errors.push(...r.errors);
  for (const it of r.items) {
    const ch = chapters.find(c => c.n === it.c);
    if (!ch) { errors.push(`${it.id}: no chapter ${it.c}`); continue; }
    if (!/^\d+\.B\d+$/.test(it.id)) errors.push(`${f}: ${it.id} is not a bonus id`);
    if ((it.s || ch.subs.length) && !ch.subs.includes(it.s)) errors.push(`${it.id}: unknown subsection "${it.s}"`);
    for (const k of ['q', 'a', 'h']) renderRich(katex, it[k], errors, `${it.id} ${k}`);
    const o = { id: it.id, c: it.c, l: it.l, q: it.q, a: it.a, b: 1 };
    if (it.s) o.s = it.s;
    if (it.h) o.h = it.h;
    items.push(o);
  }
}
const ids = new Set();
for (const it of items) { if (ids.has(it.id)) errors.push('duplicate id ' + it.id); ids.add(it.id); }
if (errors.length) { console.error(errors.join('\n')); process.exit(1); }
const out = { v: 1, title: 'Calcul mental — Entraînement intensif', chapters, items };
fs.writeFileSync(path.join(root, 'data.json'), JSON.stringify(out));
const lv = items.reduce((a, it) => (a[it.l]++, a), { 1: 0, 2: 0, 3: 0 });
const nb = items.filter(it => it.b).length;
console.log(`data.json: ${chapters.length} chapters, ${items.length - nb} book items + ${nb} bonus, levels ${JSON.stringify(lv)}, ${fs.statSync(path.join(root, 'data.json')).size} bytes`);
