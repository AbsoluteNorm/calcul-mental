// Checks one chapter of js/parts/chNN.js: shape of the families, N draws of each rendered with KaTeX,
// variety, speed, then tools/verify_gen.py on the draws (every answer recomputed by the family's own check).
// The chapter's tips are in js/tips.js (their formulas are checked by tools/check_tips.mjs).
// The draws are written to the system's temporary folder, or to the folder named by PART_OUT.
// Usage: node tools/part_check.mjs 31 [N=300] [--show 6] [--only 31.G4]
import { createRequire } from 'node:module';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { renderRich } from './lib.mjs';

const katex = createRequire(import.meta.url)('katex');
const args = process.argv.slice(2), flag = name => { const i = args.indexOf(name); return i < 0 ? null : args.splice(i, 2)[1]; };
const show = +(flag('--show') || 0), only = flag('--only');
const NN = +args[0], N = +args[1] || 300;
if (!NN) { console.error('usage: node tools/part_check.mjs <chapter> [N] [--show k] [--only id]'); process.exit(2); }
const here = path.dirname(fileURLToPath(import.meta.url));
const OUT = process.env.PART_OUT || path.join(os.tmpdir(), 'calcul-mental-parts');
fs.mkdirSync(OUT, { recursive: true });

const errors = [], warns = [];
const { FAMILIES } = await import(`../js/parts/ch${NN}.js`);
if (!Array.isArray(FAMILIES) || !FAMILIES.length) { console.error('js/parts/ch' + NN + '.js must export a non-empty array FAMILIES'); process.exit(1); }
const out = [];
FAMILIES.forEach((g, k) => {
  if (g.id !== `${NN}.G${k + 1}`) errors.push(`family ${k + 1}: id must be ${NN}.G${k + 1}, found ${g.id}`);
  if (g.c !== NN) errors.push(`${g.id}: c must be ${NN}`);
  if (![1, 2, 3].includes(g.l)) errors.push(`${g.id}: l must be 1, 2 or 3`);
  if (typeof g.t !== 'string' || !g.t || g.t.length > 70) errors.push(`${g.id}: title missing or longer than 70 characters`);
  if (typeof g.make !== 'function') { errors.push(`${g.id}: make() missing`); return; }
  for (const key of Object.keys(g)) if (!['id', 'c', 'l', 't', 'k', 's', 'make'].includes(key)) errors.push(`${g.id}: unknown field ${key}`);
  renderRich(katex, g.t, errors, g.id + ' title');
  if (g.k) renderRich(katex, g.k, errors, g.id + ' consigne');
  if (only && g.id !== only) return;
  const seen = new Map(), t0 = performance.now();
  let maxQ = 0, maxA = 0, hints = 0;
  for (let i = 0; i < N; i++) {
    let r;
    try { r = g.make(); } catch (e) { errors.push(`${g.id}: make() throws: ${e.message}`); break; }
    if (!r || typeof r.q !== 'string' || typeof r.a !== 'string' || !r.q || !r.a) { errors.push(`${g.id}: make() must return { q, a } as non-empty strings`); break; }
    if (!r.chk) errors.push(`${g.id}: no chk`);
    for (const key of Object.keys(r)) if (!['q', 'a', 'h', 'chk'].includes(key)) errors.push(`${g.id}: unknown key ${key} in the result of make()`);
    for (const key of ['q', 'a', 'h']) {
      if (!r[key]) continue;
      if ((r[key].match(/(?<!\\)\$/g) || []).length % 2) errors.push(`${g.id} ${key}: odd number of $: ${r[key]}`);
      renderRich(katex, r[key], errors, `${g.id} ${key}: ${r[key]}`);
    }
    if (/undefined|NaN|Infinity|\[object|\bnull\b/.test(r.q + r.a + (r.h || ''))) errors.push(`${g.id}: bad value in ${r.q} -> ${r.a}`);
    if (/\d\.\d/.test((r.q + r.a + (r.h || '')).replace(/\\[a-zA-Z]+/g, ''))) warns.push(`${g.id}: decimal point (use the French comma "{,}"): ${r.q} -> ${r.a}`);
    if (/[^\\]'|^'/.test((r.q + r.a + (r.h || '')).replace(/\$[^$]*\$/g, ''))) warns.push(`${g.id}: straight apostrophe in text (use ’): ${r.q} -> ${r.a}`);
    maxQ = Math.max(maxQ, r.q.length); maxA = Math.max(maxA, r.a.length); if (r.h) hints++;
    seen.set(r.q, (seen.get(r.q) || 0) + 1);
    out.push({ id: g.id, q: r.q, a: r.a, h: r.h || '', chk: r.chk });
  }
  const ms = (performance.now() - t0) / N;
  if (ms > 5) warns.push(`${g.id}: make() takes ${ms.toFixed(1)} ms on average (slow rejection loop?)`);
  if (seen.size < Math.min(25, N / 4)) warns.push(`${g.id}: only ${seen.size} distinct statements in ${N} draws`);
  const top = Math.max(...seen.values());
  if (top > N / 6 && seen.size >= 8) warns.push(`${g.id}: one statement comes back ${top} times in ${N} draws (unbalanced draw)`);
  console.log(`${g.id.padEnd(7)} l${g.l}  ${String(seen.size).padStart(4)} distinct / ${N}   longest q ${String(maxQ).padStart(3)} chars, a ${String(maxA).padStart(3)}   hints ${Math.round(100 * hints / N)} %   ${g.t}`);
  if (show) {
    const ex = out.filter(o => o.id === g.id).slice(0, show);
    for (const o of ex) console.log(`         Q: ${o.q}\n         A: ${o.a}${o.h ? '\n         H: ' + o.h : ''}`);
  }
});

// tips: a chapter of the app has 4 to 7 of them in js/tips.js
const tips = (await import('../js/tips.js')).TIPS[NN] || [];
if (tips.length < 4 || tips.length > 7) warns.push(`js/tips.js has ${tips.length} tips for chapter ${NN} (4 to 7 expected)`);
else console.log(`js/tips.js: ${tips.length} tips for chapter ${NN}`);

for (const w of [...new Set(warns)].slice(0, 30)) console.log('WARN  ' + w);
if (errors.length) { console.log([...new Set(errors)].slice(0, 40).map(e => 'ERROR ' + e).join('\n')); console.log(`\nFAILED: ${new Set(errors).size} errors before verification`); process.exit(1); }
const file = path.join(OUT, `ch${NN}.json`);
fs.writeFileSync(file, JSON.stringify(out));
const r = spawnSync('python3', [path.join(here, 'verify_gen.py'), file], { encoding: 'utf8' });
console.log(r.stdout.split('\n').filter(l => !/ ok  /.test(l)).join('\n').trim());
if (r.status) { console.log(r.stderr.slice(-2000)); console.log('\nFAILED: verification'); process.exit(1); }
console.log(`\nOK: chapter ${NN}, ${FAMILIES.length} families, ${out.length} draws rendered and recomputed${warns.length ? `, ${new Set(warns).size} warnings to read` : ''}`);
