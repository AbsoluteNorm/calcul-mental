// Draws N instances of every generated family (js/gen.js, js/gen-bases.js) as JSON for tools/verify_gen.py,
// and renders each one with KaTeX to catch malformed LaTeX.
// Usage: node tools/gen_samples.mjs [N=200] [id prefixes] > samples.json
import { createRequire } from 'node:module';
import { GENERATORS as G16 } from '../js/gen.js';
import { BASES } from '../js/gen-bases.js';
import { renderRich } from './lib.mjs';
const katex = createRequire(import.meta.url)('katex');
const N = +process.argv[2] || 200;
// optional third argument: only the families whose id starts with one of these prefixes, e.g. "17.,18."
const only = (process.argv[3] || '').split(',').filter(Boolean);
const GENERATORS = G16.concat(BASES).filter(g => !only.length || only.some(p => g.id.startsWith(p)));
const out = [], errors = [];
const ids = new Set();
for (const g of GENERATORS) {
  if (ids.has(g.id)) errors.push('duplicate id ' + g.id);
  ids.add(g.id);
  if (!/^\d+\.G\d+$/.test(g.id) || +g.id.split('.')[0] !== g.c) errors.push('bad id ' + g.id);
  renderRich(katex, g.t, errors, g.id + ' title');
  if (g.k) renderRich(katex, g.k, errors, g.id + ' consigne');
  for (let i = 0; i < N; i++) {
    const r = g.make();
    for (const k of ['q', 'a', 'h']) if (r[k]) renderRich(katex, r[k], errors, `${g.id} ${k}: ${r[k]}`);
    if (/undefined|NaN|Infinity/.test(r.q + r.a + (r.h || ''))) errors.push(`${g.id}: bad value in ${r.q} -> ${r.a}`);
    out.push({ id: g.id, q: r.q, a: r.a, h: r.h || '', chk: r.chk });
  }
}
if (errors.length) { console.error([...new Set(errors)].slice(0, 40).join('\n')); process.exit(1); }
console.log(JSON.stringify(out));
console.error(`${GENERATORS.length} families, ${out.length} instances, LaTeX renders`);
