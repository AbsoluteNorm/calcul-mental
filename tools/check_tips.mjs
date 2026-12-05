// Usage: node tools/check_tips.mjs
// Renders every formula of js/tips.js with KaTeX (errors are fatal) and checks the shape of
// the tips: every chapter of data.json has tips, no unbalanced "$", no empty field.
import { createRequire } from 'node:module';
import fs from 'node:fs';
import { TIPS, NTIPS } from '../js/tips.js';

const require = createRequire(import.meta.url);
const katex = require('katex');
const root = new URL('..', import.meta.url);
const app = fs.readFileSync(new URL('js/app.js', root), 'utf8');
const macros = Function('return ' + app.match(/const MACROS = (\{[\s\S]*?\});/)[1])();
const data = JSON.parse(fs.readFileSync(new URL('data.json', root), 'utf8'));

const errors = [];
let formulas = 0;
function check(where, s) {
  const parts = s.split('$');
  if (parts.length % 2 === 0) errors.push(`${where}: unbalanced $`);
  parts.forEach((p, i) => {
    if (!(i % 2)) {
      if (/[\\{}^_]/.test(p)) errors.push(`${where}: TeX outside a formula: ${p.trim().slice(0, 60)}`);
      return;
    }
    formulas++;
    try { katex.renderToString('\\displaystyle ' + p, { macros: { ...macros }, throwOnError: true, strict: false }); }
    catch (e) { errors.push(`${where}: ${e.message.slice(0, 160)}`); }
  });
}
const chapters = [0, ...data.chapters.map(c => c.n)];
for (const c of chapters) {
  const list = TIPS[c];
  if (!list?.length) { errors.push(`chapter ${c}: no tips`); continue; }
  list.forEach((o, i) => {
    const where = `${c}.${i + 1}`;
    if (!o.t || !o.x) errors.push(`${where}: empty title or text`);
    check(where + ' t', o.t); check(where + ' x', o.x); if (o.e) check(where + ' e', o.e);
  });
}
for (const c of Object.keys(TIPS)) if (!chapters.includes(+c)) errors.push(`chapter ${c}: not in data.json`);

console.log(`${NTIPS} tips, ${Object.keys(TIPS).length} chapters, ${formulas} formulas, ${errors.length} errors`);
for (const e of errors) console.log('  ' + e);
process.exit(errors.length ? 1 : 0);
