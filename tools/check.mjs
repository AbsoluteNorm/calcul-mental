// Usage: node tools/check.mjs src/ch06.txt [more files...]
// Parses the files, reports format + KaTeX errors, and renders each chapter
// to PNG sheets (statement | answer | idea) in the system's temporary folder (or in CHECK_OUT)
// so they can be compared visually with the PDF.
import { createRequire } from 'node:module';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { parseFile, renderRich } from './lib.mjs';

const require = createRequire(import.meta.url);
const katex = require('katex');
const { chromium } = require('playwright');

const OUT = process.env.CHECK_OUT || path.join(os.tmpdir(), 'calcul-mental-check');
fs.mkdirSync(OUT, { recursive: true });
const css = fs.readFileSync(require.resolve('katex/dist/katex.min.css'), 'utf8')
  .replace(/url\(fonts\//g, 'url(file://' + path.dirname(require.resolve('katex/dist/katex.min.css')) + '/fonts/');

const files = process.argv.slice(2);
if (!files.length) { console.error('usage: node check.mjs src/chNN.txt ...'); process.exit(1); }

const browser = await chromium.launch();
const page = await browser.newPage({ viewport: { width: 1100, height: 800 }, deviceScaleFactor: 1 });
let total = 0, bad = 0;
for (const f of files) {
  const { chapters, items, errors } = parseFile(f);
  const kerr = [];
  const stars = l => '★'.repeat(l);
  const rows = items.map(it => `<tr><td class=id>${it.id}<br><span class=l${it.l}>${stars(it.l)}</span>${it.s ? `<div class=sub>${it.s}</div>` : ''}</td>
    <td>${renderRich(katex, it.q, kerr, it.id + ' Q')}</td>
    <td>${renderRich(katex, it.a, kerr, it.id + ' A')}${it.h ? `<div class=h>💡 ${renderRich(katex, it.h, kerr, it.id + ' H')}</div>` : ''}</td></tr>`).join('');
  const head = chapters.map(c => `<h2>${c.n}. ${c.title}</h2><p><i>${c.consigne}</i></p>`).join('');
  const html = `<!doctype html><meta charset=utf-8><style>${css}
    body{font:15px/1.4 Georgia,serif;margin:16px}table{border-collapse:collapse;width:100%}
    td{border-bottom:1px solid #ccc;padding:6px 8px;vertical-align:middle}td.id{width:90px;font-weight:bold}
    .l1{color:#1a9a6c}.l2{color:#e08a00}.l3{color:#d02a2a}.sub{font-weight:normal;font-size:11px;color:#2a5d8c}
    .h{color:#555;font-size:13px;margin-top:4px}.katex{font-size:1.12em}</style>${head}<table>${rows}</table>`;
  const htmlFile = path.join(OUT, path.basename(f, '.txt') + '.html');
  fs.writeFileSync(htmlFile, html);
  await page.goto('file://' + htmlFile, { waitUntil: 'load' });
  await page.evaluate(() => document.fonts.ready);
  const h = await page.evaluate(() => document.body.scrollHeight + 32);
  const base = path.basename(f, '.txt');
  for (const old of fs.readdirSync(OUT).filter(x => x.startsWith(base + '-'))) fs.unlinkSync(path.join(OUT, old));
  const CH = 1700; const shots = [];
  for (let y = 0, k = 1; y < h; y += CH, k++) {
    const p = path.join(OUT, `${base}-${k}.png`);
    await page.setViewportSize({ width: 1100, height: Math.min(CH, h - y) });
    await page.evaluate(y => window.scrollTo(0, y), y);
    await page.screenshot({ path: p });
    shots.push(p);
  }
  const all = [...errors, ...kerr];
  total += items.length; bad += all.length;
  const byCh = {};
  for (const it of items) byCh[it.c] = (byCh[it.c] || 0) + 1;
  console.log(`\n== ${f}: ${items.length} items ${JSON.stringify(byCh)}; levels ${JSON.stringify(items.reduce((a, it) => (a[it.l] = (a[it.l] || 0) + 1, a), {}))}`);
  // id continuity check
  for (const c of chapters) {
    const ids = items.filter(it => it.c === c.n).map(it => +it.id.split('.')[1]);
    ids.forEach((v, i) => { if (v !== i + 1) all.push(`chapter ${c.n}: expected ${c.n}.${i + 1}, found ${c.n}.${v}`); });
  }
  console.log(all.length ? all.map(e => '  ERROR ' + e).join('\n') : '  no errors');
  console.log('  sheets: ' + shots.join(' '));
}
await browser.close();
console.log(`\nTOTAL ${total} items, ${bad} errors`);
