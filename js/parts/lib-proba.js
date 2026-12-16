// Shared by the counting and probability chapters (36 to 46): exact rationals [n, d] and the notations.
import { gcd, fr, fl, radd, rmul, rdiv } from '../gen.js';

export const binom = (n, k) => { if (k < 0 || k > n) return 0; let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); };
export const rsub = (p, q) => radd(p, [-q[0], q[1]]);
export const rpow = (p, k) => fr(p[0] ** k, p[1] ** k);
export const rsum = L => L.reduce(radd, [0, 1]);
export const rcmp = (p, q) => p[0] * q[1] - q[0] * p[1];          // sign of p - q
export const rpy = ([n, d]) => `Rational(${n},${d})`;             // for the sympy check
// a rational with a finite decimal expansion, with the French comma: [3, 20] -> "0{,}15". Returns null otherwise.
export function dec([n, d]) {
  [n, d] = fr(n, d);
  let k = 0, m = d;
  while (m % 2 === 0) { m /= 2; k++; }
  let j = 0;
  while (m % 5 === 0) { m /= 5; j++; }
  if (m !== 1) return null;
  const e = Math.max(k, j), u = Math.abs(n) * 10 ** e / d, s = String(Math.round(u)).padStart(e + 1, '0');
  return (n < 0 ? '-' : '') + (e ? `${s.slice(0, -e)}{,}${s.slice(-e)}` : s);
}
// a decimal given as an integer number of hundredths, thousandths...: d2(35) -> [7, 20]
export const cents = (k, unit = 100) => fr(k, unit);
// notations
export const ent = (a, b) => `\\llbracket ${a},${b}\\rrbracket`;   // integer interval
export const LAW = {
  U: (a, b) => `\\mathcal{U}(${ent(a, b)})`,        // uniform on integers a..b
  Ber: p => `\\mathcal{B}(${p})`,                    // Bernoulli
  B: (n, p) => `\\mathcal{B}(${n},${p})`,            // binomial
  G: p => `\\mathcal{G}(${p})`,                      // geometric on N*
  P: l => `\\mathcal{P}(${l})`,                      // Poisson
  Uc: (a, b) => `\\mathcal{U}([${a},${b}])`,         // uniform on a segment
  E: l => `\\mathcal{E}(${l})`,                      // exponential
  N: (m, v) => `\\mathcal{N}(${m},${v})`,            // normal, second parameter = variance
  gam: nu => `\\gamma(${nu})`,                       // gamma
};
// "X follows the law": the macro \suit is ↪ or ∼ according to the user's setting
export const follows = (X, law) => `${X}\\suit${law}`;
// Brackets as tall as what they hold: in a formula, a plain pair ( … ) around a displayed fraction becomes
// \left( … \right). The families keep writing P(X>…), E(…), \mathcal{B}(n,p); sized() applies this to every draw.
// Left alone: a pair inside an exponent or an index, a pair that spans two cells of a table or two { } groups,
// a bracket inside \text{…}, an unmatched bracket.
const BIG = /^(?:big|Big|bigg|Bigg)[lrm]?$/, TEXT = /^(?:text|textrm|textit|textbf|textsf|texttt|mbox)$/;
export function grow(tex) {
  const open = [], scripts = [], groups = [0], edits = [];
  let gid = 0, env = 0;
  const group = () => groups[groups.length - 1];
  const cell = () => { for (const p of open) if (p.env === env) p.cut = true; };
  for (let i = 0; i < tex.length; i++) {
    const c = tex[i];
    if (c === '\\') {
      const name = /^[a-zA-Z]+/.exec(tex.slice(i + 1))?.[0] ?? tex[i + 1] ?? '';
      let next = i + 1 + name.length;
      if (name === '\\') cell();
      else if (name === 'begin') env++;
      else if (name === 'end') env--;
      else if (name === 'frac' || name === 'dfrac') { for (const p of open) if (p.scripts === scripts.length) p.tall = true; }
      else if (TEXT.test(name)) {   // text mode: nothing to size in its argument
        while (tex[next] === ' ') next++;
        if (tex[next] === '{') { let d = 1; while (d && ++next < tex.length) { if (tex[next] === '\\') next++; else if (tex[next] === '{') d++; else if (tex[next] === '}') d--; } i = next; continue; }
      } else if (name === 'left' || name === 'right' || BIG.test(name)) {   // already sized: keep the pairs matched
        while (tex[next] === ' ') next++;
        const d = tex[next];
        if (d === '(') open.push({ sized: true });
        else if (d === ')' && open.length && open[open.length - 1].sized) open.pop();
        i = '()[]|.'.includes(d ?? '\\') ? next : next - 1;
        continue;
      }
      i = next - 1;
    } else if (c === '{') { groups.push(++gid); if (/[\^_]\s*$/.test(tex.slice(0, i))) scripts.push(gid); }
    else if (c === '}') { if (scripts[scripts.length - 1] === group()) scripts.pop(); if (groups.length > 1) groups.pop(); }
    else if (c === '&') cell();
    else if (c === '(') open.push({ i, group: group(), env, scripts: scripts.length, tall: false, cut: /[\^_]\s*$/.test(tex.slice(0, i)) });
    else if (c === ')' && open.length) {
      const p = open.pop();
      if (p.sized || !p.tall || p.cut || p.group !== group() || p.env !== env || p.scripts) continue;
      edits.push([p.i, '\\left'], [i, '\\right']);
    }
  }
  for (const [i, w] of edits.sort((a, b) => b[0] - a[0])) tex = tex.slice(0, i) + w + tex.slice(i);
  return tex;
}
// the same on a text with formulas between $ … $
export const growRich = s => (s && s.includes('frac') ? s.split(/(?<!\\)\$/).map((t, k) => (k % 2 ? grow(t) : t)).join('$') : s);
// Every title, instruction, statement, answer and hint of these families goes through growRich.
export function sized(families) {
  for (const g of families) {
    const make = g.make;
    g.t = growRich(g.t); if (g.k) g.k = growRich(g.k);
    g.make = () => { const r = make(); for (const k of ['q', 'a', 'h']) if (r[k]) r[k] = growRich(r[k]); return r; };
  }
  return families;
}
export { gcd, fr, fl, radd, rmul, rdiv };
