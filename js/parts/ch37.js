// Chapter 37 — Coefficients binomiaux: quotients of neighbouring coefficients, equations in n, expansions
// with Pascal's triangle, numeric sums recognised as a binomial, paths of a tree of repetitions,
// coefficients of expansions with shifted exponents, weighted sums, Vandermonde and column sums.
// (25.G7 has the values and Pascal's rule, 25.G8 the coefficient of (ax+b)^n, 25.G9 the sums in n.)
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py.
// Every check recomputes the answer from the statement's data with sympy (binomial, expand, direct
// summation) or by enumeration, never with the closed formula used here.
import { ri, pick, gcd, until, fr, fl, sum, pw, pn, zero } from '../gen.js';
import { binom, sized } from './lib-proba.js';

const C = (n, k) => `\\binom{${n}}{${k}}`;
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);   // a, a+1, ..., b
// signed terms put end to end
const join = parts => parts.map((t, i) => (i && !t.startsWith('-') ? '+' : '') + t).join('');
// c·x^e with e of any sign: "3x^{2}", "-x", "5", "\frac{4}{x^{2}}"
const laurent = (c, e) => {
  const s = c < 0 ? '-' : '', m = Math.abs(c);
  if (e < 0) return `${s}\\frac{${m}}{${pw('x', -e)}}`;
  return s + (m === 1 && e ? '' : m) + pw('x', e);
};
// a small power is a number for the student: the sums of this chapter stay below about a thousand
const small = v => Math.abs(v) <= 1024 || [10000, -10000].includes(v);

// ---------- 37.G1: neighbours in Pascal's triangle, [numerator, denominator, quotient] for (n, k) ----------
const HFACT = 'revenir aux factorielles : presque tout se simplifie';
// literal quotients with a numeric k: [numerator, denominator, answer, sympy with m for n, smallest n]
const QK = [
  k => [C('n', k + 1), C('n', k), `\\frac{n-${k}}{${k + 1}}`, `binomial(m,${k + 1})/binomial(m,${k})`, k + 1],
  k => [C('n', k), C('n', k + 1), `\\frac{${k + 1}}{n-${k}}`, `binomial(m,${k})/binomial(m,${k + 1})`, k + 1],
  k => [C('n+1', k), C('n', k), `\\frac{n+1}{${k === 1 ? 'n' : `n-${k - 1}`}}`, `binomial(m+1,${k})/binomial(m,${k})`, k],
  k => [C('n+1', k + 1), C('n', k), `\\frac{n+1}{${k + 1}}`, `binomial(m+1,${k + 1})/binomial(m,${k})`, k],
  k => [C('n', k + 1), C('n-1', k), `\\frac{n}{${k + 1}}`, `binomial(m,${k + 1})/binomial(m-1,${k})`, k + 1],
  k => [C('n', k), C('n-1', k), `\\frac{n}{n-${k}}`, `binomial(m,${k})/binomial(m-1,${k})`, k + 1],
  k => [C('n-1', k), C('n', k), `\\frac{n-${k}}{n}`, `binomial(m-1,${k})/binomial(m,${k})`, k + 1],
];
// other literal quotients: [numerator, denominator, answer, sympy with m for n, smallest n]
const QF = [
  ['\\binom{2n}{n}', '\\binom{2n-1}{n}', '2', 'binomial(2*m,m)/binomial(2*m-1,m)', 1],
  ['\\binom{2n}{n}', '\\binom{2n-1}{n-1}', '2', 'binomial(2*m,m)/binomial(2*m-1,m-1)', 1],
  ['\\binom{2n+2}{n+1}', '\\binom{2n}{n}', '\\frac{2(2n+1)}{n+1}', 'binomial(2*m+2,m+1)/binomial(2*m,m)', 1],
  ['\\binom{2n}{n+1}', '\\binom{2n}{n}', '\\frac{n}{n+1}', 'binomial(2*m,m+1)/binomial(2*m,m)', 1],
  ['\\binom{2n}{n}', '\\binom{2n}{n-1}', '\\frac{n+1}{n}', 'binomial(2*m,m)/binomial(2*m,m-1)', 1],
  ['\\binom{2n+1}{n}', '\\binom{2n}{n}', '\\frac{2n+1}{n+1}', 'binomial(2*m+1,m)/binomial(2*m,m)', 1],
  ['\\binom{2n+1}{n+1}', '\\binom{2n}{n}', '\\frac{2n+1}{n+1}', 'binomial(2*m+1,m+1)/binomial(2*m,m)', 1],
  ['\\binom{n}{3}', '\\binom{n}{1}', '\\frac{(n-1)(n-2)}{6}', 'binomial(m,3)/binomial(m,1)', 3],
  ['\\binom{n+2}{3}', '\\binom{n+1}{2}', '\\frac{n+2}{3}', 'binomial(m+2,3)/binomial(m+1,2)', 1],
  ['n\\binom{n-1}{2}', '\\binom{n}{3}', '3', 'm*binomial(m-1,2)/binomial(m,3)', 3],
  ['(n+1)\\binom{n}{2}', '\\binom{n+1}{3}', '3', '(m+1)*binomial(m,2)/binomial(m+1,3)', 2],
  ['\\binom{2n}{2}', '\\binom{n}{2}', '\\frac{2(2n-1)}{n-1}', 'binomial(2*m,2)/binomial(m,2)', 2],
  ['\\binom{2n}{2}', '\\binom{2n}{1}', '\\frac{2n-1}{2}', 'binomial(2*m,2)/binomial(2*m,1)', 1],
];

// ---------- 37.G2: from binom(n,k) to a neighbour: [n', k', numerator, denominator of the factor, hint] ----------
const MOVES = [
  [(n, k) => [n, k + 1, n - k, k + 1], '\\binom{n}{k+1}=\\frac{n-k}{k+1}\\binom{n}{k}'],
  [(n, k) => [n, k - 1, k, n - k + 1], '\\binom{n}{k-1}=\\frac{k}{n-k+1}\\binom{n}{k}'],
  [(n, k) => [n + 1, k + 1, n + 1, k + 1], '\\binom{n+1}{k+1}=\\frac{n+1}{k+1}\\binom{n}{k}'],
  [(n, k) => [n - 1, k - 1, k, n], '\\binom{n-1}{k-1}=\\frac{k}{n}\\binom{n}{k}'],
  [(n, k) => [n + 1, k, n + 1, n + 1 - k], '\\binom{n+1}{k}=\\frac{n+1}{n+1-k}\\binom{n}{k}'],
  [(n, k) => [n - 1, k, n - k, n], '\\binom{n-1}{k}=\\frac{n-k}{n}\\binom{n}{k}'],
];
// the draws whose arithmetic is done in the head: one exact division by at most 12, one easy product
const NEIGH = MOVES.map(([f]) => {
  const rows = [];
  for (let n = 8; n <= 30; n++) for (let k = 2; 2 * k <= n; k++) {
    const V = binom(n, k);
    if (V < 50 || V > 3500) continue;
    let [n2, k2, a, b] = f(n, k);
    const g = gcd(a, b); a /= g; b /= g;
    const q = V / b, T = q * a;
    if (a === b || k2 < 3 || b > 12 || T > 5100) continue;
    if (a <= 6 || a === 10 || a === 11 || (a <= 12 && q <= 120) || q <= 20) rows.push([n, k, V, n2, k2, a, b, T]);
  }
  return rows;
});

// ---------- 37.G6: "le troisième succès" ----------
const ORD = ['', 'premier', 'deuxième', 'troisième', 'quatrième', 'cinquième', 'sixième', 'septième', 'huitième'];

// ---------- 37.G8: weighted sums. s: summand for the top index N, v: value for a number n, lit: answer in n ----------
const WSUM = [
  { s: N => `k\\binom{${N}}{k}`, v: n => [n * 2 ** (n - 1), 1], py: 'k*binomial(m,k)', h: '$k\\binom{n}{k}=n\\binom{n-1}{k-1}$', lo: 4, hi: 9 },
  { s: N => `k(k-1)\\binom{${N}}{k}`, v: n => [n * (n - 1) * 2 ** (n - 2), 1], lit: 'n(n-1)2^{n-2}', py: 'k*(k-1)*binomial(m,k)', h: '$k(k-1)\\binom{n}{k}=n(n-1)\\binom{n-2}{k-2}$', lo: 3, hi: 7 },
  { s: N => `\\frac{1}{k+1}\\binom{${N}}{k}`, v: n => fr(2 ** (n + 1) - 1, n + 1), lit: '\\frac{2^{n+1}-1}{n+1}', py: 'Rational(1,k+1)*binomial(m,k)', h: '$\\frac{1}{k+1}\\binom{n}{k}=\\frac{1}{n+1}\\binom{n+1}{k+1}$', lo: 2, hi: 7 },
  { s: N => `(k+1)\\binom{${N}}{k}`, v: n => [(n + 2) * 2 ** (n - 1), 1], lit: '(n+2)2^{n-1}', py: '(k+1)*binomial(m,k)', h: 'séparer en deux sommes, puis $k\\binom{n}{k}=n\\binom{n-1}{k-1}$', lo: 3, hi: 8 },
  { s: N => `k^2\\binom{${N}}{k}`, v: n => [n * (n + 1) * 2 ** (n - 2), 1], lit: 'n(n+1)2^{n-2}', py: 'k**2*binomial(m,k)', h: '$k^2=k(k-1)+k$, puis $k(k-1)\\binom{n}{k}=n(n-1)\\binom{n-2}{k-2}$', lo: 3, hi: 6 },
  { s: N => `(${N}-k)\\binom{${N}}{k}`, v: n => [n * 2 ** (n - 1), 1], lit: 'n2^{n-1}', py: '(m-k)*binomial(m,k)', h: '$(n-k)\\binom{n}{k}=n\\binom{n-1}{k}$', lo: 4, hi: 9 },
  { s: N => `(2k+1)\\binom{${N}}{k}`, v: n => [(n + 1) * 2 ** n, 1], lit: '(n+1)2^{n}', py: '(2*k+1)*binomial(m,k)', h: 'séparer en deux sommes, puis $k\\binom{n}{k}=n\\binom{n-1}{k-1}$', lo: 3, hi: 7 },
  { s: N => `k\\binom{${N}}{k}2^{k}`, v: n => [2 * n * 3 ** (n - 1), 1], lit: '2n\\cdot 3^{n-1}', py: 'k*binomial(m,k)*2**k', h: '$k\\binom{n}{k}=n\\binom{n-1}{k-1}$, puis formule du binôme', lo: 3, hi: 5 },
];

export const FAMILIES = [
  { id: '37.G1', c: 37, l: 1, t: 'Quotient de deux coefficients binomiaux', k: 'Simplifier le quotient.', make() {
    const t = ri(0, 9), Q = (u, v) => `\\dfrac{${u}}{${v}}`;
    if (t < 3) {
      // numbers too large to compute both coefficients: only the neighbour relation works
      const [dn, dk, hint] = pick([[0, 1, MOVES[0][1]], [1, 1, MOVES[2][1]], [1, 0, MOVES[4][1]]]);
      const [n, k] = until(() => { const n = ri(10, 40); return [n, ri(2, Math.min(9, n - 3))]; }, ([n, k]) => dn || n !== 2 * k + 1);
      const r = dn ? (dk ? [n + 1, k + 1] : [n + 1, n + 1 - k]) : [n - k, k + 1], inv = !ri(0, 2);
      const [N1, K1, N2, K2] = inv ? [n, k, n + dn, k + dk] : [n + dn, k + dk, n, k];
      return { q: `$${Q(C(N1, K1), C(N2, K2))}$`, a: `$${fl(inv ? fr(r[1], r[0]) : fr(r[0], r[1]))}$`, h: `$${hint}$`,
        chk: zero(`Rational(binomial(${N1},${K1}),binomial(${N2},${K2}))`) };
    }
    // with the same lower index 1 on both sides the quotient is read at sight: k starts at 2 there
    const i = ri(0, QK.length - 1), [u, v, a, expr, n0] = t < 7 ? QK[i](ri([2, 5, 6].includes(i) ? 2 : 1, 4)) : pick(QF);
    return { q: `$${Q(u, v)}$ pour $n\\geqslant ${n0}$`, a: `$${a}$`, h: HFACT,
      chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,m)-(${expr}) for m in range(${n0},${n0 + 7})]` } };
  } },
  { id: '37.G2', c: 37, l: 1, t: 'D’un coefficient binomial à son voisin', make() {
    const i = ri(0, MOVES.length - 1), [n, k, V, n2, k2, a, b, T] = pick(NEIGH[i]);
    return { q: `On donne $${C(n, k)}=${V}$. En déduire $${C(n2, k2)}$.`, a: `$${b === 1 ? a : `\\frac{${a}}{${b}}`}\\times ${V}=${T}$`, h: `$${MOVES[i][1]}$`,
      chk: { k: 'val', f: `lambda ANS: [ANS-binomial(${n2},${k2}), ${V}-binomial(${n},${k})]` } };
  } },
  { id: '37.G3', c: 37, l: 1, t: 'Équation d’inconnue $n$', k: 'Déterminer l’entier naturel $n$.', make() {
    // the check lists every solution below 200 of the equation as it is written
    const sol = (q, n, cond, lo, h) => ({ q, a: `$n=${n}$`, h, chk: { k: 'val', f: `lambda ANS: [m for m in range(${lo},200) if ${cond}]==[ANS]` } });
    const t = pick([0, 0, 1, 1, 2, 3, 3, 4, 5, 6, 7, 8]);
    if (t === 0) {
      const n = ri(5, 21), T = n * (n - 1) / 2;
      if (ri(0, 2)) return sol(`$${C('n', 2)}=${T}$`, n, `binomial(m,2)==${T}`, 0, '$\\binom{n}{2}=\\frac{n(n-1)}{2}$');
      return sol(`$${C('n', 'n-2')}=${T}$ avec $n\\geqslant 2$`, n, `binomial(m,m-2)==${T}`, 2, '$\\binom{n}{n-2}=\\binom{n}{2}=\\frac{n(n-1)}{2}$');
    }
    if (t === 1) {
      const p = ri(1, 6), q = p + ri(1, 7), [u, v] = ri(0, 1) ? [p, q] : [q, p];
      return sol(`$${C('n', u)}=${C('n', v)}$ avec $n\\geqslant ${q}$`, p + q, `binomial(m,${u})==binomial(m,${v})`, q, 'symétrie : $\\binom{n}{p}=\\binom{n}{n-p}$');
    }
    if (t === 2) {
      const n = ri(4, 20), T = n * (n + 1) / 2;
      return sol(`$${C('n', 1)}+${C('n', 2)}=${T}$`, n, `binomial(m,1)+binomial(m,2)==${T}`, 0, '$\\binom{n}{1}+\\binom{n}{2}=\\binom{n+1}{2}=\\frac{n(n+1)}{2}$');
    }
    if (t === 3) {
      const k = ri(1, 4), r = ri(2, 6);
      return sol(`$${C('n', k + 1)}=${r}${C('n', k)}$ avec $n\\geqslant ${k + 1}$`, r * (k + 1) + k, `binomial(m,${k + 1})==${r}*binomial(m,${k})`, k + 1, '$\\binom{n}{k+1}=\\frac{n-k}{k+1}\\binom{n}{k}$');
    }
    if (t === 4) {
      const n = ri(3, 12);
      return sol(`$${C('n', 2)}+${C('n+1', 2)}=${n * n}$`, n, `binomial(m,2)+binomial(m+1,2)==${n * n}`, 0, '$\\binom{n}{2}+\\binom{n+1}{2}=\\frac{n(n-1)+(n+1)n}{2}$');
    }
    if (t === 5) {
      const n = ri(5, 10), T = n * (n - 1) * (n - 2) / 6;
      return sol(`$${C('n', 3)}=${T}$`, n, `binomial(m,3)==${T}`, 0, '$\\binom{n}{3}=\\frac{n(n-1)(n-2)}{6}$ : chercher trois entiers consécutifs');
    }
    if (t === 6) {
      const n = ri(4, 12), T = 1 + n * (n + 1) / 2;
      return sol(`$${C('n', 0)}+${C('n', 1)}+${C('n', 2)}=${T}$`, n, `binomial(m,0)+binomial(m,1)+binomial(m,2)==${T}`, 0, '$\\binom{n}{1}+\\binom{n}{2}=\\frac{n(n+1)}{2}$');
    }
    if (t === 7) {
      const k = ri(2, 5), r = ri(2, 6);
      return sol(`$${C('n', k)}=${r}${C('n-1', k - 1)}$ avec $n\\geqslant ${k}$`, r * k, `binomial(m,${k})==${r}*binomial(m-1,${k - 1})`, k, '$\\binom{n}{k}=\\frac{n}{k}\\binom{n-1}{k-1}$');
    }
    const k = ri(2, 7);
    return sol(`$${C('n', k)}=2${C('n-1', k)}$ avec $n\\geqslant ${k + 1}$`, 2 * k, `binomial(m,${k})==2*binomial(m-1,${k})`, k + 1, '$\\binom{n}{k}=\\frac{n}{n-k}\\binom{n-1}{k}$');
  } },
  { id: '37.G4', c: 37, l: 1, t: 'Développer avec le triangle de Pascal', k: 'Développer.', make() {
    const t = pick([0, 0, 0, 1, 2, 2, 3, 4]);
    const row = n => range(0, n).map(j => binom(n, j));
    if (t <= 1) {
      // (ux+v)^n, written and expanded by decreasing or increasing powers
      const [n, u, v] = t === 0 ? [4, ...pick([[1, 1], [1, -1], [1, 2], [1, -2], [1, 3], [1, -3], [-1, 1], [-1, 2], [-1, 3], [2, 1], [2, -1], [3, 1], [3, -1], [-2, 1], [-3, 1]])]
        : [pick([5, 6]), ...pick([[1, 1], [1, -1], [-1, 1]])];
      const asc = u < 0 || (v === 1 && !ri(0, 2)), c = row(n).map((b, j) => b * u ** j * v ** (n - j));   // c[j]: coefficient of x^j
      const order = asc ? range(0, n) : range(0, n).reverse();
      return { q: `$(${asc ? sum([[v, ''], [u, 'x']]) : sum([[u, 'x'], [v, '']])})^{${n}}$`, a: `$${sum(order.map(j => [c[j], pw('x', j)]))}$`,
        h: `ligne $${n}$ du triangle de Pascal`, chk: zero(`expand((${u}*x+(${v}))**${n})`) };
    }
    if (t === 2) {
      // two letters
      const [X, Y] = pick([['a', 'b'], ['x', 'y']]), [n, u, v] = pick([[4, 1, 1], [4, 1, -1], [5, 1, 1], [5, 1, -1], [6, 1, 1], [6, 1, -1], [4, 1, 2], [4, 1, -2], [4, 2, 1], [4, 2, -1]]);
      const terms = row(n).map((b, j) => [b * u ** (n - j) * v ** j, pw(X, n - j) + pw(Y, j)]);
      return { q: `$(${sum([[u, X], [v, Y]])})^{${n}}$`, a: `$${sum(terms)}$`, h: `ligne $${n}$ du triangle de Pascal`, chk: zero(`expand((${u}*${X}+(${v})*${Y})**${n})`) };
    }
    if (t === 3) {
      // (x + c/x)^n
      const [n, c] = pick([[4, 1], [4, -1], [5, 1], [5, -1], [6, 1], [4, 2], [4, -2]]);
      const inner = `x${c < 0 ? '-' : '+'}\\frac{${Math.abs(c)}}{x}`;
      return { q: `$\\left(${inner}\\right)^{${n}}$`, a: `$${join(row(n).map((b, j) => laurent(b * c ** j, n - 2 * j)))}$`, h: `ligne $${n}$ du triangle de Pascal`, chk: zero(`expand((x+(${c})/x)**${n})`) };
    }
    // (x^2 + c)^n and (c + x^2)^n
    const [n, c, asc] = pick([[4, 1, 0], [4, -1, 0], [4, 1, 1], [4, -1, 1], [5, 1, 1], [5, -1, 1], [5, 1, 0], [5, -1, 0], [4, 2, 0], [4, -2, 0]]);
    const s = asc ? Math.sign(c) : 1, w = asc ? 1 : c;   // (1 + s x^2)^n or (x^2 + w)^n
    const terms = asc ? row(n).map((b, j) => [b * s ** j, pw('x', 2 * j)]) : row(n).map((b, j) => [b * w ** j, pw('x', 2 * (n - j))]);
    return { q: `$(${asc ? sum([[1, ''], [s, 'x^{2}']]) : sum([[1, 'x^{2}'], [w, '']])})^{${n}}$`, a: `$${sum(terms)}$`, h: `ligne $${n}$ du triangle de Pascal`,
      chk: zero(asc ? `expand((1+(${s})*x**2)**${n})` : `expand((x**2+(${w}))**${n})`) };
  } },
  { id: '37.G5', c: 37, l: 1, t: 'Sommes numériques : reconnaître un binôme', make() {
    const t = pick([0, 0, 1, 1, 2, 3, 3, 4, 4, 5, 5, 6]), S = (lo, hi) => `\\sum_{k=${lo}}^{${hi}}`;
    if (t === 0) {
      const [n, a] = until(() => [ri(3, 9), pick([2, 2, 3, 3, 4, 5, 9, -2, -3, -3, -4, -1])], ([n, a]) => small((1 + a) ** n));
      return { q: `$${S(0, n)}${C(n, 'k')}${pn(a, 'k')}$`, a: `$${(1 + a) ** n}$`, h: 'formule du binôme : $\\sum_{k=0}^{n}\\binom{n}{k}a^k=(1+a)^n$',
        chk: zero(`sum(binomial(${n},k)*(${a})**k for k in range(${n + 1}))`) };
    }
    if (t === 1) {
      const [n, a, b] = until(() => [ri(3, 7), pick([-3, -2, -1, 2, 3, 4, 5]), pick([-3, -2, 2, 3, 4, 5])], ([n, a, b]) => a + b !== 0 && a !== b && small((a + b) ** n));
      return { q: `$${S(0, n)}${C(n, 'k')}${pn(a, 'k')}\\,${pn(b, `${n}-k`)}$`, a: `$${(a + b) ** n}$`, h: 'formule du binôme : $\\sum_{k=0}^{n}\\binom{n}{k}a^kb^{n-k}=(a+b)^n$',
        chk: zero(`sum(binomial(${n},k)*(${a})**k*(${b})**(${n}-k) for k in range(${n + 1}))`) };
    }
    if (t === 2) {
      // a fraction to the power k
      const [n, p, q] = until(() => [ri(2, 5), ...pick([[1, 2], [-1, 2], [1, 3], [-1, 3], [2, 3], [-2, 3], [1, 4], [-1, 4], [3, 4], [-3, 4]])], ([n, p, q]) => Math.abs(q + p) ** n <= 1024 && q ** n <= 1024);
      const body = p === 1 ? `\\frac{1}{${q}^{k}}` : `\\left(${fl([p, q])}\\right)^{k}`;
      return { q: `$${S(0, n)}${C(n, 'k')}${body}$`, a: `$${fl(fr((q + p) ** n, q ** n))}$`, h: 'formule du binôme : $\\sum_{k=0}^{n}\\binom{n}{k}a^k=(1+a)^n$',
        chk: zero(`sum(binomial(${n},k)*Rational(${p},${q})**k for k in range(${n + 1}))`) };
    }
    if (t === 3) {
      // a binomial already expanded: 1 + n·c + ... + c^n, by increasing or decreasing powers of c, signs alternating or not
      const [n, c, s, desc] = until(() => [ri(3, 5), pick([2, 3, 4, 5, 9]), pick([1, -1]), ri(0, 1)], ([n, c, s, desc]) => Math.abs((desc ? c + s : 1 + s * c) ** n) <= 1300);
      const js = desc ? range(0, n).reverse() : range(0, n);
      const term = (j, sg) => (sg < 0 ? '-' : '') + (j === 0 ? '1' : (j === n ? '' : `${binom(n, j)}\\times `) + pw(String(c), j));
      const sg = j => (desc ? s ** (n - j) : s ** j);
      return { q: `$${join(js.map(j => term(j, sg(j))))}$`, a: `$${(desc ? c + s : 1 + s * c) ** n}$`, h: `les coefficients sont ceux d’une ligne du triangle de Pascal : c’est un $(a+b)^{${n}}$ développé`,
        chk: zero(js.map(j => `(${sg(j)})*${binom(n, j)}*${c}**${j}`).join('+')) };
    }
    if (t === 4) {
      // a term is missing at one end (or at both)
      const f = ri(0, 3);
      // without the last term, two powers are needed: they stay small
      const [n, a] = until(() => [ri(4, 9), f < 2 ? pick([1, 2, 2, 3, -2, -3]) : 1], ([n, a]) => small((1 + a) ** n) && (f !== 1 || (a !== 1 && Math.abs(a) ** n <= 256)));
      const [lo, hi, v] = [[1, n, (1 + a) ** n - 1], [0, n - 1, (1 + a) ** n - a ** n], [1, n - 1, 2 ** n - 2], [2, n, 2 ** n - 1 - n]][f];
      return { q: `$${S(lo, hi)}${C(n, 'k')}${pn(a, 'k')}$`, a: `$${v}$`, h: 'ajouter ce qui manque pour reconnaître la formule du binôme, puis le retrancher',
        chk: zero(`sum(binomial(${n},k)*(${a})**k for k in range(${lo},${hi + 1}))`) };
    }
    if (t === 5) {
      // even or odd indices only
      const n = ri(5, 11), par = ri(0, 1), ks = range(0, n).filter(j => j % 2 === par);
      const q = n <= 9 && ri(0, 1) ? ks.map(j => C(n, j)).join('+') : `${S(0, ks.length - 1)}${C(n, par ? '2k+1' : '2k')}`;
      return { q: `$${q}$`, a: `$${2 ** (n - 1)}$`, h: 'développer $(1+1)^n$ et $(1-1)^n$ : les indices pairs et les indices impairs ont la même somme',
        chk: zero(`sum(binomial(${n},j) for j in range(${par},${n + 1},2))`) };
    }
    // half of a line of odd index
    const n = pick([7, 9, 11]), [lo, hi] = ri(0, 1) ? [0, (n - 1) / 2] : [(n + 1) / 2, n];
    return { q: `$${S(lo, hi)}${C(n, 'k')}$`, a: `$${2 ** (n - 1)}$`, h: 'symétrie $\\binom{n}{k}=\\binom{n}{n-k}$ : c’est la moitié de la ligne',
      chk: zero(`sum(binomial(${n},k) for k in range(${lo},${hi + 1}))`) };
  } },
  { id: '37.G6', c: 37, l: 1, t: 'Chemins d’un arbre : compter les succès',
    k: 'Une épreuve à deux issues (succès, échec) est répétée $n$ fois ; l’expérience est représentée par un arbre. Donner le nombre de chemins demandé.', make() {
    // [chemins…, answer before its value, value, Python test on a path w (1 = success), hint]; every count is checked by listing the 2^n paths
    const t = pick([0, 0, 1, 2, 3, 4, 4, 4, 5, 5, 6, 7, 8, 9]);
    const n = t === 6 ? pick([4, 6, 8, 10]) : t === 7 ? ri(4, 9) : ri(5, 10), p = ri(2, n - 2), j = pick([1, 2, 2]), e = ri(0, 1), f = ri(0, 2);
    const p3 = ri(3, n - 2), p8 = ri(2, n - 3), end = e ? 'première' : 'dernière', few = `1+${n}${j === 2 ? `+${C(n, 2)}` : ''}`;
    const HPLACE = 'choisir les épreuves qui donnent un succès', HFIX = 'les épreuves imposées sont fixées : placer les succès restants parmi les autres épreuves';
    const [cond, expr, v, test, h] = [
      () => [`comportant exactement $${p}$ succès`, C(n, p), binom(n, p), `sum(w)==${p}`, HPLACE],
      () => [`comportant au plus $${j}$ succès`, few, 1 + n + (j === 2 ? binom(n, 2) : 0), `sum(w)<=${j}`, 'ajouter les nombres de chemins à $0$, $1$, … succès'],
      () => [`comportant au moins $${n - j}$ succès`, few, 1 + n + (j === 2 ? binom(n, 2) : 0), `sum(w)>=${n - j}`, 'compter plutôt les échecs, peu nombreux'],
      () => [['comportant au moins un succès', `2^{${n}}-1`, 2 ** n - 1, 'sum(w)>=1'], ['comportant au moins deux succès', `2^{${n}}-1-${n}`, 2 ** n - 1 - n, 'sum(w)>=2'],
        ['comportant au moins un succès et au moins un échec', `2^{${n}}-2`, 2 ** n - 2, '0<sum(w)<len(w)']][f].concat('passer au contraire : l’arbre a $2^n$ chemins'),
      () => [e || ri(0, 1) ? `comportant exactement $${p}$ succès, dont un à la ${end} épreuve` : `dont le ${ORD[p]} succès a lieu à la dernière épreuve`,
        C(n - 1, p - 1), binom(n - 1, p - 1), `sum(w)==${p} and w[${e ? 0 : -1}]==1`, HFIX],
      () => [`comportant exactement $${p}$ succès et un échec à la ${end} épreuve`, C(n - 1, p), binom(n - 1, p), `sum(w)==${p} and w[${e ? 0 : -1}]==0`, HFIX],
      () => ['comportant autant de succès que d’échecs', C(n, n / 2), binom(n, n / 2), '2*sum(w)==len(w)', HPLACE],
      () => ['comportant strictement plus de succès que d’échecs', n % 2 ? `\\frac{2^{${n}}}{2}` : `\\frac{2^{${n}}-${C(n, n / 2)}}{2}`, n % 2 ? 2 ** (n - 1) : (2 ** n - binom(n, n / 2)) / 2,
        '2*sum(w)>len(w)', 'symétrie succès-échec : retirer les chemins à égalité, s’il y en a, puis prendre la moitié'],
      () => [`comportant exactement $${p8}$ succès, la première et la dernière épreuve étant des échecs`, C(n - 2, p8), binom(n - 2, p8), `sum(w)==${p8} and w[0]==0 and w[-1]==0`, HFIX],
      () => [`comportant exactement $${p3}$ succès, les deux premières épreuves étant des succès`, C(n - 2, p3 - 2), binom(n - 2, p3 - 2), `sum(w)==${p3} and w[0]==1 and w[1]==1`, HFIX],
    ][t]();
    return { q: `$n=${n}$ : chemins ${cond}`, a: `$${expr}=${v}$`, h, chk: zero(`sum(1 for w in product((0,1),repeat=${n}) if ${test})`) };
  } },
  { id: '37.G7', c: 37, l: 2, t: 'Coefficient d’un développement : exposants à ajuster', make() {
    const t = pick([0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4]), what = m => (m === 0 ? 'Terme constant de' : `Coefficient de $${pw('x', m)}$ dans`);
    const frac = (a, den) => `${a < 0 ? '-' : '+'}\\frac{${Math.abs(a)}}{${den}}`;
    const HGEN = 'terme général $\\binom{n}{k}u^{k}v^{n-k}$ : choisir $k$ pour que l’exposant de $x$ soit le bon';
    if (t === 0) {
      // (x^2 + a/x)^n or (x + a/x^2)^n: j factors come from the first term
      const [n, a, B, j, m, v] = until(() => {
        const n = ri(3, 7), a = pick([1, 1, 2, -1, -2, 3]), B = ri(0, 1), j = ri(1, n - 1);
        return [n, a, B, j, B ? 3 * j - 2 * n : 3 * j - n, binom(n, j) * a ** (n - j)];
      }, ([, , , , m, v]) => m >= 0 && Math.abs(v) <= 1000);
      return { q: `${what(m)} $\\left(${B ? 'x' : 'x^{2}'}${frac(a, B ? 'x^{2}' : 'x')}\\right)^{${n}}$`, a: `$${v}$`, h: HGEN,
        chk: zero(`expand((${B ? 'x' : 'x**2'}+(${a})/${B ? 'x**2' : 'x'})**${n}).coeff(x,${m})`) };
    }
    if (t === 1) {
      const n = ri(4, 8), j = ri(1, n - 1), sw = ri(0, 1);
      return { q: `${what(2 * j)} $${sw ? `(x+1)^{${n}}(x-1)^{${n}}` : `(1+x)^{${n}}(1-x)^{${n}}`}$`, a: `$${binom(n, j) * (-1) ** (sw ? n - j : j)}$`,
        h: sw ? '$(x+1)(x-1)=x^2-1$' : '$(1+x)(1-x)=1-x^2$', chk: zero(`expand(${sw ? `(x+1)**${n}*(x-1)**${n}` : `(1+x)**${n}*(1-x)**${n}`}).coeff(x,${2 * j})`) };
    }
    if (t === 2) {
      const [n, a, b, p, j, v] = until(() => {
        const n = ri(4, 7), a = pick([1, 1, 2]), b = pick([1, 2, -1, -2, 3]), j = ri(1, n - 1);
        return [n, a, b, pick([2, 3]), j, binom(n, j) * b ** j * a ** (n - j)];
      }, ([n, a, b, , j, v]) => gcd(a, b) === 1 && Math.abs(v) <= 1000 && !(a === 1 && Math.abs(b) === 1 && (j === 1 || j === n - 1)));   // not a bare ±n
      return { q: `${what(p * j)} $(${sum([[a, ''], [b, pw('x', p)]])})^{${n}}$`, a: `$${v}$`, h: `terme général $\\binom{n}{k}a^{n-k}\\left(bx^{${p}}\\right)^{k}$`,
        chk: zero(`expand((${a}+(${b})*x**${p})**${n}).coeff(x,${p * j})`) };
    }
    if (t === 3) {
      const [n, u, v, k, w] = until(() => {
        const n = ri(4, 8), u = pick([1, 1, 2, 3]), v = pick([1, -1, 2, -2, 3]), k = ri(2, n - 1);
        return [n, u, v, k, u * binom(n, k) + v * binom(n, k - 1)];
      }, ([, u, v, , w]) => u !== v && gcd(u, v) === 1 && w !== 0 && Math.abs(w) <= 500);   // u = v would be a plain (1+x)^(n+1)
      return { q: `${what(k)} $(${sum([[u, ''], [v, 'x']])})(1+x)^{${n}}$`, a: `$${w}$`, h: `deux produits donnent $${pw('x', k)}$ : la constante du premier facteur par le terme en $${pw('x', k)}$ du second, son terme en $x$ par le terme en $${pw('x', k - 1)}$`,
        chk: zero(`expand((${u}+(${v})*x)*(1+x)**${n}).coeff(x,${k})`) };
    }
    // (x + a/x)^n, a coefficient other than the constant term
    const [n, a, m, v] = until(() => {
      const n = ri(4, 8), a = pick([1, -1, 2, -2, 3]), j = ri(1, n - 1);
      return [n, a, 2 * j - n, binom(n, j) * a ** (n - j)];
    }, ([, , m, v]) => m >= 1 && Math.abs(v) <= 1000);
    return { q: `${what(m)} $\\left(x${frac(a, 'x')}\\right)^{${n}}$`, a: `$${v}$`, h: HGEN, chk: zero(`expand((x+(${a})/x)**${n}).coeff(x,${m})`) };
  } },
  { id: '37.G8', c: 37, l: 2, t: 'Sommes binomiales pondérées', make() {
    const w = pick(WSUM);
    if (w.lit && !ri(0, 2)) {
      return { q: `$\\sum_{k=0}^{n}${w.s('n')}$ pour $n\\geqslant 2$`, a: `$${w.lit}$`, h: w.h,
        chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,m)-sum(${w.py} for k in range(m+1)) for m in range(2,9)]` } };
    }
    const N = ri(w.lo, w.hi);
    return { q: `$\\sum_{k=0}^{${N}}${w.s(N)}$`, a: `$${fl(w.v(N))}$`, h: w.h, chk: { k: 'val', f: `lambda ANS: [ANS-sum(${w.py} for k in range(m+1)) for m in [${N}]]` } };
  } },
  { id: '37.G9', c: 37, l: 2, t: 'Formule de Vandermonde, somme en colonne', make() {
    const t = pick([0, 1, 1, 2, 2, 3, 3, 4]);
    const HV = 'formule de Vandermonde : $\\sum_{k=0}^{r}\\binom{m}{k}\\binom{n}{r-k}=\\binom{m+n}{r}$', HC = 'somme en colonne : $\\sum_{k=p}^{n}\\binom{k}{p}=\\binom{n+1}{p+1}$';
    if (t === 0) {
      const n = ri(3, 6);
      return { q: `$\\sum_{k=0}^{${n}}${C(n, 'k')}^{2}$`, a: `$${C(2 * n, n)}=${binom(2 * n, n)}$`, h: 'formule de Vandermonde : $\\sum_{k=0}^{n}\\binom{n}{k}^2=\\binom{2n}{n}$',
        chk: zero(`sum(binomial(${n},k)**2 for k in range(${n + 1}))`) };
    }
    if (t === 1) {
      const [m, n, r] = until(() => [ri(3, 6), ri(3, 6), ri(2, 4)], ([m, n, r]) => r <= Math.min(m, n) && m !== n);
      return { q: `$\\sum_{k=0}^{${r}}${C(m, 'k')}${C(n, `${r}-k`)}$`, a: `$${C(m + n, r)}=${binom(m + n, r)}$`, h: HV,
        chk: zero(`sum(binomial(${m},k)*binomial(${n},${r}-k) for k in range(${r + 1}))`) };
    }
    if (t === 4) {
      // a diagonal of the triangle: a column after the symmetry
      const p = pick([2, 3]), m = ri(3, 5);
      return { q: `$\\sum_{k=0}^{${m}}${C(`k+${p}`, 'k')}$`, a: `$${C(p + m + 1, p + 1)}=${binom(p + m + 1, p + 1)}$`, h: `symétrie : $\\binom{k+${p}}{k}=\\binom{k+${p}}{${p}}$ ; puis ${HC}`,
        chk: zero(`sum(binomial(k+${p},k) for k in range(${m + 1}))`) };
    }
    const p = pick([2, 3, 4]), n = ri(p + (t === 3 ? 4 : 3), 10), v = binom(n + 1, p + 1);
    const chk = zero(`sum(binomial(k,${p}) for k in range(${p},${n + 1}))`), a = `$${C(n + 1, p + 1)}=${v}$`;
    if (t === 2) return { q: `$\\sum_{k=${p}}^{${n}}${C('k', p)}$`, a, h: HC, chk };
    return { q: `$${C(p, p)}+${C(p + 1, p)}+${C(p + 2, p)}+\\dots+${C(n, p)}$`, a, h: HC, chk };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
