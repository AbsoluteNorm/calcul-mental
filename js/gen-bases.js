// Generated families for chapters 17 to 30: the basics of calculation (fractions, powers, radicals,
// usual functions, complex numbers, sums, arithmetic, series, permutations, euclidean geometry,
// functions of two variables), on the themes of a first-year calculation workbook. Every statement
// is drawn at random and written for this app. Same contract as js/gen.js: make() returns
// { q, a, h?, chk }, and chk is read by tools/verify_gen.py only (one check, or a list of checks).
// Ids are stored in the user's history: never renumber or reuse one.
import { ri, pick, nz, gcd, until, rmat, shuffled, mat, fr, fl, fsum, sum, psum, pw, poly, pn, lnq, cplx,
  radd, rmul, rdiv, fact, py, fpy, ppy, zero, S10 } from './gen.js';

const lcm = (a, b) => a / gcd(a, b) * b;
const R = (n, d = 1) => `Rational(${n},${d})`;
const pm = v => (v < 0 ? '-' : '+');
const frac = (n, d) => `\\frac{${n}}{${d}}`;
// n = k²·m with m square-free
const sqf = n => { let k = 1; for (let d = 2; d * d <= n; d++) while (n % (d * d) === 0) { n /= d * d; k *= d; } return [k, n]; };
const rt = m => (m === 1 ? '' : `\\sqrt{${m}}`);
// (integer terms)/D, reduced: "3+2√2", "(√6−√2)/4", "−(1+√3)/2"
function over(terms, D = 1, ord = psum) {
  terms = terms.filter(([c]) => c);
  if (!terms.length) return '0';
  if (D < 0) { D = -D; terms = terms.map(([c, b]) => [-c, b]); }
  const g = terms.reduce((g, [c]) => gcd(g, c), D);
  terms = terms.map(([c, b]) => [c / g, b]); D /= g;
  if (D === 1) return ord(terms);
  const neg = terms.every(([c]) => c < 0);
  if (neg) terms = terms.map(([c, b]) => [-c, b]);
  return `${neg ? '-' : ''}\\frac{${ord(terms)}}{${D}}`;
}
// c·√n/D, reduced
const root = (c, n, D = 1) => { const [k, m] = sqf(n); return over([[c * k, rt(m)]], D); };
// ax+b
const L = (a, b, v = 'x') => poly([b, a], v);
// product of factors ax+b: integer content in front, equal factors gathered
function linprod(F, v = 'x') {
  let K = 1;
  const m = new Map();
  for (let [a, b] of F) {
    let g = gcd(a, b) || 1;
    if (a < 0 || (a === 0 && b < 0)) g = -g;
    K *= g; a /= g; b /= g;
    if (a) m.set(a + ',' + b, (m.get(a + ',' + b) || 0) + 1);
  }
  let s = '';
  for (const [key, e] of [...m].sort((p, q) => (q[0] === '1,0') - (p[0] === '1,0'))) { const [a, b] = key.split(',').map(Number); s += (a === 1 && b === 0 ? v : `(${L(a, b, v)})`) + (e > 1 ? `^${e}` : ''); }
  return s ? (K === 1 ? '' : K === -1 ? '-' : K) + s : String(K);
}
// (Ax+B)/den with the content of the numerator pulled out and the sign in front
function linfrac(A, B, den) {
  if (!A) return `${B < 0 ? '-' : ''}\\frac{${Math.abs(B)}}{${den}}`;
  const g = gcd(A, B), s = A < 0 ? -1 : 1, inner = L(s * A / g, s * B / g);
  return `${s < 0 ? '-' : ''}\\frac{${g === 1 ? inner : `${g}(${inner})`}}{${den}}`;
}

// kπ/d as an angle: "π/6", "-5π/4", "2π"
const ang = (k, d = 1) => { const [n, m] = fr(k, d), u = Math.abs(n); return !n ? '0' : (n < 0 ? '-' : '') + (m === 1 ? `${u === 1 ? '' : u}\\pi` : `\\frac{${u === 1 ? '' : u}\\pi}{${m}}`); };
const app = (fn, arg) => `\\${fn}${arg.startsWith('-') ? `\\left(${arg}\\right)` : ' ' + arg}`;
const mod = (a, m) => ((a % m) + m) % m;
// exact values at jπ/12
const CP = ['1', '\\frac{\\sqrt{6}+\\sqrt{2}}{4}', '\\frac{\\sqrt{3}}{2}', '\\frac{\\sqrt{2}}{2}', '\\frac{1}{2}', '\\frac{\\sqrt{6}-\\sqrt{2}}{4}', '0'];
const CN = ['-1', '-\\frac{\\sqrt{6}+\\sqrt{2}}{4}', '-\\frac{\\sqrt{3}}{2}', '-\\frac{\\sqrt{2}}{2}', '-\\frac{1}{2}', '\\frac{\\sqrt{2}-\\sqrt{6}}{4}', '0'];
const TP = ['0', '2-\\sqrt{3}', '\\frac{\\sqrt{3}}{3}', '1', '\\sqrt{3}', '2+\\sqrt{3}'], TN = ['0', '\\sqrt{3}-2', '-\\frac{\\sqrt{3}}{3}', '-1', '-\\sqrt{3}', '-2-\\sqrt{3}'];
const cosT = j => { j = mod(j, 24); if (j > 12) j = 24 - j; return j <= 6 ? CP[j] : CN[12 - j]; };
const sinT = j => cosT(j - 6);
const tanT = j => { j = mod(j, 12); return j < 6 ? TP[j] : j === 6 ? null : TN[12 - j]; };
const TRIG = { cos: cosT, sin: sinT, tan: tanT };
// cos(jπ/12) as [c, m, d] = c√m/d, for j a multiple of 2 or 3
const cosV = j => { j = mod(j, 24); if (j > 12) j = 24 - j; const v = { 0: [1, 1, 1], 2: [1, 3, 2], 3: [1, 2, 2], 4: [1, 1, 2], 6: [0, 1, 1] }; return j <= 6 ? v[j] : [-v[12 - j][0], v[12 - j][1], v[12 - j][2]]; };
// (n/d)·√m, times i on request: "3", "√3/2", "2i√3", "(√3/2)i"
function surd([n, d], m, imag = false) {
  const u = Math.abs(n), s = n < 0 ? '-' : '';
  if (d === 1) return s + (u === 1 && (m > 1 || imag) ? '' : u) + (imag ? 'i' : '') + rt(m);
  return `${s}\\frac{${u === 1 && m > 1 ? '' : u}${rt(m)}}{${d}}${imag ? 'i' : ''}`;
}
const HYP = { ch: 'cosh', sh: 'sinh', th: 'tanh' };
// [LaTeX, sympy, coefficient of cos x, coefficient of sin x]
const ASSOC = [
  ['\\cos(\\pi-x)', 'cos(pi-x)', -1, 0], ['\\cos(\\pi+x)', 'cos(pi+x)', -1, 0], ['\\cos(-x)', 'cos(-x)', 1, 0],
  ['\\sin(\\pi-x)', 'sin(pi-x)', 0, 1], ['\\sin(\\pi+x)', 'sin(pi+x)', 0, -1], ['\\sin(-x)', 'sin(-x)', 0, -1],
  ['\\cos\\left(\\frac{\\pi}{2}-x\\right)', 'cos(pi/2-x)', 0, 1], ['\\cos\\left(\\frac{\\pi}{2}+x\\right)', 'cos(pi/2+x)', 0, -1],
  ['\\sin\\left(\\frac{\\pi}{2}-x\\right)', 'sin(pi/2-x)', 1, 0], ['\\sin\\left(\\frac{\\pi}{2}+x\\right)', 'sin(pi/2+x)', 1, 0],
  ['\\cos\\left(x-\\frac{\\pi}{2}\\right)', 'cos(x-pi/2)', 0, 1], ['\\sin\\left(x-\\frac{\\pi}{2}\\right)', 'sin(x-pi/2)', -1, 0],
  ['\\cos\\left(\\frac{3\\pi}{2}-x\\right)', 'cos(3*pi/2-x)', 0, -1], ['\\sin\\left(\\frac{3\\pi}{2}+x\\right)', 'sin(3*pi/2+x)', -1, 0],
  ['\\cos(x+3\\pi)', 'cos(x+3*pi)', -1, 0], ['\\sin(x-5\\pi)', 'sin(x-5*pi)', 0, -1],
];

const P23 = { 2: [1, 0], 3: [0, 1], 4: [2, 0], 6: [1, 1], 8: [3, 0], 9: [0, 2], 12: [2, 1], 18: [1, 2], 24: [3, 1], 27: [0, 3], 36: [2, 2] };

const binom = (n, k) => { let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); };
// integers given by their exponents on the first primes
const PRIMES = [2, 3, 5, 7, 11, 13];
const primeVal = E => E.reduce((v, e, i) => v * PRIMES[i] ** e, 1);
const primeTex = E => E.map((e, i) => (e ? pw(String(PRIMES[i]), e) : '')).filter(Boolean).join('\\times ');
// permutations of 1..n, as the list of images
const perm = n => shuffled(Array.from({ length: n }, (_, i) => i + 1));
const two = s => mat([s.map((_, i) => i + 1), s]);
function cycles(s) {
  const seen = new Set(), C = [];
  s.forEach((img, i) => {
    if (seen.has(i + 1) || img === i + 1) return;
    const c = [];
    for (let v = i + 1; !seen.has(v); v = s[v - 1]) { seen.add(v); c.push(v); }
    C.push(c);
  });
  return C;
}
const cycTex = C => (C.length ? C.map(c => `(${c.join('\\ ')})`).join('') : '\\mathrm{id}');
const dot = (u, v) => u.reduce((s, c, i) => s + c * v[i], 0);
const vec = u => `(${u.join(',')})`;
// polynomials in x and y, as lists of terms [coefficient, degree in x, degree in y]
const P2 = T => sum(T.map(([c, i, j]) => [c, pw('x', i) + pw('y', j)]));
const P2py = T => T.map(([c, i, j]) => `(${c})*x**${i}*y**${j}`).join('+') || '0';
const dP = (T, v) => T.map(([c, i, j]) => (v === 'x' ? [c * i, i - 1, j] : [c * j, i, j - 1])).filter(t => t[0]);
const ev2 = (T, x0, y0) => T.reduce((s, [c, i, j]) => s + c * x0 ** i * y0 ** j, 0);
const rpoly2 = deg => until(() => {
  const m = new Map();
  for (let k = ri(2, 4); k > 0; k--) { const i = ri(0, deg), j = ri(0, deg - i); if (i + j) m.set(i + ',' + j, [nz(-4, 5), i, j]); }
  return [...m.values()].sort((p, q) => (q[1] + q[2]) - (p[1] + p[2]) || q[1] - p[1]);
}, T => T.length >= 2 && T.some(t => t[1] && t[2]) && T.some(t => t[1] + t[2] >= 2));

export const BASES = [
  // ---------- 17. Fractions et puissances ----------
  { id: '17.G1', c: 17, l: 1, t: 'Somme de fractions', make() {
    const D = [2, 3, 4, 5, 6, 8, 9, 10, 12, 15], k = ri(2, 3);
    const T = until(() => Array.from({ length: k }, (_, i) => { const d = pick(D); return [i && ri(0, 1) ? -1 : 1, until(() => ri(1, d + 2), a => gcd(a, d) === 1), d]; }),
      T => new Set(T.map(t => t[2])).size === k && T.reduce((l, t) => lcm(l, t[2]), 1) <= 60);
    const r = T.reduce((s, [e, a, d]) => radd(s, fr(e * a, d)), [0, 1]);
    return { q: `$${T.map(([e, a, d], i) => (e < 0 ? '-' : i ? '+' : '') + frac(a, d)).join('')}$`, a: `$${fl(r)}$`, chk: zero(T.map(([e, a, d]) => `(${e})*${R(a, d)}`).join('+')) };
  } },
  { id: '17.G2', c: 17, l: 1, t: 'Fraction à étages', make() {
    const term = () => { if (!ri(0, 2)) return [ri(1, 3), 1]; const d = pick([2, 3, 4, 5, 6]); return fr(until(() => ri(1, d + 3), a => gcd(a, d) === 1), d); };
    const side = () => until(() => { const u = term(), v = term(), e = pick([1, -1]); return { u, v, e, val: radd(u, [e * v[0], v[1]]) }; }, s => s.val[0] && (s.u[1] > 1 || s.v[1] > 1));
    const [n, d] = until(() => [side(), side()], ([n, d]) => { const r = rdiv(n.val, d.val); return Math.abs(r[0]) <= 60 && r[1] <= 60; });
    const show = s => `${fl(s.u)}${pm(s.e)}${fl(s.v)}`, expr = s => `(${fpy(s.u)}+(${s.e})*${fpy(s.v)})`;
    return { q: `$\\dfrac{${show(n)}}{${show(d)}}$`, a: `$${fl(rdiv(n.val, d.val))}$`, chk: zero(`${expr(n)}/${expr(d)}`) };
  } },
  { id: '17.G3', c: 17, l: 1, t: 'Simplifier avant de multiplier', make() {
    const [x1, x2, x3, x4, y] = until(() => Array.from({ length: 5 }, () => ri(2, 9)), v => v[3] !== v[4] && new Set(v).size >= 4);
    const A = x1 * x2, B = x3 * x4, C = x1 * x3, D = x2 * y, [n1, n2] = shuffled([A, B]), [d1, d2] = shuffled([C, D]);
    return { q: `$\\dfrac{${n1}\\times ${n2}}{${d1}\\times ${d2}}$`, a: `$${fl(fr(x4, y))}$`, h: 'décomposer chaque facteur et simplifier avant de multiplier', chk: zero(R(A * B, C * D)) };
  } },
  { id: '17.G4', c: 17, l: 1, t: 'Écrire sous la forme $2^n\\cdot 3^p$', k: 'Écrire sous la forme $2^n\\cdot 3^p$, avec $n$ et $p$ entiers relatifs.', make() {
    const tot = F => F.reduce(([n, p], [b, e, top]) => [n + (top ? e : -e) * P23[b][0], p + (top ? e : -e) * P23[b][1]], [0, 0]);
    const F = until(() => shuffled(Object.keys(P23).map(Number)).slice(0, 4).map((b, i) => [b, nz(-2, 3), i < 2]), F => { const [n, p] = tot(F); return (n || p) && Math.abs(n) <= 8 && Math.abs(p) <= 8; });
    const [n, p] = tot(F), show = L => L.map(([b, e]) => (e === 1 ? b : `${b}^{${e}}`)).join('\\cdot ');
    const parts = [[2, n], [3, p]].filter(v => v[1]).map(([b, e]) => (e === 1 ? b : `${b}^{${e}}`));
    return { q: `$\\dfrac{${show(F.slice(0, 2))}}{${show(F.slice(2))}}$`, a: `$${parts.join('\\cdot ')}$`, h: 'tout décomposer en puissances de $2$ et de $3$',
      chk: zero(F.map(([b, e, top]) => `Rational(${b})**(${top ? e : -e})`).join('*')) };
  } },
  { id: '17.G5', c: 17, l: 1, t: 'Règles sur les exposants', k: 'Écrire sous la forme $a^n$, avec $n$ entier relatif.', make() {
    const B = pick(['10', '2', '3', '5', 'x', 'a']), P = e => (e === 1 ? B : `${B}^{${e}}`);
    const m = until(() => nz(-4, 5), v => v !== 1), p = until(() => nz(-3, 3), v => v !== 1), q = nz(-6, 7), s = pick([1, 1, 2, -1]), r = until(() => nz(-5, 6), v => s === 1 || v !== 1);
    const k = m * p + q - r * s;
    return { q: `$\\dfrac{(${P(m)})^{${p}}\\cdot ${P(q)}}{${s === 1 ? P(r) : `(${P(r)})^{${s}}`}}$`, a: `$${k ? P(k) : '1'}$`,
      chk: zero(`(B**(${m}))**(${p})*B**(${q})/(B**(${r}))**(${s})`.replaceAll('B', /\d/.test(B) ? `Rational(${B})` : B)) };
  } },
  { id: '17.G6', c: 17, l: 2, t: 'Quotient de sommes de puissances', make() {
    const a = pick([2, 3, 5]), m = ri(8, 40), [p, q] = until(() => [ri(1, 3), ri(1, 3)], ([p, q]) => p !== q && a ** Math.max(p, q) <= 30), s1 = pick([1, -1]), s2 = pick([1, -1]);
    const side = (e, s) => `${a}^{${m + e}}${pm(s)}${a}^{${m}}`;
    return { q: `$\\dfrac{${side(p, s1)}}{${side(q, s2)}}$`, a: `$${fl(fr(a ** p + s1, a ** q + s2))}$`, h: `factoriser par $${a}^{${m}}$`,
      chk: zero(`Rational(${a}**${m + p}+(${s1})*${a}**${m},${a}**${m + q}+(${s2})*${a}**${m})`) };
  } },
  { id: '17.G7', c: 17, l: 2, t: 'Grands nombres : le calcul littéral à la rescousse', make() {
    const N = ri(1001, 9998), a = ri(1, 4), t = ri(0, 5);
    if (t === 0) return { q: `$${N - a}\\times ${N + a}-${N}^2$`, a: `$${-a * a}$`, h: `$(n-${a})(n+${a})=n^2-${a * a}$`, chk: zero(`${N - a}*${N + a}-${N}**2`) };
    if (t === 1) return { q: `$${N}^2-${N - a}\\times ${N + a}$`, a: `$${a * a}$`, h: `$(n-${a})(n+${a})=n^2-${a * a}$`, chk: zero(`${N}**2-${N - a}*${N + a}`) };
    if (t === 2) { const d = ri(1, 3); return { q: `$${N + d}^2-${N}^2$`, a: `$${d * (2 * N + d)}$`, h: '$a^2-b^2=(a-b)(a+b)$', chk: zero(`${N + d}**2-${N}**2`) }; }
    if (t === 3) { const s = pick([1, -1]); return { q: `$\\dfrac{${N}^2-1}{${N + s}}$`, a: `$${N - s}$`, h: '$n^2-1=(n-1)(n+1)$', chk: zero(R(N * N - 1, N + s)) }; }
    if (t === 4) return { q: `$\\dfrac{${N}^2+2\\times ${N}+1}{${N + 1}}$`, a: `$${N + 1}$`, h: '$n^2+2n+1=(n+1)^2$', chk: zero(R(N * N + 2 * N + 1, N + 1)) };
    const b = ri(2, 9);
    return { q: `$\\dfrac{${N}^2-${b * b}}{${N - b}}$`, a: `$${N + b}$`, h: `$n^2-${b * b}=(n-${b})(n+${b})$`, chk: zero(R(N * N - b * b, N - b)) };
  } },

  // ---------- 18. Calcul littéral ----------
  { id: '18.G1', c: 18, l: 1, t: 'Développer un produit ou un carré', make() {
    const a = pick([1, 1, 2, 3, -1, 4, 5]), b = nz(-7, 7), c = pick([1, 2, 3, -1, -2]), d = nz(-7, 7), t = ri(0, 3);
    if (t === 0) return { q: `$(${L(a, b)})^2$`, a: `$${poly([b * b, 2 * a * b, a * a])}$`, chk: zero(`expand((${a}*x+(${b}))**2)`) };
    if (t === 1) { const u = Math.abs(a); return { q: `$(${L(u, b)})(${L(u, -b)})$`, a: `$${poly([-b * b, 0, u * u])}$`, chk: zero(`expand((${u}*x+(${b}))*(${u}*x-(${b})))`) }; }
    return { q: `$(${L(a, b)})(${L(c, d)})$`, a: `$${poly([b * d, a * d + b * c, a * c])}$`, chk: zero(`expand((${a}*x+(${b}))*(${c}*x+(${d})))`) };
  } },
  { id: '18.G2', c: 18, l: 1, t: 'Développer : degré 3', make() {
    const t = ri(0, 2), a = nz(-4, 4), b = nz(-4, 4), c = nz(-4, 4);
    if (t === 0) return { q: `$(${L(1, a)})(${poly([c, b, 1])})$`, a: `$${poly([a * c, c + a * b, a + b, 1])}$`, chk: zero(`expand((x+(${a}))*(x**2+(${b})*x+(${c})))`) };
    if (t === 1) { const [u, v] = until(() => [pick([1, 1, 2, -1, 3]), nz(-4, 4)], ([u, v]) => Math.abs(u * v) <= 6); return { q: `$(${L(u, v)})^3$`, a: `$${poly([v ** 3, 3 * u * v * v, 3 * u * u * v, u ** 3])}$`, chk: zero(`expand((${u}*x+(${v}))**3)`) }; }
    return { q: `$(${L(1, a)})(${L(1, b)})(${L(1, c)})$`, a: `$${poly([a * b * c, a * b + a * c + b * c, a + b + c, 1])}$`, chk: zero(`expand((x+(${a}))*(x+(${b}))*(x+(${c})))`) };
  } },
  { id: '18.G3', c: 18, l: 1, t: 'Factoriser : identités remarquables, somme et produit', k: 'Factoriser.', make() {
    const t = ri(0, 3), a = ri(1, 5), b = nz(-7, 7);
    let c, F;
    if (t === 0) { c = [-b * b, 0, a * a]; F = [[a, -Math.abs(b)], [a, Math.abs(b)]]; }
    else if (t === 1) { c = [b * b, 2 * a * b, a * a]; F = [[a, b], [a, b]]; }
    else if (t === 2) { const p = nz(-8, 8), q = until(() => nz(-8, 8), q => q !== p && q !== -p); c = [p * q, p + q, 1]; F = [[1, p], [1, q]]; }
    else { const p = nz(-5, 5), k = pick([2, 3]), q = until(() => nz(-5, 5), q => gcd(k, q) === 1); c = [p * q, k * p + q, k]; F = [[k, q], [1, p]]; }
    return { q: `$${poly(c)}$`, a: `$${linprod(F)}$`, chk: { k: 'val', f: `lambda ANS: [expand(ANS)-(${ppy(c)}), ANS.is_Mul or ANS.is_Pow]` } };
  } },
  { id: '18.G4', c: 18, l: 2, t: 'Factoriser : facteur commun, différence de deux carrés', k: 'Factoriser.', make() {
    const lin = () => [pick([1, 1, 2, 3]), nz(-5, 5)], P = f => `(${f[0]}*x+(${f[1]}))`;
    if (ri(0, 1)) {
      const e = pick([1, -1]), [f, g, h] = until(() => [lin(), lin(), lin()], ([f, g, h]) => g[0] + e * h[0] && String(g) !== String(h) && String(f) !== String(g) && String(f) !== String(h));
      return { q: `$(${L(...f)})(${L(...g)})${pm(e)}(${L(...f)})(${L(...h)})$`, a: `$${linprod([f, [g[0] + e * h[0], g[1] + e * h[1]]])}$`,
        chk: { k: 'val', f: `lambda ANS: [expand(ANS-(${P(f)}*${P(g)}+(${e})*${P(f)}*${P(h)})), ANS.is_Mul or ANS.is_Pow]` } };
    }
    const [f, g] = until(() => [lin(), lin()], ([f, g]) => f[0] !== g[0]);
    return { q: `$(${L(...f)})^2-(${L(...g)})^2$`, a: `$${linprod([[f[0] - g[0], f[1] - g[1]], [f[0] + g[0], f[1] + g[1]]])}$`, h: '$a^2-b^2=(a-b)(a+b)$',
      chk: { k: 'val', f: `lambda ANS: [expand(ANS-(${P(f)}**2-${P(g)}**2)), ANS.is_Mul or ANS.is_Pow]` } };
  } },
  { id: '18.G5', c: 18, l: 2, t: 'Réduire au même dénominateur', k: 'Écrire comme une seule fraction, simplifiée.', make() {
    const term = (a, den, first) => `${a < 0 ? '-' : first ? '' : '+'}\\frac{${Math.abs(a)}}{${den}}`;
    if (ri(0, 2)) {
      const [p, q] = until(() => [ri(-4, 4), ri(-4, 4)], ([p, q]) => p < q), a = nz(-4, 5), b = nz(-4, 5);
      return { q: `$${term(a, L(1, p), true)}${term(b, L(1, q))}$`, a: `$${linfrac(a + b, a * q + b * p, linprod([[1, p], [1, q]]))}$`, chk: zero(`cancel((${a})/(x+(${p}))+(${b})/(x+(${q})))`) };
    }
    const [a, b] = until(() => [nz(-4, 5), nz(-4, 5)], ([a, b]) => a + b), c = pick([-2 * a, 2 * b, nz(-6, 6), nz(-6, 6)]), A = a + b, B = a - b + c;
    const ans = B === -A ? linfrac(0, A, 'x+1') : B === A ? linfrac(0, A, 'x-1') : linfrac(A, B, '(x-1)(x+1)');
    return { q: `$${term(a, 'x-1', true)}${term(b, 'x+1')}${term(c, 'x^2-1')}$`, a: `$${ans}$`, chk: zero(`cancel((${a})/(x-1)+(${b})/(x+1)+(${c})/(x**2-1))`) };
  } },
  { id: '18.G6', c: 18, l: 2, t: 'Identités remarquables à deux variables', make() {
    const p = ri(1, 4), q = ri(1, 4), t = ri(0, 4), s = pick([1, -1]), u = e => sum([[p, 'a'], [e * q, 'b']]), U = e => `(${p}*a+(${e * q})*b)`;
    if (t === 0) return { q: `$(${u(1)})^2-(${u(-1)})^2$`, a: `$${sum([[4 * p * q, 'ab']])}$`, chk: zero(`expand(${U(1)}**2-${U(-1)}**2)`) };
    if (t === 1) return { q: `$(${u(1)})^2+(${u(-1)})^2$`, a: `$${sum([[2 * p * p, 'a^2'], [2 * q * q, 'b^2']])}$`, chk: zero(`expand(${U(1)}**2+${U(-1)}**2)`) };
    if (t === 2 && p <= 2 && q <= 3) return { q: `$(${u(s)})^3$`, a: `$${sum([[p ** 3, 'a^3'], [3 * p * p * q * s, 'a^2b'], [3 * p * q * q, 'ab^2'], [s * q ** 3, 'b^3']])}$`, chk: zero(`expand(${U(s)}**3)`) };
    if (t === 3) return { q: `$(${sum([[1, 'a'], [s * q, 'b']])})(${sum([[1, 'a^2'], [-s * q, 'ab'], [q * q, 'b^2']])})$`, a: `$${sum([[1, 'a^3'], [s * q ** 3, 'b^3']])}$`, chk: zero(`expand((a+(${s * q})*b)*(a**2-(${s * q})*a*b+${q * q}*b**2))`) };
    return { q: `$(${u(1)})(${u(-1)})$`, a: `$${sum([[p * p, 'a^2'], [-q * q, 'b^2']])}$`, chk: zero(`expand(${U(1)}*${U(-1)})`) };
  } },
  { id: '18.G7', c: 18, l: 2, t: 'Forme canonique', k: 'Mettre sous forme canonique.', make() {
    const a = pick([1, 1, 1, -1, 2, 3, -2]), h = nz(-7, 7), c = ri(-9, 9), P = fr(h, 2), Q = fr(4 * c - a * h * h, 4);
    const sq = P[1] === 1 ? `(${L(1, P[0])})^2` : `\\left(x${pm(P[0])}\\frac{${Math.abs(P[0])}}{2}\\right)^2`;
    return { q: `$${poly([c, a * h, a])}$`, a: `$${a === 1 ? '' : a === -1 ? '-' : a}${sq}${Q[0] ? (Q[0] > 0 ? '+' : '') + fl(Q) : ''}$`, chk: zero(ppy([c, a * h, a])) };
  } },
  { id: '18.G8', c: 18, l: 1, t: 'Partie entière d’une homographie', k: 'Décomposer en « constante + fraction de numérateur constant ».', make() {
    const c = pick([1, 1, 2, 3]), d = nz(-5, 5), k = nz(-3, 4), r = nz(-9, 9), A = k * c, B = k * d + r;
    return { q: `$\\dfrac{${L(A, B)}}{${L(c, d)}}$`, a: `$${k}${pm(r)}\\frac{${Math.abs(r)}}{${L(c, d)}}$`, chk: zero(`(${A}*x+(${B}))/(${c}*x+(${d}))`) };
  } },
  { id: '18.G9', c: 18, l: 2, t: 'Simplifier une fraction rationnelle', k: 'Simplifier.', make() {
    const [p, q, r] = until(() => [nz(-6, 6), ri(-6, 6), ri(-6, 6)], v => new Set(v).size === 3), top = [p * q, p + q, 1], bot = [p * r, p + r, 1];
    return { q: `$\\dfrac{${poly(top)}}{${poly(bot)}}$`, a: `$\\frac{${L(1, q)}}{${L(1, r)}}$`, h: `racine commune : $${-p}$`, chk: zero(`cancel((${ppy(top)})/(${ppy(bot)}))`) };
  } },

  // ---------- 19. Racines carrées ----------
  { id: '19.G1', c: 19, l: 1, t: 'Simplifier $\\sqrt{n}$, regrouper des radicaux', make() {
    if (!ri(0, 2)) { const k = ri(2, 12), m = pick([2, 3, 5, 6, 7, 10, 11]); return { q: `$\\sqrt{${k * k * m}}$`, a: `$${k}\\sqrt{${m}}$`, chk: zero(`sqrt(${k * k * m})`) }; }
    const m = pick([2, 3, 5, 6, 7]), T = until(() => shuffled([1, 2, 3, 4, 5, 6]).slice(0, 3).map(k => [nz(-3, 4), k]), T => T[0][0] > 0 && T.filter(t => t[1] > 1).length >= 2);
    return { q: `$${sum(T.map(([c, k]) => [c, `\\sqrt{${k * k * m}}`]))}$`, a: `$${sum([[T.reduce((s, [c, k]) => s + c * k, 0), rt(m)]])}$`, chk: zero(T.map(([c, k]) => `(${c})*sqrt(${k * k * m})`).join('+')) };
  } },
  { id: '19.G2', c: 19, l: 1, t: 'Rendre rationnel un dénominateur', make() {
    const t = ri(0, 2), a = ri(1, 9), b = pick([2, 3, 5, 6, 7]);
    if (t === 0) { const c = pick([1, 1, 2, 3]); return { q: `$\\dfrac{${a}}{${c === 1 ? '' : c}\\sqrt{${b}}}$`, a: `$${over([[a, rt(b)]], c * b)}$`, chk: zero(`${a}/(${c}*sqrt(${b}))`) }; }
    if (t === 1) { const c = nz(-4, 4); return { q: `$\\dfrac{${a}}{\\sqrt{${b}}${pm(c)}${Math.abs(c)}}$`, a: `$${over([[a, rt(b)], [-a * c, '']], b - c * c)}$`, h: 'multiplier par la quantité conjuguée', chk: zero(`${a}/(sqrt(${b})+(${c}))`) }; }
    const c = until(() => pick([2, 3, 5, 6, 7]), c => c !== b), s = pick([1, -1]);
    return { q: `$\\dfrac{${a}}{\\sqrt{${b}}${pm(s)}\\sqrt{${c}}}$`, a: `$${over([[a, rt(b)], [-a * s, rt(c)]], b - c)}$`, h: 'multiplier par la quantité conjuguée', chk: zero(`${a}/(sqrt(${b})+(${s})*sqrt(${c}))`) };
  } },
  { id: '19.G3', c: 19, l: 1, t: 'Développer avec des radicaux', make() {
    const m = pick([2, 3, 5, 6, 7]), t = ri(0, 2), a = nz(-4, 5), b = nz(-3, 3), c = nz(-4, 5), d = nz(-3, 3), w = (a, b) => sum([[a, ''], [b, rt(m)]]), W = (a, b) => `(${a}+(${b})*sqrt(${m}))`;
    if (t === 0) return { q: `$(${w(a, b)})^2$`, a: `$${w(a * a + m * b * b, 2 * a * b)}$`, chk: zero(`${W(a, b)}**2`) };
    if (t === 1) return { q: `$(${w(a, b)})(${w(c, d)})$`, a: `$${w(a * c + m * b * d, a * d + b * c)}$`, chk: zero(`${W(a, b)}*${W(c, d)}`) };
    const [u, v] = until(() => [pick([2, 3, 5, 6, 7, 10]), pick([2, 3, 5, 6, 7, 10])], ([u, v]) => u !== v), s = pick([1, -1]), [k, r] = sqf(u * v);
    return { q: `$(\\sqrt{${u}}${pm(s)}\\sqrt{${v}})^2$`, a: `$${sum([[u + v, ''], [2 * s * k, rt(r)]])}$`, chk: zero(`(sqrt(${u})+(${s})*sqrt(${v}))**2`) };
  } },
  { id: '19.G4', c: 19, l: 2, t: 'Radicaux emboîtés', make() {
    const s = pick([1, -1]);
    if (ri(0, 1)) {
      const m = pick([2, 3, 5, 6, 7]), a = ri(1, 5), b = ri(1, 3), A = a * a + m * b * b, B = 2 * a * b;
      const ans = s > 0 ? sum([[a, ''], [b, rt(m)]]) : a * a > m * b * b ? sum([[a, ''], [-b, rt(m)]]) : sum([[b, rt(m)], [-a, '']]);
      return { q: `$\\sqrt{${A}${pm(s)}${B}\\sqrt{${m}}}$`, a: `$${ans}$`, h: `chercher un carré $(a+b\\sqrt{${m}})^2$`, chk: zero(`sqrt(${A}+(${s * B})*sqrt(${m}))`) };
    }
    const [u, v] = until(() => [pick([2, 3, 5, 6, 7, 10, 11]), pick([2, 3, 5, 6, 7, 10])], ([u, v]) => u > v), [k, r] = sqf(u * v);
    return { q: `$\\sqrt{${u + v}${pm(s)}${2 * k}\\sqrt{${r}}}$`, a: `$\\sqrt{${u}}${pm(s)}\\sqrt{${v}}$`, h: '$(\\sqrt{a}\\pm\\sqrt{b})^2=a+b\\pm 2\\sqrt{ab}$', chk: zero(`sqrt(${u + v}+(${s * 2 * k})*sqrt(${r}))`) };
  } },
  { id: '19.G5', c: 19, l: 2, t: 'Quotient et quantité conjuguée', make() {
    const m = pick([2, 3, 5, 6, 7]), w = (a, b) => sum([[a, ''], [b, rt(m)]]);
    const [a, b, c, d] = until(() => [nz(-5, 6), nz(-3, 3), nz(-4, 5), nz(-2, 2)], ([a, b, c, d]) => Math.abs(c * c - m * d * d) <= 9 && a * d !== b * c);
    return { q: `$\\dfrac{${w(a, b)}}{${w(c, d)}}$`, a: `$${over([[a * c - m * b * d, ''], [b * c - a * d, rt(m)]], c * c - m * d * d)}$`, chk: zero(`(${a}+(${b})*sqrt(${m}))/(${c}+(${d})*sqrt(${m}))`) };
  } },
  { id: '19.G6', c: 19, l: 1, t: 'Puissances fractionnaires', make() {
    const k = pick([2, 2, 3, 3, 4, 5]);
    const [p, q] = until(() => [ri(1, 6), ri(0, 2) ? 1 : ri(2, 5)], ([p, q]) => gcd(p, q) === 1 && p !== q && Math.max(p, q) ** k <= (q > 1 ? 130 : 250));
    const j = until(() => nz(-4, 4), j => gcd(j, k) === 1 && Math.max(p, q) ** Math.abs(j) <= 250);
    const base = q === 1 ? String(p ** k) : `\\left(\\frac{${p ** k}}{${q ** k}}\\right)`;
    return { q: `$${base}^{${j < 0 ? '-' : ''}${Math.abs(j)}/${k}}$`, a: `$${fl(j > 0 ? fr(p ** j, q ** j) : fr(q ** -j, p ** -j))}$`, chk: zero(`Rational(${p ** k},${q ** k})**Rational(${j},${k})`) };
  } },

  // ---------- 20. Second degré ----------
  { id: '20.G1', c: 20, l: 1, t: 'Racine évidente, puis l’autre', k: 'Donner les deux racines : l’une est évidente.', make() {
    const r = pick([1, 1, -1, -1, 2, -2]), q = pick([1, 2, 3, 5, 7, 11, 13]), p = until(() => nz(-19, 19), p => gcd(p, q) === 1 && p !== r * q && Math.abs(p) > 3);
    const c = [p * r, -(p + q * r), q];
    return { q: `$${poly(c)}=0$`, a: `$${r}$ et $${fl([p, q])}$`, h: `produit des racines : $${fl(fr(p * r, q))}$`, chk: { k: 'vals', f: `lambda ANS: [sameset(ANS, solve(${ppy(c)},x))]` } };
  } },
  { id: '20.G2', c: 20, l: 1, t: 'Trinôme de racines données', k: 'Donner le polynôme unitaire de degré 2 qui a ces deux racines.', make() {
    const t = ri(0, 3), p = ri(-5, 5), q = ri(1, 3), m = pick([2, 3, 5, 7]);
    if (t === 0) { const r1 = nz(-9, 9), r2 = nz(-9, 9); return { q: `$${r1}$ et $${r2}$`, a: `$${poly([r1 * r2, -(r1 + r2), 1])}$`, chk: zero(`expand((x-(${r1}))*(x-(${r2})))`) }; }
    if (t === 1) return { q: `$${sum([[p, ''], [q, rt(m)]])}$ et $${sum([[p, ''], [-q, rt(m)]])}$`, a: `$${poly([p * p - m * q * q, -2 * p, 1])}$`, h: 'somme et produit des racines', chk: zero(`expand((x-(${p}+${q}*sqrt(${m})))*(x-(${p}-${q}*sqrt(${m}))))`) };
    if (t === 2) return { q: `$${cplx(p, q)}$ et $${cplx(p, -q)}$`, a: `$${poly([p * p + q * q, -2 * p, 1])}$`, h: 'somme et produit des racines', chk: zero(`expand((x-(${p}+${q}*I))*(x-(${p}-${q}*I)))`) };
    const d = pick([2, 3]), n = until(() => nz(-7, 7), n => gcd(n, d) === 1), r = nz(-6, 6), S = radd(fr(n, d), [r, 1]), P = fr(n * r, d);
    return { q: `$${fl([n, d])}$ et $${r}$`, a: `$${fsum([[[1, 1], 'x^2'], [[-S[0], S[1]], 'x'], [P, '']])}$`, h: 'somme et produit des racines', chk: zero(`expand((x-${R(n, d)})*(x-(${r})))`) };
  } },
  { id: '20.G3', c: 20, l: 2, t: 'Expressions symétriques des racines', k: 'Sans calculer les racines $x_1$ et $x_2$ (éventuellement complexes) du trinôme, donner la valeur demandée.', make() {
    const a = pick([1, 1, 1, 2, 3]), b = nz(-7, 7), c = nz(-7, 7), S = fr(-b, a), P = fr(c, a), S2 = rmul(S, S), SP = rmul(S, P);
    const [tex, val, expr, h] = pick([
      ['x_1^2+x_2^2', radd(S2, rmul([-2, 1], P)), 'x1**2+x2**2', 'S^2-2P'],
      ['\\frac{1}{x_1}+\\frac{1}{x_2}', rdiv(S, P), '1/x1+1/x2', '\\frac{S}{P}'],
      ['(x_1-x_2)^2', radd(S2, rmul([-4, 1], P)), '(x1-x2)**2', 'S^2-4P'],
      ['x_1^3+x_2^3', radd(rmul(S2, S), rmul([-3, 1], SP)), 'x1**3+x2**3', 'S^3-3SP'],
      ['x_1^2x_2+x_1x_2^2', SP, 'x1**2*x2+x1*x2**2', 'SP'],
      ['\\frac{x_1}{x_2}+\\frac{x_2}{x_1}', rdiv(radd(S2, rmul([-2, 1], P)), P), 'x1/x2+x2/x1', '\\frac{S^2-2P}{P}'],
    ]);
    return { q: `$${poly([c, b, a])}$ : $${tex}$`, a: `$${fl(val)}$`, h: `avec $S=${fl(S)}$ et $P=${fl(P)}$ : $${h}$`,
      chk: zero(`(lambda x1, x2: ${expr})(*roots(Poly(${ppy([c, b, a])},x),multiple=True))`) };
  } },
  { id: '20.G4', c: 20, l: 1, t: 'Inéquation du second degré', k: 'Résoudre dans $\\R$.', make() {
    const [r1, r2] = until(() => [ri(-7, 7), ri(-7, 8)], ([u, v]) => u <= v), a = pick([1, 1, 1, -1, 2, -2]), op = pick(['<', '\\leqslant', '>', '\\geqslant']);
    const c = [a * r1 * r2, -a * (r1 + r2), a], strict = op === '<' || op === '>', inside = (op === '<' || op === '\\leqslant') === (a > 0);
    let ans;
    if (r1 < r2) ans = inside ? (strict ? `\\left]${r1},${r2}\\right[` : `[${r1},${r2}]`) : `\\left]-\\infty,${r1}\\right${strict ? '[' : ']'}\\cup\\left${strict ? ']' : '['}${r2},+\\infty\\right[`;
    else ans = inside ? (strict ? '\\varnothing' : `\\{${r1}\\}`) : strict ? `\\R\\setminus\\{${r1}\\}` : '\\R';
    return { q: `$${poly(c)}${op}0$`, a: `$${ans}$`, h: a > 0 ? 'du signe de $a$ à l’extérieur des racines' : 'du signe de $a$ à l’extérieur des racines, ici $a<0$',
      chk: { k: 'ivl', f: `lambda ANS: [ANS == solveset((${ppy(c)})${{ '<': '<', '\\leqslant': '<=', '>': '>', '\\geqslant': '>=' }[op]}0, x, S.Reals)]` } };
  } },
  { id: '20.G5', c: 20, l: 1, t: 'Racines irrationnelles', k: 'Résoudre dans $\\R$.', make() {
    const [b, c] = until(() => [nz(-9, 9), nz(-12, 12)], ([b, c]) => b * b - 4 * c > 0 && sqf(b * b - 4 * c)[1] > 1), D = b * b - 4 * c, [k, m] = sqf(D);
    return { q: `$${poly([c, b, 1])}=0$`, a: `$\\left\\{${over([[-b, ''], [-k, rt(m)]], 2, sum)},${over([[-b, ''], [k, rt(m)]], 2, sum)}\\right\\}$`, h: `$\\Delta=${D}$`,
      chk: { k: 'set', f: `lambda ANS: [sameset(ANS, solve(${ppy([c, b, 1])},x))]` } };
  } },
  { id: '20.G6', c: 20, l: 1, t: 'Extremum d’un trinôme', k: 'Donner l’extremum de $f$ et le point où il est atteint.', make() {
    const a = pick([1, 1, -1, 2, -2, 3]), b = nz(-8, 8), c = ri(-9, 9), f = ppy([c, b, a]);
    return { q: `$f(x)=${poly([c, b, a])}$`, a: `${a > 0 ? 'minimum' : 'maximum'} $${fl(fr(4 * a * c - b * b, 4 * a))}$, atteint en $x=${fl(fr(-b, 2 * a))}$`, h: 'atteint en $-\\frac{b}{2a}$',
      chk: [{ k: 'vals', f: `lambda ANS: [ANS[1]-solve(diff(${f},x),x)[0], ANS[0]-(${f}).subs(x,ANS[1])]` }, { k: 'txt', f: `lambda ANS: [('minimum' in ANS) == (${a} > 0)]` }] };
  } },
  { id: '20.G7', c: 20, l: 2, t: 'Équation bicarrée', k: 'Résoudre dans $\\R$.', make() {
    const [u, v] = until(() => [pick([1, 4, 9, 16, 25, 2, 3, 5]), pick([1, 4, 9, 2, 3, -1, -2, -3, -4, -9])], ([u, v]) => u !== v), c = [u * v, 0, -(u + v), 0, 1];
    const sol = [u, v].filter(w => w > 0).flatMap(w => { const [k, m] = sqf(w); return [[-k, m], [k, m]]; }).sort((p, q) => p[0] * Math.sqrt(p[1]) - q[0] * Math.sqrt(q[1]));
    return { q: `$${poly(c)}=0$`, a: `$\\left\\{${sol.map(([k, m]) => sum([[k, rt(m)]])).join(',')}\\right\\}$`, h: 'poser $X=x^2$', chk: { k: 'set', f: `lambda ANS: [sameset(ANS, real_roots(Poly(${ppy(c)},x)))]` } };
  } },

  // ---------- 21. Exponentielle et logarithme ----------
  { id: '21.G1', c: 21, l: 1, t: 'En fonction de $\\ln 2$, $\\ln 3$ et $\\ln 5$', k: 'Exprimer en fonction de $\\ln 2$, $\\ln 3$ et $\\ln 5$.', make() {
    const val = e => 2 ** e[0] * 3 ** e[1] * 5 ** e[2];
    const num = () => until(() => [ri(0, 5), ri(0, 3), ri(0, 2)], e => val(e) > 1 && val(e) <= 1000 && e.filter(Boolean).length <= 2);
    const ans = (e, d = 1) => `$${fsum(e.map((v, i) => [fr(v, d), `\\ln ${[2, 3, 5][i]}`]))}$`;
    const t = ri(0, 4);
    if (t === 0) { const e = num(); return { q: `$\\ln ${val(e)}$`, a: ans(e), chk: zero(`log(${val(e)})`) }; }
    if (t === 1) { const [e, f] = until(() => [num(), num()], ([e, f]) => gcd(val(e), val(f)) === 1); return { q: `$\\ln\\frac{${val(e)}}{${val(f)}}$`, a: ans(e.map((v, i) => v - f[i])), chk: zero(`log(${R(val(e), val(f))})`) }; }
    if (t === 2) { const e = num(); return { q: `$\\ln\\sqrt{${val(e)}}$`, a: ans(e, 2), chk: zero(`log(sqrt(${val(e)}))`) }; }
    if (t === 3) {
      const [e, f, u, v] = until(() => [num(), num(), ri(1, 3), nz(-2, 2)], ([e, f, u, v]) => val(e) <= 100 && val(f) <= 100 && val(e) !== val(f) && e.some((w, i) => u * w + v * f[i]));
      return { q: `$${sum([[u, `\\ln ${val(e)}`], [v, `\\ln ${val(f)}`]])}$`, a: ans(e.map((w, i) => u * w + v * f[i])), chk: zero(`${u}*log(${val(e)})+(${v})*log(${val(f)})`) };
    }
    const [n, d, tex] = pick([[1, 8, '0{,}125'], [9, 4, '2{,}25'], [25, 4, '6{,}25'], [3, 4, '0{,}75'], [3, 2, '1{,}5'], [1, 25, '0{,}04'], [5, 2, '2{,}5'], [1, 4, '0{,}25'], [27, 8, '3{,}375'], [6, 5, '1{,}2'],
      [4, 5, '0{,}8'], [9, 10, '0{,}9'], [5, 8, '0{,}625'], [16, 5, '3{,}2'], [1, 5, '0{,}2'], [12, 5, '2{,}4'], [36, 25, '1{,}44'], [1, 1000, '0{,}001'], [3, 8, '0{,}375'], [18, 5, '3{,}6']]);
    const ex = v => [2, 3, 5].map(p => { let k = 0; while (v % p === 0) { v /= p; k++; } return k; }), en = ex(n), ed = ex(d);
    return { q: `$\\ln(${tex})$`, a: ans(en.map((v, i) => v - ed[i])), h: `$${tex}=\\frac{${n}}{${d}}$`, chk: zero(`log(${R(n, d)})`) };
  } },
  { id: '21.G2', c: 21, l: 1, t: 'Simplifier des exponentielles et des logarithmes', make() {
    const t = ri(0, 4), a = ri(2, 5), b = ri(2, 5), c = ri(2, 9), ep = k => (k === 0 ? '1' : k === 1 ? 'e' : `e^{${k}}`);
    if (t === 0) { const k = pick([2, 3, -1, -2]); return { q: `$e^{${k === -1 ? '-' : k}\\ln ${b}}$`, a: `$${fl(k > 0 ? [b ** k, 1] : [1, b ** -k])}$`, chk: zero(`exp((${k})*log(${b}))`) }; }
    if (t === 1) { const k = ri(1, 3), s = pick([1, -1]); return { q: `$e^{${k === 1 ? '' : k}\\ln ${b}${pm(s)}\\ln ${c}}$`, a: `$${fl(s > 0 ? [b ** k * c, 1] : fr(b ** k, c))}$`, chk: zero(`exp(${k}*log(${b})+(${s})*log(${c}))`) }; }
    if (t === 2) return ri(0, 1)
      ? { q: `$\\ln\\left(e^{${a}}\\sqrt{e}\\right)$`, a: `$${fl(fr(2 * a + 1, 2))}$`, chk: zero(`log(exp(${a})*sqrt(E))`) }
      : { q: `$\\ln\\frac{\\sqrt{e}}{e^{${a}}}$`, a: `$${fl(fr(1 - 2 * a, 2))}$`, chk: zero(`log(sqrt(E)/exp(${a}))`) };
    if (t === 3) { const k = pick([2, 3, 4]), m = until(() => nz(-5, 7), m => gcd(m, k) === 1 && m !== 1); return { q: `$\\ln\\sqrt${k === 2 ? '' : `[${k}]`}{e^{${m}}}$`, a: `$${fl(fr(m, k))}$`, chk: zero(`log(exp(Rational(${m},${k})))`) }; }
    const p = nz(-4, 6), q = nz(-4, 6), r = until(() => nz(-3, 4), v => v !== 1), s = ri(2, 3);
    return { q: `$\\dfrac{e^{${p}}\\cdot e^{${q}}}{(e^{${r}})^{${s}}}$`, a: `$${ep(p + q - r * s)}$`, chk: zero(`exp(${p})*exp(${q})/exp(${r})**${s}`) };
  } },
  { id: '21.G3', c: 21, l: 1, t: 'Logarithme de base $a$', k: 'Calculer, avec $\\log_a x=\\frac{\\ln x}{\\ln a}$.', make() {
    const u = pick([2, 2, 3, 5, 10]), i = until(() => ri(1, 3), i => u ** i <= (u === 10 ? 1000 : 27));
    const j = until(() => nz(-4, 6), j => j !== i && u ** Math.abs(j) <= (u === 10 ? 1e6 : 250)), b = u ** i, inv = !ri(0, 5);
    const v = j > 0 ? ' ' + u ** j : u === 10 ? `(0{,}${'0'.repeat(-j - 1)}1)` : `\\frac{1}{${u ** -j}}`;
    return { q: `$\\log_{${inv ? `1/${b}` : b}}${v}$`, a: `$${fl(fr(inv ? -j : j, i))}$`, chk: zero(`log(Rational(${u})**(${j}))/log(${inv ? R(1, b) : b})`) };
  } },
  { id: '21.G4', c: 21, l: 2, t: 'Équation avec logarithmes', k: 'Résoudre dans $\\R$, en surveillant le domaine.', make() {
    const ln = k => (k ? `\\ln(${L(1, k)})` : '\\ln x');
    if (ri(0, 1)) {
      const x0 = ri(-3, 6), [a, b] = until(() => [ri(-5, 6), ri(-5, 6)], ([a, b]) => a < b && x0 + a > 0 && (x0 + a) * (x0 + b) > 1), c = (x0 + a) * (x0 + b);
      return { q: `$${ln(a)}+${ln(b)}=\\ln ${c}$`, a: `$x=${x0}$`, h: 'l’autre racine du trinôme est hors du domaine',
        chk: { k: 'val', f: `lambda ANS: [log(ANS+(${a}))+log(ANS+(${b}))-log(${c}), len([r for r in solve((x+(${a}))*(x+(${b}))-(${c}),x) if r+(${a})>0])-1]` } };
    }
    const [r, s] = until(() => [ri(1, 7), -ri(1, 6)], ([r, s]) => r + s), p = r + s, q = -r * s;
    return { q: `$2\\ln x=\\ln(${L(p, q)})$`, a: `$x=${r}$`, h: 'il faut $x>0$', chk: { k: 'val', f: `lambda ANS: [2*log(ANS)-log(${p}*ANS+(${q})), ANS > 0, len(solve(x**2-(${p})*x-(${q}),x))-2]` } };
  } },
  { id: '21.G5', c: 21, l: 2, t: 'Logarithmes et quantités conjuguées', make() {
    const [p, q, m] = until(() => [ri(2, 7), ri(1, 3), pick([2, 3, 5, 6, 7])], ([p, q, m]) => p * p - m * q * q >= 1 && p * p - m * q * q <= 16);
    const N = p * p - m * q * q, k = pick([1, 1, 2, 3]), w = s => sum([[p, ''], [s * q, rt(m)]]), [b, e] = { 4: [2, 2], 8: [2, 3], 9: [3, 2], 16: [2, 4] }[N] || [N, 1];
    return { q: `$${k === 1 ? '' : k}\\ln(${w(1)})+${k === 1 ? '' : k}\\ln(${w(-1)})$`, a: `$${N === 1 ? '0' : sum([[k * e, `\\ln ${b}`]])}$`, h: `$(${w(1)})(${w(-1)})=${N}$`,
      chk: zero(`${k}*log(${p}+${q}*sqrt(${m}))+${k}*log(${p}-${q}*sqrt(${m}))`) };
  } },
  { id: '21.G6', c: 21, l: 1, t: 'Somme télescopique de logarithmes', make() {
    const lnr = (n, d) => (n > d ? lnq(n, d) : '-' + lnq(d, n)), s = pick([1, -1]), a = ri(s > 0 ? 1 : 2, 6), b = ri(0, 1) ? a + ri(4, 40) : (a - (s < 0)) * ri(2, 9) - (s > 0);
    return { q: `$\\sum_{k=${a}}^{${b}}\\ln\\left(1${pm(s)}\\frac{1}{k}\\right)$`, a: `$${s > 0 ? lnr(b + 1, a) : lnr(a - 1, b)}$`, h: s > 0 ? '$\\ln\\left(1+\\frac{1}{k}\\right)=\\ln(k+1)-\\ln k$' : '$\\ln\\left(1-\\frac{1}{k}\\right)=\\ln(k-1)-\\ln k$',
      chk: zero(`sum(log(1+(${s})*Rational(1,k)) for k in range(${a},${b + 1}))`) };
  } },
  { id: '21.G7', c: 21, l: 1, t: 'Équation entre puissances', k: 'Résoudre dans $\\R$.', make() {
    const u = pick([2, 3, 5]), [i, j] = until(() => [ri(1, 3), nz(-2, 3)], ([i, j]) => i !== j && u ** Math.max(i, Math.abs(j)) <= 27);
    const [a, b, c, d] = until(() => [nz(-2, 3), ri(-3, 3), ri(-2, 3), ri(-3, 3)], ([a, b, c, d]) => i * a !== j * c && (c || (d && u ** Math.abs(j * d) <= 130)));
    const base = e => (e > 0 ? String(u ** e) : `\\left(\\frac{1}{${u ** -e}}\\right)`);
    const rhs = c ? `${base(j)}^{${L(c, d)}}` : fl(j * d > 0 ? [u ** (j * d), 1] : [1, u ** -(j * d)]);
    return { q: `$${base(i)}^{${L(a, b)}}=${rhs}$`, a: `$x=${fl(fr(j * d - i * b, i * a - j * c))}$`, h: `tout écrire en puissances de $${u}$`,
      chk: { k: 'val', f: `lambda ANS: [Rational(${u})**(${i}*(${a}*ANS+(${b})))-Rational(${u})**(${j}*(${c}*ANS+(${d})))]` } };
  } },

  // ---------- 22. Trigonométrie ----------
  { id: '22.G1', c: 22, l: 1, t: 'Valeurs remarquables', make() {
    const d = pick([6, 4, 3, 2, 6, 4, 3]), k = until(() => ri(-3 * d, 4 * d), k => k % d), j = k * 12 / d, fn = pick(['cos', 'sin', 'tan'].filter(f => TRIG[f](j) !== null));
    return { q: `$${app(fn, ang(k, d))}$`, a: `$${TRIG[fn](j)}$`, chk: zero(`${fn}(${R(k, d)}*pi)`) };
  } },
  { id: '22.G2', c: 22, l: 1, t: 'Angles associés', k: 'Simplifier.', make() {
    const T = until(() => shuffled(ASSOC).slice(0, 3).map((u, i) => [i ? nz(-2, 2) : ri(1, 2), u]), T => T.reduce((s, [c, u]) => s + c * u[2], 0) || T.reduce((s, [c, u]) => s + c * u[3], 0));
    return { q: `$${sum(T.map(([c, u]) => [c, u[0]]))}$`, a: `$${psum([[T.reduce((s, [c, u]) => s + c * u[2], 0), '\\cos x'], [T.reduce((s, [c, u]) => s + c * u[3], 0), '\\sin x']])}$`,
      chk: zero(T.map(([c, u]) => `(${c})*${u[1]}`).join('+')) };
  } },
  { id: '22.G3', c: 22, l: 1, t: 'Équations trigonométriques élémentaires', k: 'Résoudre sur l’intervalle indiqué.', make() {
    const fn = pick(['cos', 'sin', 'tan']), j0 = until(() => pick([0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22]), j => TRIG[fn](j) !== null);
    const [lo, hi, I] = pick([[0, 23, '[0,2\\pi['], [-11, 12, '\\left]-\\pi,\\pi\\right]']]), v = TRIG[fn](j0), sol = [];
    for (let j = lo; j <= hi; j++) if (TRIG[fn](j) === v) sol.push(j);
    return { q: `$\\${fn} x=${v}$ sur $${I}$`, a: `$\\left\\{${sol.map(j => ang(j, 12)).join(',')}\\right\\}$`,
      chk: { k: 'set', f: `lambda ANS: [sameset(ANS, [j*pi/12 for j in range(${lo},${hi + 1}) if '${fn}'!='tan' or cos(j*pi/12)!=0 if abs(N(${fn}(j*pi/12)-${fn}(${j0}*pi/12)))<1e-12])]` } };
  } },
  { id: '22.G4', c: 22, l: 2, t: 'D’une ligne trigonométrique aux autres', k: 'Calculer la quantité demandée.', make() {
    const [a, b, c] = pick([[3, 4, 5], [4, 3, 5], [5, 12, 13], [12, 5, 13], [8, 15, 17], [15, 8, 17], [7, 24, 25], [24, 7, 25]]), sc = pick([1, -1]), ss = pick([1, -1]);
    const I = sc > 0 ? (ss > 0 ? '\\left]0,\\frac{\\pi}{2}\\right[' : '\\left]-\\frac{\\pi}{2},0\\right[') : ss > 0 ? '\\left]\\frac{\\pi}{2},\\pi\\right[' : '\\left]\\pi,\\frac{3\\pi}{2}\\right[';
    const given = ri(0, 1) ? ['\\cos x', fr(sc * a, c)] : ['\\sin x', fr(ss * b, c)];
    const [tex, val, expr] = pick([['\\sin x', fr(ss * b, c), 'sin(u)'], ['\\cos x', fr(sc * a, c), 'cos(u)'], ['\\tan x', fr(ss * b, sc * a), 'tan(u)'],
      ['\\sin 2x', fr(2 * ss * sc * a * b, c * c), 'sin(2*u)'], ['\\cos 2x', fr(a * a - b * b, c * c), 'cos(2*u)']].filter(v => v[0] !== given[0]));
    return { q: `$${given[0]}=${fl(given[1])}$ et $x\\in${I}$ : $${tex}$`, a: `$${fl(val)}$`, chk: zero(`(lambda u: ${expr})(atan2(${ss * b},${sc * a}))`) };
  } },
  { id: '22.G5', c: 22, l: 2, t: 'Transformer $a\\cos x+b\\sin x$', k: 'Écrire sous la forme $A\\cos(x-\\varphi)$, avec $A>0$ et $\\varphi\\in\\left]-\\pi,\\pi\\right]$.', make() {
    const s = pick([1, 1, 2, 3, 5]), ea = pick([1, -1]), eb = pick([1, -1]);
    // [radical in front of cos, radical in front of sin, amplitude for s = 1, φ = jπ/12 in the first quadrant]
    const [ra, rb, A, j0] = pick([[1, 1, [1, 2], 3], [2, 2, [2, 1], 3], [3, 1, [2, 1], 2], [1, 3, [2, 1], 4]]), j = eb * (ea > 0 ? j0 : 12 - j0);
    return { q: `$${sum([[s * ea, rt(ra) + '\\cos x'], [s * eb, rt(rb) + '\\sin x']])}$`, a: `$${sum([[s * A[0], rt(A[1])]])}\\cos\\left(x${j > 0 ? '-' : '+'}${ang(Math.abs(j), 12)}\\right)$`,
      chk: zero(`(${s * ea})*sqrt(${ra})*cos(x)+(${s * eb})*sqrt(${rb})*sin(x)`) };
  } },
  { id: '22.G6', c: 22, l: 2, t: 'Valeurs en $\\frac{\\pi}{12}$ : formules d’addition', make() {
    const fn = pick(['cos', 'sin', 'tan']), j = pick([1, 5, 7, 11, 13, 17, 19, 23, -1, -5, -7, -11]);
    return { q: `$${app(fn, ang(j, 12))}$`, a: `$${TRIG[fn](j)}$`, h: '$\\frac{\\pi}{12}=\\frac{\\pi}{3}-\\frac{\\pi}{4}$', chk: zero(`${fn}(${j}*pi/12)`) };
  } },
  { id: '22.G7', c: 22, l: 1, t: 'Transformer un produit en somme', k: 'Linéariser.', make() {
    const [a, b] = until(() => [ri(1, 6), ri(1, 6)], ([a, b]) => a !== b), t = ri(0, 2), ax = k => (k === 1 ? 'x' : k + 'x'), d = Math.abs(a - b);
    const [q, terms, expr] = [
      [`\\cos ${ax(a)}\\,\\cos ${ax(b)}`, [[1, `\\cos ${ax(a + b)}`], [1, `\\cos ${ax(d)}`]], `cos(${a}*x)*cos(${b}*x)`],
      [`\\sin ${ax(a)}\\,\\sin ${ax(b)}`, [[1, `\\cos ${ax(d)}`], [-1, `\\cos ${ax(a + b)}`]], `sin(${a}*x)*sin(${b}*x)`],
      [`\\sin ${ax(a)}\\,\\cos ${ax(b)}`, [[1, `\\sin ${ax(a + b)}`], [a > b ? 1 : -1, `\\sin ${ax(d)}`]], `sin(${a}*x)*cos(${b}*x)`]][t];
    return { q: `$${q}$`, a: `$\\frac{${sum(terms)}}{2}$`, chk: zero(expr) };
  } },

  // ---------- 23. Fonctions usuelles ----------
  { id: '23.G1', c: 23, l: 1, t: 'Valeurs de $\\arcsin$, $\\arccos$, $\\arctan$', make() {
    const fn = pick(['arcsin', 'arccos', 'arctan']);
    const j = pick({ arcsin: [-6, -4, -3, -2, 0, 2, 3, 4, 6], arccos: [0, 2, 3, 4, 6, 8, 9, 10, 12], arctan: [-4, -3, -2, 0, 2, 3, 4] }[fn]);
    const v = { arcsin: sinT, arccos: cosT, arctan: tanT }[fn](j);
    return { q: `$\\${fn}${v.startsWith('-') ? `\\left(${v}\\right)` : ' ' + v}$`, a: `$${ang(j, 12)}$`, chk: zero(`${{ arcsin: 'asin(sin', arccos: 'acos(cos', arctan: 'atan(tan' }[fn]}(${j}*pi/12))`) };
  } },
  { id: '23.G2', c: 23, l: 2, t: 'Composées du type $\\arcsin(\\sin\\theta)$', make() {
    const [outer, inner] = pick([['arcsin', 'sin'], ['arccos', 'cos'], ['arctan', 'tan'], ['arcsin', 'cos'], ['arccos', 'sin']]);
    // in units of π/(2d): θ = 2k, π = 2d
    const res = (k, d) => {
      const t = mod(2 * k + 2 * d, 4 * d) - 2 * d, as = t > d ? 2 * d - t : t < -d ? -2 * d - t : t, ac = Math.abs(t);
      return outer === 'arctan' ? mod(2 * k + d, 2 * d) - d : outer === 'arcsin' ? (inner === 'sin' ? as : d - ac) : inner === 'cos' ? ac : d - as;
    };
    const [k, d] = until(() => { const d = pick([3, 4, 5, 6, 7, 8]); return [ri(-2 * d, 3 * d), d]; }, ([k, d]) => k && gcd(k, d) === 1 && res(k, d) !== 2 * k);
    return { q: `$\\${outer}\\left(${app(inner, ang(k, d))}\\right)$`, a: `$${ang(res(k, d), 2 * d)}$`, h: { arcsin: 'la réponse est dans $\\left[-\\frac{\\pi}{2},\\frac{\\pi}{2}\\right]$', arccos: 'la réponse est dans $[0,\\pi]$', arctan: 'la réponse est dans $\\left]-\\frac{\\pi}{2},\\frac{\\pi}{2}\\right[$' }[outer],
      chk: zero(`${{ arcsin: 'asin', arccos: 'acos', arctan: 'atan' }[outer]}(${inner}(${R(k, d)}*pi))`) };
  } },
  { id: '23.G3', c: 23, l: 1, t: 'Composées du type $\\cos(\\arcsin x)$', make() {
    const [p, q] = until(() => [ri(1, 7), ri(2, 9)], ([p, q]) => p < q && gcd(p, q) === 1), v = frac(p, q), V = R(p, q), s2 = q * q - p * p, h2 = p * p + q * q;
    const [tex, val, expr] = pick([
      [`\\cos\\left(\\arcsin${v}\\right)`, root(1, s2, q), `cos(asin(${V}))`],
      [`\\sin\\left(\\arccos${v}\\right)`, root(1, s2, q), `sin(acos(${V}))`],
      [`\\tan\\left(\\arcsin${v}\\right)`, root(p, s2, s2), `tan(asin(${V}))`],
      [`\\tan\\left(\\arccos${v}\\right)`, root(1, s2, p), `tan(acos(${V}))`],
      [`\\sin\\left(\\arctan${v}\\right)`, root(p, h2, h2), `sin(atan(${V}))`],
      [`\\cos\\left(\\arctan${v}\\right)`, root(q, h2, h2), `cos(atan(${V}))`],
      [`\\sin\\left(2\\arctan${v}\\right)`, fl(fr(2 * p * q, h2)), `sin(2*atan(${V}))`],
      [`\\cos\\left(2\\arcsin${v}\\right)`, fl(fr(q * q - 2 * p * p, q * q)), `cos(2*asin(${V}))`],
      [`\\cos\\left(2\\arctan${v}\\right)`, fl(fr(q * q - p * p, h2)), `cos(2*atan(${V}))`],
    ]);
    return { q: `$${tex}$`, a: `$${val}$`, chk: zero(expr) };
  } },
  { id: '23.G4', c: 23, l: 1, t: 'Valeurs de $\\ch$, $\\sh$, $\\th$', make() {
    const [p, q] = until(() => [ri(1, 5), ri(1, 4)], ([p, q]) => p > q && gcd(p, q) === 1), fn = pick(['ch', 'sh', 'th']), neg = !ri(0, 3), [P, Q] = neg ? [q, p] : [p, q];
    const val = fn === 'ch' ? fr(P * P + Q * Q, 2 * P * Q) : fn === 'sh' ? fr(P * P - Q * Q, 2 * P * Q) : fr(P * P - Q * Q, P * P + Q * Q);
    return { q: `$\\${fn}\\left(${neg ? '-' : ''}${lnq(p, q)}\\right)$`, a: `$${fl(val)}$`, h: '$e^{\\ln a}=a$ et $e^{-\\ln a}=\\frac{1}{a}$', chk: zero(`${HYP[fn]}(${neg ? '-' : ''}log(${R(p, q)}))`) };
  } },
  { id: '23.G5', c: 23, l: 2, t: 'Équations hyperboliques', k: 'Résoudre dans $\\R$.', make() {
    const [p, q] = until(() => [ri(1, 5), ri(1, 5)], ([p, q]) => p !== q && gcd(p, q) === 1), fn = pick(['ch', 'sh', 'th']);
    if (fn === 'ch') {
      const [P, Q] = p > q ? [p, q] : [q, p], v = fr(P * P + Q * Q, 2 * P * Q);
      return { q: `$\\ch x=${fl(v)}$`, a: `$\\left\\{-${lnq(P, Q)},${lnq(P, Q)}\\right\\}$`, h: 'poser $X=e^x$', chk: { k: 'set', f: `lambda ANS: [len(ANS)-2, abs(N(ANS[0]-ANS[1]))>1e-9]+[cosh(r)-${fpy(v)} for r in ANS]` } };
    }
    const v = fn === 'sh' ? fr(p * p - q * q, 2 * p * q) : fr(p * p - q * q, p * p + q * q);
    return { q: `$\\${fn} x=${fl(v)}$`, a: `$x=${p > q ? lnq(p, q) : '-' + lnq(q, p)}$`, h: fn === 'sh' ? 'poser $X=e^x$' : '$\\th x=\\frac{e^{2x}-1}{e^{2x}+1}$', chk: { k: 'val', f: `lambda ANS: [${HYP[fn]}(ANS)-${fpy(v)}]` } };
  } },
  { id: '23.G6', c: 23, l: 1, t: 'Dérivées des fonctions réciproques et hyperboliques', k: "Calculer $f'(x)$.", make() {
    const a = ri(2, 5), a2 = a * a;
    const [f, d, expr] = pick([
      [`\\arctan(${a}x)`, `\\frac{${a}}{1+${a2}x^2}`, `atan(${a}*x)`],
      [`\\arcsin(${a}x)`, `\\frac{${a}}{\\sqrt{1-${a2}x^2}}`, `asin(${a}*x)`],
      [`\\arccos(${a}x)`, `-\\frac{${a}}{\\sqrt{1-${a2}x^2}}`, `acos(${a}*x)`],
      [`\\arctan\\frac{x}{${a}}`, `\\frac{${a}}{${a2}+x^2}`, `atan(x/${a})`],
      [`\\arcsin\\frac{x}{${a}}`, `\\frac{1}{\\sqrt{${a2}-x^2}}`, `asin(x/${a})`],
      [`\\ch(${a}x)`, `${a}\\sh(${a}x)`, `cosh(${a}*x)`],
      [`\\sh(${a}x)`, `${a}\\ch(${a}x)`, `sinh(${a}*x)`],
      [`\\th(${a}x)`, `\\frac{${a}}{\\ch^2(${a}x)}`, `tanh(${a}*x)`],
      [`\\arctan(x^${a})`, `\\frac{${a}x^{${a - 1}}}{1+x^{${2 * a}}}`.replace('x^{1}', 'x'), `atan(x**${a})`],
      ['\\arctan\\frac{1}{x}', '-\\frac{1}{1+x^2}', 'atan(1/x)'],
      ['x\\arctan x', '\\arctan x+\\frac{x}{1+x^2}', 'x*atan(x)'],
      ['\\arctan(e^x)', '\\frac{e^x}{1+e^{2x}}', 'atan(exp(x))'],
      ['\\ln(\\ch x)', '\\th x', 'log(cosh(x))'],
      ['\\arctan(\\sh x)', '\\frac{1}{\\ch x}', 'atan(sinh(x))'],
    ]);
    return { q: `$f(x)=${f}$`, a: `$${d}$`, chk: zero(`diff(${expr},x)`) };
  } },
  { id: '23.G7', c: 23, l: 2, t: 'Somme de deux arctangentes', make() {
    const A = until(() => fr(ri(1, 7), ri(1, 7)), ([n, d]) => n !== d), at = ([n, d]) => `\\arctan${d === 1 ? ' ' + n : frac(n, d)}`;
    const h = '$\\tan(a+b)=\\frac{\\tan a+\\tan b}{1-\\tan a\\tan b}$, puis encadrer';
    if (A[0] > A[1] && ri(0, 1)) { const B = fr(A[0] + A[1], A[0] - A[1]); return { q: `$${at(A)}+${at(B)}$`, a: '$\\frac{3\\pi}{4}$', h, chk: zero(`atan(${fpy(A)})+atan(${fpy(B)})`) }; }
    const B = fr(A[1] - A[0], A[1] + A[0]);
    return { q: `$${at(A)}${B[0] > 0 ? '+' : '-'}${at([Math.abs(B[0]), B[1]])}$`, a: '$\\frac{\\pi}{4}$', h, chk: zero(`atan(${fpy(A)})+atan(${fpy(B)})`) };
  } },

  // ---------- 24. Nombres complexes ----------
  { id: '24.G1', c: 24, l: 1, t: 'Forme algébrique : produit, quotient, inverse', make() {
    const [a, b, c, d] = [nz(-4, 5), nz(-4, 5), nz(-4, 5), nz(-4, 5)], t = ri(0, 3), Z = (a, b) => `(${a}+(${b})*I)`, N = c * c + d * d;
    if (t === 0) return { q: `$(${cplx(a, b)})(${cplx(c, d)})$`, a: `$${cplx(a * c - b * d, a * d + b * c)}$`, chk: zero(`${Z(a, b)}*${Z(c, d)}`) };
    if (t === 1) return { q: `$(${cplx(a, b)})^2$`, a: `$${cplx(a * a - b * b, 2 * a * b)}$`, chk: zero(`${Z(a, b)}**2`) };
    if (t === 2) return { q: `$\\dfrac{${cplx(a, b)}}{${cplx(c, d)}}$`, a: `$${fsum([[fr(a * c + b * d, N), ''], [fr(b * c - a * d, N), 'i']])}$`, h: 'multiplier par le conjugué du dénominateur', chk: zero(`${Z(a, b)}/${Z(c, d)}`) };
    return { q: `$\\dfrac{1}{${cplx(c, d)}}$`, a: `$${fsum([[fr(c, N), ''], [fr(-d, N), 'i']])}$`, h: '$\\frac{1}{z}=\\frac{\\bar z}{|z|^2}$', chk: zero(`1/${Z(c, d)}`) };
  } },
  { id: '24.G2', c: 24, l: 1, t: 'Forme exponentielle', k: 'Mettre sous forme exponentielle, avec un argument dans $\\left]-\\pi,\\pi\\right]$.', make() {
    const s = pick([1, 1, 2, 3, 5]), ea = pick([1, -1]), eb = pick([1, -1]), t = ri(0, 6);
    const expo = j => { const [n, m] = fr(j, 12), u = Math.abs(n); return `e^{${n < 0 ? '-' : ''}${u === 1 ? '' : u}i\\pi${m === 1 ? '' : '/' + m}}`; };
    if (t === 0) { const [j, z, expr] = pick([[6, sum([[s, 'i']]), `${s}*I`], [-6, sum([[-s, 'i']]), `-${s}*I`], [12, String(-s), `-${s}`]]); return { q: `$${z}$`, a: `$${s === 1 ? '' : s}${expo(j)}$`, chk: zero(expr) }; }
    // [radical of the real part, radical of the imaginary part, modulus for s = 1, argument jπ/12 in the first quadrant]
    const [ra, rb, A, j0] = pick([[1, 1, [1, 2], 3], [3, 1, [2, 1], 2], [1, 3, [2, 1], 4]]), j = eb * (ea > 0 ? j0 : 12 - j0), mod = sum([[s * A[0], rt(A[1])]]);
    return { q: `$${sum([[s * ea, rt(ra)], [s * eb, 'i' + rt(rb)]])}$`, a: `$${mod}${mod.endsWith('}') ? '\\,' : ''}${expo(j)}$`, chk: zero(`(${s * ea})*sqrt(${ra})+(${s * eb})*sqrt(${rb})*I`) };
  } },
  { id: '24.G3', c: 24, l: 2, t: 'Puissances d’un nombre complexe', make() {
    // [LaTeX, sympy, |z|², argument jπ/12]
    const [tex, expr, r2, j] = pick([['1+i', '(1+I)', 2, 3], ['1-i', '(1-I)', 2, -3], ['-1+i', '(-1+I)', 2, 9], ['\\sqrt{3}+i', '(sqrt(3)+I)', 4, 2], ['\\sqrt{3}-i', '(sqrt(3)-I)', 4, -2],
      ['1+i\\sqrt{3}', '(1+sqrt(3)*I)', 4, 4], ['1-i\\sqrt{3}', '(1-sqrt(3)*I)', 4, -4], ['-1+i\\sqrt{3}', '(-1+sqrt(3)*I)', 4, 8],
      ['\\frac{1+i}{\\sqrt{2}}', '((1+I)/sqrt(2))', 1, 3], ['\\frac{\\sqrt{3}+i}{2}', '((sqrt(3)+I)/2)', 1, 2], ['\\frac{1+i\\sqrt{3}}{2}', '((1+sqrt(3)*I)/2)', 1, 4], ['\\frac{-1+i\\sqrt{3}}{2}', '((-1+sqrt(3)*I)/2)', 1, 8]]);
    const n = r2 === 1 ? ri(7, 120) : r2 === 2 ? ri(3, 12) : ri(3, 8);
    const rn = r2 === 1 ? [1, 1, 1] : r2 === 4 ? [2 ** n, 1, 1] : n % 2 ? [2 ** ((n - 1) / 2), 2, 1] : [2 ** (n / 2), 1, 1];
    const part = ([c, m, d]) => { const [k, mm] = sqf(rn[1] * m); return [fr(rn[0] * c * k, rn[2] * d), mm]; };
    const re = part(cosV(n * j)), im = part(cosV(n * j - 6));
    const terms = [re[0][0] ? surd(re[0], re[1]) : '', im[0][0] ? surd(im[0], im[1], true) : ''].filter(Boolean);
    return { q: `$\\left(${tex}\\right)^{${n}}$`, a: `$${terms.map((s, i) => (i && !s.startsWith('-') ? '+' : '') + s).join('')}$`, h: 'passer par la forme exponentielle', chk: zero(`${expr}**${n}`) };
  } },
  { id: '24.G4', c: 24, l: 1, t: 'Module', make() {
    const [a, b, c, d] = [nz(-5, 6), nz(-5, 6), nz(-4, 5), nz(-4, 5)], t = ri(0, 3), M = a * a + b * b, N = c * c + d * d, Z = (a, b) => `(${a}+(${b})*I)`;
    if (t === 0) return { q: `$|${cplx(a, b)}|$`, a: `$${root(1, M)}$`, chk: zero(`Abs${Z(a, b)}`) };
    if (t === 1) return { q: `$\\left|\\dfrac{${cplx(a, b)}}{${cplx(c, d)}}\\right|$`, a: `$${root(1, M * N, N)}$`, h: 'quotient des modules', chk: zero(`Abs(${Z(a, b)}/${Z(c, d)})`) };
    if (t === 2) return { q: `$|(${cplx(a, b)})(${cplx(c, d)})|$`, a: `$${root(1, M * N)}$`, h: 'produit des modules', chk: zero(`Abs(${Z(a, b)}*${Z(c, d)})`) };
    const u = nz(-2, 2), v = nz(-3, 3), n = ri(3, 6);
    return { q: `$\\left|(${cplx(u, v)})^{${n}}\\right|$`, a: `$${root(1, (u * u + v * v) ** n)}$`, h: '$|z^n|=|z|^n$', chk: zero(`Abs(${Z(u, v)}**${n})`) };
  } },
  { id: '24.G5', c: 24, l: 2, t: 'Factorisation par l’angle moitié', k: 'Factoriser par l’angle moitié.', make() {
    const [a, b] = until(() => [ri(1, 8), ri(0, 6)], ([a, b]) => a > b && (a - b) % 2 === 0), s = pick([1, -1]), E = k => (k ? `e^{${k === 1 ? '' : k}ix}` : '1'), d = (a - b) / 2;
    return { q: `$${b || s < 0 ? `${E(a)}${pm(s)}${E(b)}` : `1+${E(a)}`}$`, a: `$2${s > 0 ? '' : 'i'}${E((a + b) / 2)}\\${s > 0 ? 'cos' : 'sin'} ${d === 1 ? '' : d}x$`,
      h: `mettre $${E((a + b) / 2)}$ en facteur`, chk: zero(`exp(${a}*I*x)+(${s})*exp(${b}*I*x)`) };
  } },
  { id: '24.G6', c: 24, l: 2, t: 'Linéariser avec les formules d’Euler', k: 'Linéariser.', make() {
    const m = pick([1, 1, 2, 3]), u = k => (k * m === 1 ? 'x' : k * m + 'x'), X = u(1);
    const [q, terms, D, expr] = pick([
      [`\\cos^3 ${X}`, [[1, `\\cos ${u(3)}`], [3, `\\cos ${X}`]], 4, 'cos(u)**3'],
      [`\\sin^3 ${X}`, [[3, `\\sin ${X}`], [-1, `\\sin ${u(3)}`]], 4, 'sin(u)**3'],
      [`\\cos^4 ${X}`, [[1, `\\cos ${u(4)}`], [4, `\\cos ${u(2)}`], [3, '']], 8, 'cos(u)**4'],
      [`\\sin^4 ${X}`, [[1, `\\cos ${u(4)}`], [-4, `\\cos ${u(2)}`], [3, '']], 8, 'sin(u)**4'],
      [`\\cos^2 ${X}\\,\\sin^2 ${X}`, [[1, ''], [-1, `\\cos ${u(4)}`]], 8, 'cos(u)**2*sin(u)**2'],
      [`\\cos^2 ${X}\\,\\sin ${X}`, [[1, `\\sin ${u(3)}`], [1, `\\sin ${X}`]], 4, 'cos(u)**2*sin(u)'],
      [`\\sin^2 ${X}\\,\\cos ${X}`, [[1, `\\cos ${X}`], [-1, `\\cos ${u(3)}`]], 4, 'sin(u)**2*cos(u)'],
    ]);
    return { q: `$${q}$`, a: `$\\frac{${sum(terms)}}{${D}}$`, chk: zero(expr.replaceAll('u', `(${m}*x)`)) };
  } },

  // ---------- 25. Sommes et produits ----------
  { id: '25.G1', c: 25, l: 1, t: 'Somme de termes en progression arithmétique', make() {
    const t = ri(0, 3);
    if (t === 0) { const N = pick([10, 20, 30, 40, 50, 100, 200, ri(11, 60)]); return { q: `$\\sum_{k=1}^{${N}}k$`, a: `$${N * (N + 1) / 2}$`, h: '$\\frac{n(n+1)}{2}$', chk: zero(`sum(range(1,${N + 1}))`) }; }
    if (t === 1) { const N = ri(5, 40); return { q: `$1+3+5+\\dots+${2 * N - 1}$`, a: `$${N * N}$`, h: `$${N}$ termes ; nombre de termes × moyenne des extrêmes`, chk: zero(`sum(range(1,${2 * N},2))`) }; }
    const a = ri(0, 6), b = a + ri(5, 30), p = nz(-3, 5), q = ri(-6, 9);
    return { q: `$\\sum_{k=${a}}^{${b}}(${L(p, q, 'k')})$`, a: `$${(b - a + 1) * (p * (a + b) + 2 * q) / 2}$`, h: 'nombre de termes × moyenne des extrêmes', chk: zero(`sum(${p}*k+(${q}) for k in range(${a},${b + 1}))`) };
  } },
  { id: '25.G2', c: 25, l: 1, t: 'Somme géométrique', k: 'Calculer en fonction de $n$.', make() {
    const p = ri(0, 2), h = '$\\sum_{k=p}^{n}q^k=\\frac{q^{n+1}-q^p}{q-1}$';
    if (ri(0, 2)) {
      const a = pick([2, 3, 4, 5, -2, -3]), top = a > 0 ? `${a}^{n+1}-${a ** p}` : sum([[a ** p, ''], [-1, pn(a, 'n+1')]]), den = Math.abs(a - 1);
      return { q: `$\\sum_{k=${p}}^{n}${pn(a, 'k')}$`, a: `$${den === 1 ? top : `\\frac{${top}}{${den}}`}$`, h, chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,m)-sum(Rational(${a})**k for k in range(${p},m+1)) for m in range(${p},${p + 6})]` } };
    }
    const b = pick([2, 3]);
    return { q: `$\\sum_{k=${p}}^{n}\\frac{1}{${b}^{k}}$`, a: `$${fl(fr(b, b ** p * (b - 1)))}-\\frac{1}{${b === 2 ? '' : b - 1 + '\\cdot '}${b}^{n}}$`, h, chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,m)-sum(Rational(1,${b})**k for k in range(${p},m+1)) for m in range(${p},${p + 6})]` } };
  } },
  { id: '25.G3', c: 25, l: 1, t: 'Sommes télescopiques', make() {
    const t = ri(0, 2), a = ri(1, 5);
    if (t === 0) { const b = pick([9, 19, 24, 49, 99, a + ri(5, 30)]); return { q: `$\\sum_{k=${a}}^{${b}}\\frac{1}{k(k+1)}$`, a: `$${fl(fr(b + 1 - a, a * (b + 1)))}$`, h: '$\\frac{1}{k(k+1)}=\\frac{1}{k}-\\frac{1}{k+1}$', chk: zero(`sum(Rational(1,k*(k+1)) for k in range(${a},${b + 1}))`) }; }
    if (t === 1) { const b = a + ri(3, 25); return { q: `$\\sum_{k=${a}}^{${b}}\\frac{1}{(2k-1)(2k+1)}$`, a: `$${fl(fr(b - a + 1, (2 * a - 1) * (2 * b + 1)))}$`, h: '$\\frac{1}{(2k-1)(2k+1)}=\\frac{1}{2}\\left(\\frac{1}{2k-1}-\\frac{1}{2k+1}\\right)$', chk: zero(`sum(Rational(1,(2*k-1)*(2*k+1)) for k in range(${a},${b + 1}))`) }; }
    const v = a + ri(1, 5), conj = ri(0, 1);
    return { q: `$\\sum_{k=${a * a}}^{${v * v - 1}}${conj ? '\\frac{1}{\\sqrt{k+1}+\\sqrt{k}}' : '\\left(\\sqrt{k+1}-\\sqrt{k}\\right)'}$`, a: `$${v - a}$`, h: conj ? '$\\frac{1}{\\sqrt{k+1}+\\sqrt{k}}=\\sqrt{k+1}-\\sqrt{k}$' : 'les termes se simplifient de proche en proche',
      chk: zero(`sum(${conj ? '1/(sqrt(k+1)+sqrt(k))' : 'sqrt(k+1)-sqrt(k)'} for k in range(${a * a},${v * v}))`) };
  } },
  { id: '25.G4', c: 25, l: 1, t: 'Produits télescopiques, produits de puissances', make() {
    const t = ri(0, 4), a = ri(1, 5), b = a + ri(4, 30), N = ri(3, 12), c = pick([2, 3]);
    if (t === 0) return { q: `$\\prod_{k=${a}}^{${b}}\\frac{k+1}{k}$`, a: `$${fl(fr(b + 1, a))}$`, chk: zero(`prod(Rational(k+1,k) for k in range(${a},${b + 1}))`) };
    if (t === 1) return { q: `$\\prod_{k=${a + 1}}^{${b}}\\left(1-\\frac{1}{k}\\right)$`, a: `$${fl(fr(a, b))}$`, h: '$1-\\frac{1}{k}=\\frac{k-1}{k}$', chk: zero(`prod(1-Rational(1,k) for k in range(${a + 1},${b + 1}))`) };
    if (t === 2) return { q: `$\\prod_{k=2}^{${b}}\\left(1-\\frac{1}{k^2}\\right)$`, a: `$${fl(fr(b + 1, 2 * b))}$`, h: '$1-\\frac{1}{k^2}=\\frac{(k-1)(k+1)}{k^2}$', chk: zero(`prod(1-Rational(1,k**2) for k in range(2,${b + 1}))`) };
    if (t === 3) return { q: `$\\prod_{k=1}^{${N}}${c}^{k}$`, a: `$${c}^{${N * (N + 1) / 2}}$`, h: 'additionner les exposants', chk: zero(`prod(${c}**k for k in range(1,${N + 1}))`) };
    return { q: `$\\prod_{k=1}^{${N}}(${c}k)$`, a: `$${c}^{${N}}\\cdot ${N}!$`, chk: zero(`prod(${c}*k for k in range(1,${N + 1}))`) };
  } },
  { id: '25.G5', c: 25, l: 2, t: 'Sommes de carrés et de cubes', make() {
    const N = ri(4, 12), t = ri(0, 3), S1 = N * (N + 1) / 2, S2 = N * (N + 1) * (2 * N + 1) / 6;
    if (t === 0) return { q: `$\\sum_{k=1}^{${N}}k^2$`, a: `$${S2}$`, h: '$\\frac{n(n+1)(2n+1)}{6}$', chk: zero(`sum(k**2 for k in range(1,${N + 1}))`) };
    if (t === 1) return { q: `$\\sum_{k=1}^{${N}}k^3$`, a: `$${S1 * S1}$`, h: '$\\left(\\frac{n(n+1)}{2}\\right)^2$', chk: zero(`sum(k**3 for k in range(1,${N + 1}))`) };
    if (t === 2) return { q: `$\\sum_{k=1}^{${N}}k(k+1)$`, a: `$${S2 + S1}$`, h: '$\\frac{n(n+1)(n+2)}{3}$', chk: zero(`sum(k*(k+1) for k in range(1,${N + 1}))`) };
    const a = nz(-3, 3), b = nz(-4, 4);
    return { q: `$\\sum_{k=1}^{${N}}(${poly([b, a, 1], 'k')})$`, a: `$${S2 + a * S1 + b * N}$`, h: 'séparer en trois sommes', chk: zero(`sum(k**2+(${a})*k+(${b}) for k in range(1,${N + 1}))`) };
  } },
  { id: '25.G6', c: 25, l: 2, t: 'Sommes doubles', make() {
    const p = ri(2, 6), q = ri(2, 6), N = ri(3, 8), t = ri(0, 4), T = n => n * (n + 1) / 2;
    if (t === 0) { const a = ri(1, 3), b = ri(1, 3); return { q: `$\\sum_{i=1}^{${p}}\\sum_{j=1}^{${q}}(${sum([[a, 'i'], [b, 'j']])})$`, a: `$${a * q * T(p) + b * p * T(q)}$`, chk: zero(`sum(${a}*i+${b}*j for i in range(1,${p + 1}) for j in range(1,${q + 1}))`) }; }
    if (t === 1) return { q: `$\\sum_{i=1}^{${p}}\\sum_{j=1}^{${q}}ij$`, a: `$${T(p) * T(q)}$`, h: 'produit de deux sommes', chk: zero(`sum(i*j for i in range(1,${p + 1}) for j in range(1,${q + 1}))`) };
    if (t === 2) return { q: `$\\sum_{1\\leqslant i\\leqslant j\\leqslant ${N}}j$`, a: `$${N * (N + 1) * (2 * N + 1) / 6}$`, h: 'sommer d’abord sur $i$ : il reste $\\sum j^2$', chk: zero(`sum(j for j in range(1,${N + 1}) for i in range(1,j+1))`) };
    if (t === 3) return { q: `$\\sum_{i=1}^{${N}}\\sum_{j=1}^{i}j$`, a: `$${N * (N + 1) * (N + 2) / 6}$`, chk: zero(`sum(j for i in range(1,${N + 1}) for j in range(1,i+1))`) };
    return { q: `$\\sum_{1\\leqslant i<j\\leqslant ${N}}(j-i)$`, a: `$${(N - 1) * N * (N + 1) / 6}$`, h: 'regrouper selon la valeur de $j-i$', chk: zero(`sum(j-i for j in range(1,${N + 1}) for i in range(1,j))`) };
  } },
  { id: '25.G7', c: 25, l: 1, t: 'Coefficients binomiaux et factorielles', make() {
    const t = ri(0, 4), N = ri(5, 12);
    if (t === 0) { const k = ri(2, Math.min(4, N - 2)), up = ri(0, 1) ? k : N - k; return { q: `$\\binom{${N}}{${up}}$`, a: `$${binom(N, k)}$`, chk: zero(`binomial(${N},${up})`) }; }
    if (t === 1) { const d = ri(1, 3), M = ri(4, 20); let v = 1; for (let i = 1; i <= d; i++) v *= M + i; return { q: `$\\frac{${M + d}!}{${M}!}$`, a: `$${v}$`, chk: zero(`factorial(${M + d})/factorial(${M})`) }; }
    if (t === 2) { const j = pick([2, 3]), M = ri(5, 14); return { q: `$\\frac{${M}!}{${M - 2}!\\,${j}!}$`, a: `$${fl(fr(M * (M - 1), fact(j)))}$`, chk: zero(`factorial(${M})/(factorial(${M - 2})*factorial(${j}))`) }; }
    if (t === 3) { const k = ri(1, Math.min(4, N - 2)); return { q: `$\\binom{${N}}{${k}}+\\binom{${N}}{${k + 1}}$`, a: `$${binom(N + 1, k + 1)}$`, h: `formule de Pascal : $\\binom{${N + 1}}{${k + 1}}$`, chk: zero(`binomial(${N},${k})+binomial(${N},${k + 1})`) }; }
    const [q, a, expr] = pick([['\\frac{(n+1)!}{(n-1)!}', 'n(n+1)', 'factorial(m+1)/factorial(m-1)'], ['\\frac{n!}{(n-2)!}', 'n(n-1)', 'factorial(m)/factorial(m-2)'], ['\\frac{(n+2)!}{n!}', '(n+1)(n+2)', 'factorial(m+2)/factorial(m)'],
      ['\\binom{n}{2}', '\\frac{n(n-1)}{2}', 'binomial(m,2)'], ['\\binom{n+1}{2}-\\binom{n}{2}', 'n', 'binomial(m+1,2)-binomial(m,2)'], ['\\frac{(2n+2)!}{(2n)!}', '(2n+1)(2n+2)', 'factorial(2*m+2)/factorial(2*m)'],
      ['\\binom{n}{n-1}', 'n', 'binomial(m,m-1)'], ['\\binom{n+2}{n}', '\\frac{(n+1)(n+2)}{2}', 'binomial(m+2,m)'], ['\\frac{(n+1)!-n!}{(n-1)!}', 'n^2', '(factorial(m+1)-factorial(m))/factorial(m-1)']]);
    return { q: `$${q}$`, a: `$${a}$`, chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,m)-(${expr}) for m in range(3,9)]` } };
  } },
  { id: '25.G8', c: 25, l: 1, t: 'Coefficient d’un développement', make() {
    if (ri(0, 3)) {
      const [n, k, a, b] = until(() => { const n = ri(4, 7); return [n, ri(1, n - 1), pick([1, 2, 3, -1, -2]), pick([1, 2, -1, 3, -2])]; }, ([n, k, a, b]) => Math.abs(binom(n, k) * a ** k * b ** (n - k)) <= 20000);
      return { q: `Coefficient de $${pw('x', k)}$ dans $(${L(a, b)})^{${n}}$`, a: `$${binom(n, k) * a ** k * b ** (n - k)}$`, h: `$\\binom{${n}}{${k}}=${binom(n, k)}$`, chk: zero(`Poly(expand((${a}*x+(${b}))**${n}),x).coeff_monomial(x**${k})`) };
    }
    const n = pick([4, 6, 8]), a = pick([1, 2, -1, -2, 3]);
    return { q: `Terme constant de $\\left(x${pm(a)}\\frac{${Math.abs(a)}}{x}\\right)^{${n}}$`, a: `$${binom(n, n / 2) * a ** (n / 2)}$`, h: `c’est le terme $k=${n / 2}$ du binôme`, chk: zero(`expand((x+(${a})/x)**${n}).coeff(x,0)`) };
  } },
  { id: '25.G9', c: 25, l: 1, t: 'Sommes binomiales', k: 'Calculer en fonction de $n$ ($n\\geqslant 1$).', make() {
    if (!ri(0, 5)) return { q: '$\\sum_{k=0}^{n}k\\binom{n}{k}$', a: '$n2^{n-1}$', h: '$k\\binom{n}{k}=n\\binom{n-1}{k-1}$', chk: { k: 'val', f: 'lambda ANS: [ANS.subs(n,m)-sum(k*binomial(m,k) for k in range(m+1)) for m in range(1,8)]' } };
    const [a, b] = until(() => [nz(-3, 4), pick([1, 1, 1, 2, 3, -1])], ([a, b]) => a + b), k0 = ri(0, 3) ? 0 : 1, S = a + b;
    return { q: `$\\sum_{k=${k0}}^{n}\\binom{n}{k}${pn(a, 'k')}${pn(b, 'n-k')}$`, a: `$${sum([[1, pn(S)], ...(k0 ? [[-1, pn(b)]] : [])])}$`, h: 'binôme de Newton', chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,m)-sum(binomial(m,k)*(${a})**k*(${b})**(m-k) for k in range(${k0},m+1)) for m in range(1,8)]` } };
  } },

  // ---------- 26. Arithmétique ----------
  { id: '26.G1', c: 26, l: 1, t: 'Division euclidienne', k: 'Donner le quotient $q$ et le reste $r$ de la division euclidienne.', make() {
    const b = ri(3, 19), a = (ri(0, 2) ? 1 : -1) * ri(30, 400), q = Math.floor(a / b);
    return { q: `$${a}$ par $${b}$`, a: `$q=${q}$, $r=${a - b * q}$`, ...(a < 0 ? { h: 'le reste est toujours positif ou nul' } : {}), chk: { k: 'vals', f: `lambda ANS: [ANS[0]-divmod(${a},${b})[0], ANS[1]-divmod(${a},${b})[1]]` } };
  } },
  { id: '26.G2', c: 26, l: 2, t: 'Reste d’une puissance', make() {
    const m = pick([5, 7, 9, 10, 11, 13]), a = until(() => ri(2, 12), a => gcd(a, m) === 1 && a % m !== 1), n = ri(20, 2030);
    let ord = 1, r = 1;
    for (let v = a % m; v !== 1; v = v * a % m) ord++;
    for (let i = 0; i < n % ord; i++) r = r * a % m;
    return { q: m === 10 ? `Chiffre des unités de $${a}^{${n}}$` : `Reste de $${a}^{${n}}$ dans la division par $${m}$`, a: `$${r}$`, h: `$${a}^{${ord}}\\equiv 1\\ [${m}]$ et $${n}=${ord}\\times ${Math.floor(n / ord)}${n % ord ? `+${n % ord}` : ''}$`, chk: zero(`pow(${a},${n},${m})`) };
  } },
  { id: '26.G3', c: 26, l: 1, t: 'PGCD et PPCM', make() {
    const g = pick([6, 12, 15, 18, 21, 24, 14, 35, 27, 45, 16, 25, 36]), [u, v] = until(() => [ri(2, 11), ri(2, 11)], ([u, v]) => u < v && gcd(u, v) === 1), a = g * u, b = g * v, lc = !ri(0, 2);
    return { q: `$\\${lc ? 'operatorname{PPCM}' : 'PGCD'}(${a},${b})$`, a: `$${lc ? g * u * v : g}$`, h: lc ? `$\\PGCD(${a},${b})=${g}$ et $\\PGCD\\times\\operatorname{PPCM}=ab$` : 'algorithme d’Euclide, ou décomposition en facteurs premiers', chk: zero(`${lc ? 'ilcm' : 'igcd'}(${a},${b})`) };
  } },
  { id: '26.G4', c: 26, l: 1, t: 'Décomposition en facteurs premiers', k: 'Décomposer en produit de facteurs premiers.', make() {
    const E = until(() => [ri(0, 5), ri(0, 3), ri(0, 2), ri(0, 1), ri(0, 1), ri(0, 1)], E => primeVal(E) >= 60 && primeVal(E) <= 5000 && E.filter(Boolean).length >= 2);
    return { q: `$${primeVal(E)}$`, a: `$${primeTex(E)}$`, chk: zero(String(primeVal(E))) };
  } },
  { id: '26.G5', c: 26, l: 2, t: 'Congruence linéaire', k: 'Résoudre dans $\\Z$.', make() {
    const m = pick([7, 11, 13, 17, 19]), a = ri(2, m - 1), b = ri(1, m - 1);
    let inv = 1; while (a * inv % m !== 1) inv++;
    return { q: `$${a}x\\equiv ${b}\\ [${m}]$`, a: `$x\\equiv ${b * inv % m}\\ [${m}]$`, h: `l’inverse de $${a}$ modulo $${m}$ est $${inv}$`, chk: { k: 'txt', f: `lambda ANS: [(${a}*ints(ANS)[0]-${b}) % ${m}, ints(ANS)[1]-${m}, 0 <= ints(ANS)[0] < ${m}]` } };
  } },
  { id: '26.G6', c: 26, l: 1, t: 'Nombre de diviseurs', make() {
    const E = until(() => [ri(0, 5), ri(0, 3), ri(0, 2), ri(0, 1)], E => primeVal(E) >= 24 && primeVal(E) <= 3000 && E.filter(Boolean).length >= 2);
    return { q: `Nombre de diviseurs positifs de $${primeVal(E)}$`, a: `$${E.reduce((s, e) => s * (e + 1), 1)}$`, h: `$${primeVal(E)}=${primeTex(E)}$ : multiplier les (exposants $+1$)`, chk: zero(`divisor_count(${primeVal(E)})`) };
  } },
  { id: '26.G7', c: 26, l: 2, t: 'Relation de Bézout', k: 'Donner un couple $(u,v)$ d’entiers qui convient.', make() {
    const [a, b] = until(() => [ri(5, 40), ri(3, 30)], ([a, b]) => a > b && gcd(a, b) === 1);
    let [r0, r1, u0, u1, v0, v1] = [a, b, 1, 0, 0, 1];
    while (r1) { const q = Math.floor(r0 / r1); [r0, r1, u0, u1, v0, v1] = [r1, r0 - q * r1, u1, u0 - q * u1, v1, v0 - q * v1]; }
    return { q: `$${a}u+${b}v=1$`, a: `par exemple $(${u0},${v0})$`, h: 'remonter l’algorithme d’Euclide', chk: { k: 'tuples', f: `lambda T: [${a}*T[0][0]+${b}*T[0][1]-1, len(T)-1]` } };
  } },
  { id: '26.G8', c: 26, l: 1, t: 'Critères de divisibilité : reste par 3, 9 ou 11', make() {
    const N = ri(10000, 9999999), m = pick([3, 9, 9, 11, 11]);
    return { q: `Reste de $${String(N).replace(/\B(?=(\d{3})+$)/g, '\\,')}$ dans la division par $${m}$`, a: `$${N % m}$`, h: m === 11 ? 'somme alternée des chiffres, en partant des unités' : 'somme des chiffres', chk: zero(`${N} % ${m}`) };
  } },
  { id: '26.G9', c: 26, l: 2, t: 'Système de deux congruences', k: 'Résoudre dans $\\Z$.', make() {
    const [m, n] = pick([[3, 4], [3, 5], [4, 5], [3, 7], [5, 7], [4, 7], [2, 9], [5, 6], [3, 8], [5, 8]]), a = ri(0, m - 1), b = ri(0, n - 1);
    let r = 0; while (r % m !== a || r % n !== b) r++;
    return { q: `$\\begin{cases}x\\equiv ${a}\\ [${m}]\\\\x\\equiv ${b}\\ [${n}]\\end{cases}$`, a: `$x\\equiv ${r}\\ [${m * n}]$`, chk: { k: 'txt', f: `lambda ANS: [ints(ANS)[0] % ${m} - ${a}, ints(ANS)[0] % ${n} - ${b}, ints(ANS)[1]-${m * n}, 0 <= ints(ANS)[0] < ${m * n}]` } };
  } },

  // ---------- 27. Séries numériques ----------
  { id: '27.G1', c: 27, l: 1, t: 'Séries géométriques', make() {
    const t = ri(0, 2), p = ri(0, 2), b = ri(2, 5);
    if (t === 0) { const a = until(() => nz(-4, 4), a => Math.abs(a) < b && gcd(a, b) === 1); return { q: `$\\sum_{n=${p}}^{+\\infty}\\left(${fl([a, b])}\\right)^{n}$`, a: `$${fl(fr(a ** p * b, b ** p * (b - a)))}$`, h: 'premier terme $\\times\\ \\frac{1}{1-q}$', chk: zero(`ssum(lambda k: Rational(${a},${b})**k, ${p})`) }; }
    if (t === 1) { const c = ri(1, 6); return { q: `$\\sum_{n=${p}}^{+\\infty}\\frac{${c}}{${b}^{n}}$`, a: `$${fl(fr(c * b, b ** p * (b - 1)))}$`, h: 'premier terme $\\times\\ \\frac{1}{1-q}$', chk: zero(`ssum(lambda k: ${c}*Rational(1,${b})**k, ${p})`) }; }
    const a = until(() => nz(-3, 3), a => Math.abs(a) < b * b);
    return { q: `$\\sum_{n=0}^{+\\infty}\\frac{${a === 1 ? 1 : pn(a)}}{${b}^{2n}}$`, a: `$${fl(fr(b * b, b * b - a))}$`, h: `raison $${fl(fr(a, b * b))}$`, chk: zero(`ssum(lambda k: Rational(${a},${b * b})**k, 0)`) };
  } },
  { id: '27.G2', c: 27, l: 1, t: 'Séries exponentielles', make() {
    const t = ri(0, 4), top = a => (a === 1 ? '1' : pn(a)), h = '$\\sum_{n\\geqslant 0}\\frac{x^n}{n!}=e^x$';
    if (t === 0) { const a = pick([1, 2, 3, -1, -2]); return { q: `$\\sum_{n=0}^{+\\infty}\\frac{${top(a)}}{n!}$`, a: `$${a === 1 ? 'e' : a === -1 ? '\\frac{1}{e}' : `e^{${a}}`}$`, h, chk: zero(`ssum(lambda k: Rational(${a})**k/factorial(k), 0)`) }; }
    if (t === 1) { const p = ri(1, 3); return { q: `$\\sum_{n=${p}}^{+\\infty}\\frac{1}{n!}$`, a: `$e-${['1', '2', '\\frac{5}{2}'][p - 1]}$`, h, chk: zero(`ssum(lambda k: 1/factorial(k), ${p})`) }; }
    if (t === 2) { const c = ri(1, 4), al = pick([1, 1, 2]); return { q: `$\\sum_{n=0}^{+\\infty}\\frac{${L(al, c, 'n')}}{n!}$`, a: `$${al + c}e$`, h: '$\\frac{n}{n!}=\\frac{1}{(n-1)!}$', chk: zero(`ssum(lambda k: (${al}*k+${c})/factorial(k), 0)`) }; }
    if (t === 3) { const a = pick([2, 3, -1, 1]); return { q: `$\\sum_{n=1}^{+\\infty}\\frac{${top(a)}}{(n-1)!}$`, a: `$${a === 1 ? 'e' : a === -1 ? '-\\frac{1}{e}' : `${a}e^{${a}}`}$`, h, chk: zero(`ssum(lambda k: Rational(${a})**k/factorial(k-1), 1)`) }; }
    const a = pick([1, 2, -1]);
    return { q: `$\\sum_{n=0}^{+\\infty}\\frac{${top(a)}}{(n+1)!}$`, a: `$${a === 1 ? 'e-1' : a === 2 ? '\\frac{e^{2}-1}{2}' : '1-\\frac{1}{e}'}$`, h, chk: zero(`ssum(lambda k: Rational(${a})**k/factorial(k+1), 0)`) };
  } },
  { id: '27.G3', c: 27, l: 1, t: 'Séries télescopiques', make() {
    if (!ri(0, 4)) {
      const [q, a, expr, p, h] = pick([['\\frac{1}{4n^2-1}', '\\frac{1}{2}', '1/(4*k**2-1)', 1, '$\\frac{1}{4n^2-1}=\\frac{1}{2}\\left(\\frac{1}{2n-1}-\\frac{1}{2n+1}\\right)$'],
        ['\\ln\\left(1-\\frac{1}{n^2}\\right)', '-\\ln 2', 'log(1-1/k**2)', 2, '$1-\\frac{1}{n^2}=\\frac{(n-1)(n+1)}{n^2}$'], ['\\frac{2n+1}{n^2(n+1)^2}', '1', '(2*k+1)/(k**2*(k+1)**2)', 1, '$\\frac{2n+1}{n^2(n+1)^2}=\\frac{1}{n^2}-\\frac{1}{(n+1)^2}$']]);
      return { q: `$\\sum_{n=${p}}^{+\\infty}${q}$`, a: `$${a}$`, h, chk: zero(`ssum(lambda k: ${expr}, ${p})`) };
    }
    const a = ri(0, 3), d = ri(1, 3), p = ri(a ? 0 : 1, 3), c = pick([1, 1, 2, 3, 6]), F = k => (k ? `(n+${k})` : 'n'), G = k => (k ? `n+${k}` : 'n');
    let val = [0, 1]; for (let j = 0; j < d; j++) val = radd(val, fr(c, d * (p + a + j)));
    return { q: `$\\sum_{n=${p}}^{+\\infty}\\frac{${c}}{${F(a)}${F(a + d)}}$`, a: `$${fl(val)}$`, h: `$\\frac{1}{${F(a)}${F(a + d)}}=${d === 1 ? '' : `\\frac{1}{${d}}\\left(`}\\frac{1}{${G(a)}}-\\frac{1}{${G(a + d)}}${d === 1 ? '' : '\\right)'}$`,
      chk: zero(`ssum(lambda k: Rational(${c})/((k+${a})*(k+${a + d})), ${p})`) };
  } },
  { id: '27.G4', c: 27, l: 2, t: 'Séries géométriques dérivées', make() {
    const b = ri(2, 5), t = ri(0, 2), h = '$\\sum_{n\\geqslant 1}nx^{n-1}=\\frac{1}{(1-x)^2}$';
    if (t === 0) return { q: `$\\sum_{n=1}^{+\\infty}\\frac{n}{${b}^{n}}$`, a: `$${fl(fr(b, (b - 1) ** 2))}$`, h, chk: zero(`ssum(lambda k: k*Rational(1,${b})**k, 1)`) };
    if (t === 1) { const a = ri(1, 3), c = nz(-3, 4); return { q: `$\\sum_{n=0}^{+\\infty}\\frac{${L(a, c, 'n')}}{${b}^{n}}$`, a: `$${fl(radd(fr(a * b, (b - 1) ** 2), fr(c * b, b - 1)))}$`, h, chk: zero(`ssum(lambda k: (${a}*k+(${c}))*Rational(1,${b})**k, 0)`) }; }
    const [p, q] = until(() => [nz(-3, 3), ri(2, 5)], ([p, q]) => Math.abs(p) < q && gcd(p, q) === 1);
    return { q: `$\\sum_{n=1}^{+\\infty}n\\left(${fl([p, q])}\\right)^{n-1}$`, a: `$${fl(fr(q * q, (q - p) ** 2))}$`, h, chk: zero(`ssum(lambda k: k*Rational(${p},${q})**(k-1), 1)`) };
  } },
  { id: '27.G5', c: 27, l: 2, t: 'Autour de $\\sum\\frac{1}{n^2}$', k: 'Calculer, sachant que $\\sum_{n=1}^{+\\infty}\\frac{1}{n^2}=\\frac{\\pi^2}{6}$.', make() {
    const pi2 = (n, d) => { [n, d] = fr(n, d); return `${n < 0 ? '-' : ''}\\frac{${Math.abs(n) === 1 ? '' : Math.abs(n)}\\pi^2}{${d}}`; }, t = ri(0, 5);
    if (t === 0) { const p = ri(2, 4); let s = [0, 1]; for (let k = 1; k < p; k++) s = radd(s, [1, k * k]); return { q: `$\\sum_{n=${p}}^{+\\infty}\\frac{1}{n^2}$`, a: `$\\frac{\\pi^2}{6}-${fl(s)}$`, chk: zero(`ssum(lambda k: 1/k**2, ${p})`) }; }
    if (t === 1) { const a = ri(2, 5), c = ri(1, 6); return { q: `$\\sum_{n=1}^{+\\infty}\\frac{${c}}{(${a}n)^2}$`, a: `$${pi2(c, 6 * a * a)}$`, chk: zero(`ssum(lambda k: ${c}/(${a}*k)**2, 1)`) }; }
    if (t === 2) return { q: '$\\sum_{n=0}^{+\\infty}\\frac{1}{(2n+1)^2}$', a: '$\\frac{\\pi^2}{8}$', h: 'séparer les indices pairs et impairs', chk: zero('ssum(lambda k: 1/(2*k+1)**2, 0)') };
    if (t === 3) { const s = pick([1, -1]); return { q: `$\\sum_{n=1}^{+\\infty}\\frac{(-1)^{n${s > 0 ? '+1' : ''}}}{n^2}$`, a: `$${pi2(s, 12)}$`, h: 'séparer les indices pairs et impairs', chk: zero(`ssum(lambda k: (${-s})*(-1)**k/k**2, 1)`) }; }
    if (t === 4) return { q: '$\\sum_{n=1}^{+\\infty}\\frac{1}{n^2(n+1)}$', a: '$\\frac{\\pi^2}{6}-1$', h: '$\\frac{1}{n^2(n+1)}=\\frac{1}{n^2}-\\frac{1}{n(n+1)}$', chk: zero('ssum(lambda k: 1/(k**2*(k+1)), 1)') };
    return { q: '$\\sum_{n=1}^{+\\infty}\\frac{1}{n^2(n+1)^2}$', a: '$\\frac{\\pi^2}{3}-3$', h: '$\\frac{1}{n(n+1)}=\\frac{1}{n}-\\frac{1}{n+1}$, à élever au carré', chk: zero('ssum(lambda k: 1/(k**2*(k+1)**2), 1)') };
  } },

  // ---------- 28. Permutations ----------
  { id: '28.G1', c: 28, l: 1, t: 'Composer deux permutations', make() {
    const P = () => until(() => perm(5), s => s.filter((v, i) => v === i + 1).length <= 1), s = P(), t = P(), st = ri(0, 1), [f, g] = st ? [s, t] : [t, s];
    return { q: '${\\sigma=' + two(s) + '}$, ${\\tau=' + two(t) + '}$ : $' + (st ? '\\sigma\\circ\\tau' : '\\tau\\circ\\sigma') + '$', a: `$${two(g.map(v => f[v - 1]))}$`,
      chk: { k: 'mat', f: `lambda ANS: [ANS[1,j]-pcomp(${JSON.stringify(f)},${JSON.stringify(g)})[j] for j in range(5)]+[ANS[0,j]-j-1 for j in range(5)]` } };
  } },
  { id: '28.G2', c: 28, l: 1, t: 'Décomposer en cycles à supports disjoints', k: 'Décomposer en produit de cycles à supports disjoints.', make() {
    const n = ri(6, 8), s = until(() => perm(n), s => s.filter((v, i) => v === i + 1).length <= 2);
    return { q: `$${two(s)}$`, a: `$${cycTex(cycles(s))}$`, chk: { k: 'txt', f: `lambda ANS: [cyc(ANS, ${n}) == ${JSON.stringify(s)}]` } };
  } },
  { id: '28.G3', c: 28, l: 1, t: 'Signature', make() {
    const sig = C => C.reduce((e, c) => e * (c.length % 2 ? 1 : -1), 1);
    if (ri(0, 1)) { const s = perm(ri(5, 7)), C = cycles(s); return { q: `$\\sigma=${two(s)}$`, a: `$\\varepsilon(\\sigma)=${sig(C)}$`, h: `$\\sigma=${cycTex(C)}$`, chk: zero(`Permutation([v-1 for v in ${JSON.stringify(s)}]).signature()`) }; }
    const C = Array.from({ length: ri(2, 4) }, () => shuffled([1, 2, 3, 4, 5, 6]).slice(0, ri(2, 4)));
    return { q: `$\\sigma=${cycTex(C)}$`, a: `$\\varepsilon(\\sigma)=${sig(C)}$`, h: 'un cycle de longueur $p$ a pour signature $(-1)^{p-1}$', chk: zero(`prod(Permutation([[v-1 for v in c]], size=6).signature() for c in ${JSON.stringify(C)})`) };
  } },
  { id: '28.G4', c: 28, l: 1, t: 'Ordre d’une permutation', make() {
    const n = ri(6, 9), s = perm(n), C = cycles(s), asCycles = ri(0, 1);
    return { q: `Ordre de $\\sigma=${asCycles ? cycTex(C) : two(s)}$${asCycles ? ` dans $\\mathfrak{S}_{${n}}$` : ''}`, a: `$${C.reduce((l, c) => lcm(l, c.length), 1)}$`, h: 'PPCM des longueurs des cycles', chk: zero(`Permutation([v-1 for v in ${JSON.stringify(s)}]).order()`) };
  } },
  { id: '28.G5', c: 28, l: 1, t: 'Inverse d’une permutation', make() {
    const n = ri(5, 7), s = until(() => perm(n), s => cycles(s).some(c => c.length >= 3)), inv = [];
    s.forEach((v, i) => { inv[v - 1] = i + 1; });
    if (ri(0, 1)) return { q: `$\\sigma=${two(s)}$ : $\\sigma^{-1}$`, a: `$${two(inv)}$`, chk: { k: 'mat', f: `lambda ANS: [pcomp(${JSON.stringify(s)}, [int(ANS[1,j]) for j in range(${n})])[j]-j-1 for j in range(${n})]` } };
    return { q: `$\\sigma=${cycTex(cycles(s))}$ : $\\sigma^{-1}$`, a: `$${cycTex(cycles(inv))}$`, h: 'parcourir chaque cycle à l’envers', chk: { k: 'txt', f: `lambda ANS: [pcomp(${JSON.stringify(s)}, cyc(ANS, ${n})) == list(range(1,${n + 1}))]` } };
  } },
  { id: '28.G6', c: 28, l: 2, t: 'Puissance d’une permutation', make() {
    const n = ri(5, 8), s = until(() => perm(n), s => { const C = cycles(s); return C.length <= 2 && C.some(c => c.length >= 3) && C.flat().length >= n - 1; });
    const C = cycles(s), ord = C.reduce((l, c) => lcm(l, c.length), 1), k = ri(10, 2030);
    let r = s.map((_, i) => i + 1);
    for (let i = 0; i < k % ord; i++) r = r.map(v => s[v - 1]);
    return { q: `$\\sigma=${cycTex(C)}$ : $\\sigma^{${k}}$`, a: `$${cycTex(cycles(r))}$`, h: `$\\sigma$ est d’ordre $${ord}$ et $${k}=${ord}\\times ${Math.floor(k / ord)}${k % ord ? `+${k % ord}` : ''}$`, chk: { k: 'txt', f: `lambda ANS: [cyc(ANS, ${n}) == ppow(${JSON.stringify(s)}, ${k})]` } };
  } },

  // ---------- 29. Produit scalaire ----------
  { id: '29.G1', c: 29, l: 1, t: 'Bilinéarité du produit scalaire', make() {
    const a = ri(1, 4), b = ri(1, 4), c = until(() => ri(-12, 12), c => Math.abs(c) < a * b), [p, q, r, s] = [nz(-3, 3), nz(-3, 3), nz(-3, 3), nz(-3, 3)], lc = (p, q) => sum([[p, 'u'], [q, 'v']]);
    const given = `$\\|u\\|=${a}$, $\\|v\\|=${b}$, $\\langle u,v\\rangle=${c}$`;
    if (ri(0, 1)) return { q: `${given} : $\\|${lc(p, q)}\\|^2$`, a: `$${p * p * a * a + 2 * p * q * c + q * q * b * b}$`, chk: zero(`bil(${p},${q},${p},${q},${a * a},${b * b},${c})`) };
    return { q: `${given} : $\\langle ${lc(p, q)},${lc(r, s)}\\rangle$`, a: `$${p * r * a * a + (p * s + q * r) * c + q * s * b * b}$`, chk: zero(`bil(${p},${q},${r},${s},${a * a},${b * b},${c})`) };
  } },
  { id: '29.G2', c: 29, l: 1, t: 'Projeté orthogonal sur une droite', make() {
    const d = ri(2, 3), a = until(() => Array.from({ length: d }, () => ri(-2, 2)), a => dot(a, a) <= 9 && a.filter(Boolean).length >= 2), u = until(() => Array.from({ length: d }, () => ri(-4, 5)), u => dot(u, a));
    const N = dot(a, a), k = dot(u, a);
    return { q: `Projeté orthogonal de $u=${vec(u)}$ sur $\\Vect\\big(${vec(a)}\\big)$`, a: `$\\left(${a.map(x => fl(fr(k * x, N))).join(',')}\\right)$`, h: `$\\frac{\\langle u,a\\rangle}{\\|a\\|^2}\\,a$, avec $\\langle u,a\\rangle=${k}$ et $\\|a\\|^2=${N}$`,
      chk: { k: 'tuples', f: `lambda T: list((lambda u, a: Matrix(T[0])-u.dot(a)*a/a.dot(a))(Matrix(${JSON.stringify(u)}), Matrix(${JSON.stringify(a)})))` } };
  } },
  { id: '29.G3', c: 29, l: 1, t: 'Distance d’un point à une droite ou à un plan', make() {
    if (ri(0, 1)) {
      const n = pick([[1, 2, 2], [2, 3, 6], [2, 1, 2], [4, 4, 7], [1, 4, 8], [2, 6, 9], [6, 2, 3], [0, 3, 4], [2, 2, 1], [3, 0, 4]]).map(v => v * pick([1, -1])), d = ri(-6, 6), M = until(() => [ri(-3, 4), ri(-3, 4), ri(-3, 4)], M => dot(n, M) !== d);
      return { q: `Distance de $M${vec(M)}$ au plan d’équation $${sum(n.map((v, i) => [v, 'xyz'[i]]))}=${d}$`, a: `$${fl(fr(Math.abs(dot(n, M) - d), Math.round(Math.sqrt(dot(n, n)))))}$`, h: '$\\frac{|ax_0+by_0+cz_0-d|}{\\sqrt{a^2+b^2+c^2}}$',
        chk: zero(`Abs(Matrix(${JSON.stringify(n)}).dot(Matrix(${JSON.stringify(M)}))-(${d}))/Matrix(${JSON.stringify(n)}).norm()`) };
    }
    const n = pick([[3, 4], [4, 3], [5, 12], [12, 5], [8, 15], [6, 8], [15, 8]]).map(v => v * pick([1, -1])), c = ri(-9, 9), M = until(() => [ri(-5, 6), ri(-5, 6)], M => dot(n, M) + c);
    return { q: `Distance de $M${vec(M)}$ à la droite d’équation $${sum([[n[0], 'x'], [n[1], 'y'], [c, '']])}=0$`, a: `$${fl(fr(Math.abs(dot(n, M) + c), Math.round(Math.sqrt(dot(n, n)))))}$`, h: '$\\frac{|ax_0+by_0+c|}{\\sqrt{a^2+b^2}}$',
      chk: zero(`Abs(Matrix(${JSON.stringify(n)}).dot(Matrix(${JSON.stringify(M)}))+(${c}))/Matrix(${JSON.stringify(n)}).norm()`) };
  } },
  { id: '29.G4', c: 29, l: 1, t: 'Produit vectoriel', make() {
    const cross = (u, v) => [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
    const [u, v] = until(() => [[ri(-3, 4), ri(-3, 4), ri(-3, 4)], [ri(-3, 4), ri(-3, 4), ri(-3, 4)]], ([u, v]) => cross(u, v).some(Boolean));
    return { q: `$${vec(u)}\\wedge${vec(v)}$`, a: `$${vec(cross(u, v))}$`, chk: { k: 'tuples', f: `lambda T: list(Matrix(T[0])-Matrix(${JSON.stringify(u)}).cross(Matrix(${JSON.stringify(v)})))` } };
  } },
  { id: '29.G5', c: 29, l: 2, t: 'Matrice d’une projection ou d’une symétrie orthogonale', k: 'Donner la matrice dans la base canonique.', make() {
    const a = pick([[1, 1], [1, -1], [1, 2], [2, 1], [1, -2], [3, 4], [1, 3], [1, 1, 1], [1, 2, 2], [1, 1, 0], [1, -1, 1], [2, 1, 2], [1, 2, -1], [1, 1, 2], [1, 0, -1], [2, -1, 2]]), d = a.length, N = dot(a, a), t = ri(0, 3);
    const M = a.map((x, i) => a.map((y, j) => { const v = x * y, I = i === j ? N : 0; return [v, 2 * v - I, I - v, I - 2 * v][t]; }));
    const g = M.flat().reduce((g, v) => gcd(g, v), N), eq = `$${sum(a.map((v, i) => [v, 'xyz'[i]]))}=0$`, P = '(a*a.T/a.dot(a))';
    const what = [`Projection orthogonale sur $\\Vect\\big(${vec(a)}\\big)$`, `Symétrie orthogonale par rapport à $\\Vect\\big(${vec(a)}\\big)$`,
      `Projection orthogonale sur ${d === 2 ? 'la droite' : 'le plan'} d’équation ${eq}`, `Symétrie orthogonale par rapport ${d === 2 ? 'à la droite' : 'au plan'} d’équation ${eq}`][t];
    return { q: what, a: `$${N === g ? '' : `\\frac{1}{${N / g}}`}${mat(M.map(r => r.map(v => v / g)))}$`, h: ['$P=\\frac{1}{\\|a\\|^2}\\,a\\,a^{\\mathsf T}$', '$2P-I$, avec $P=\\frac{1}{\\|a\\|^2}\\,a\\,a^{\\mathsf T}$', '$I-\\frac{1}{\\|a\\|^2}\\,a\\,a^{\\mathsf T}$, avec $a$ normal', '$I-\\frac{2}{\\|a\\|^2}\\,a\\,a^{\\mathsf T}$, avec $a$ normal'][t],
      chk: { k: 'mat', f: `lambda ANS: list((lambda a: ANS-(${[P, `2*${P}-eye(${d})`, `eye(${d})-${P}`, `eye(${d})-2*${P}`][t]}))(Matrix(${JSON.stringify(a)})))` } };
  } },
  { id: '29.G6', c: 29, l: 2, t: 'Produit scalaire intégral de polynômes', make() {
    const [lo, hi] = pick([[0, 1], [-1, 1]]), P = () => pick([[0, 1], [1, 1], [-1, 1], [0, 0, 1], [1, 0, 1], [0, 1, 1], [1], [-1, 2], [0, 2], [1, 0, -1], [0, -1, 1]]);
    const p = P(), norm = !ri(0, 3), q = norm ? p : until(P, q => String(q) !== String(p));
    let val = [0, 1];
    p.forEach((u, i) => q.forEach((v, j) => { val = radd(val, fr(u * v * (hi ** (i + j + 1) - lo ** (i + j + 1)), i + j + 1)); }));
    return { q: `Pour $\\langle P,Q\\rangle=\\int_{${lo}}^{${hi}}P(t)Q(t)\\,\\dd t$ : $${norm ? `\\|${poly(p, 'X')}\\|^2` : `\\langle ${poly(p, 'X')},${poly(q, 'X')}\\rangle`}$`, a: `$${fl(val)}$`,
      chk: zero(`integrate((${ppy(p)})*(${ppy(q)}),(x,${lo},${hi}))`) };
  } },
  { id: '29.G7', c: 29, l: 1, t: 'Produit scalaire et norme de matrices', k: 'Avec $\\langle A,B\\rangle=\\tr(A^{\\mathsf T}B)$.', make() {
    const A = until(() => rmat(2, 2, () => ri(-3, 4)), A => A.flat().some(Boolean)), B = rmat(2, 2, () => ri(-3, 4));
    if (ri(0, 2)) return { q: `$\\left\\langle${mat(A)},${mat(B)}\\right\\rangle$`, a: `$${dot(A.flat(), B.flat())}$`, h: 'somme des produits des coefficients de même place', chk: zero(`(${py(A)}.T*${py(B)}).trace()`) };
    return { q: `$\\left\\|${mat(A)}\\right\\|$`, a: `$${root(1, dot(A.flat(), A.flat()))}$`, h: 'racine de la somme des carrés des coefficients', chk: zero(`sqrt((${py(A)}.T*${py(A)}).trace())`) };
  } },

  // ---------- 30. Fonctions de deux variables ----------
  { id: '30.G1', c: 30, l: 1, t: 'Dérivée partielle d’un polynôme', make() {
    const T = rpoly2(4), v = pick(['x', 'y']);
    return { q: `$f(x,y)=${P2(T)}$ : $\\dfrac{\\partial f}{\\partial ${v}}$`, a: `$${P2(dP(T, v))}$`, chk: zero(`diff(${P2py(T)},${v})`) };
  } },
  { id: '30.G2', c: 30, l: 1, t: 'Dérivée partielle : fonctions usuelles', make() {
    const [a, b] = until(() => [ri(1, 4), nz(-3, 4)], ([a, b]) => gcd(a, b) === 1), v = pick(['x', 'y']), c = v === 'x' ? a : b, w = v === 'x' ? 'y' : 'x', lin = sum([[a, 'x'], [b, 'y']]), LIN = `((${a})*x+(${b})*y)`, co = k => (k === 1 ? '' : k === -1 ? '-' : k);
    const [f, d, expr] = pick([
      [`e^{${lin}}`, `${co(c)}e^{${lin}}`, `exp${LIN}`], [`\\ln(${lin})`, `${c < 0 ? '-' : ''}\\frac{${Math.abs(c)}}{${lin}}`, `log${LIN}`],
      [`\\sin(${lin})`, `${co(c)}\\cos(${lin})`, `sin${LIN}`], [`\\cos(${lin})`, `${co(-c)}\\sin(${lin})`, `cos${LIN}`],
      ['e^{xy}', `${w}e^{xy}`, 'exp(x*y)'], ['\\sin(xy)', `${w}\\cos(xy)`, 'sin(x*y)'], ['\\ln(x^2+y^2)', `\\frac{2${v}}{x^2+y^2}`, 'log(x**2+y**2)'],
      ['\\frac{x}{y}', v === 'x' ? '\\frac{1}{y}' : '-\\frac{x}{y^2}', 'x/y'], ['\\arctan\\frac{y}{x}', v === 'x' ? '-\\frac{y}{x^2+y^2}' : '\\frac{x}{x^2+y^2}', 'atan(y/x)'],
      ['\\sqrt{x^2+y^2}', `\\frac{${v}}{\\sqrt{x^2+y^2}}`, 'sqrt(x**2+y**2)'], ['x^y', v === 'x' ? 'yx^{y-1}' : 'x^y\\ln x', 'x**y'], ['\\frac{xy}{x+y}', `\\frac{${w}^2}{(x+y)^2}`, 'x*y/(x+y)'],
    ]);
    return { q: `$f(x,y)=${f}$ : $\\dfrac{\\partial f}{\\partial ${v}}$`, a: `$${d}$`, chk: zero(`diff(${expr},${v})`) };
  } },
  { id: '30.G3', c: 30, l: 1, t: 'Gradient en un point', make() {
    const T = rpoly2(3), x0 = nz(-2, 3), y0 = nz(-2, 3), at = `.subs({x:${x0},y:${y0}})`;
    return { q: `$f(x,y)=${P2(T)}$ : $\\nabla f(${x0},${y0})$`, a: `$(${ev2(dP(T, 'x'), x0, y0)},${ev2(dP(T, 'y'), x0, y0)})$`, chk: { k: 'tuples', f: `lambda T: [T[0][0]-diff(${P2py(T)},x)${at}, T[0][1]-diff(${P2py(T)},y)${at}]` } };
  } },
  { id: '30.G4', c: 30, l: 2, t: 'Dérivées partielles secondes', make() {
    const [name, v1, v2] = pick([['\\dfrac{\\partial^2 f}{\\partial x^2}', 'x', 'x'], ['\\dfrac{\\partial^2 f}{\\partial x\\,\\partial y}', 'x', 'y'], ['\\dfrac{\\partial^2 f}{\\partial y^2}', 'y', 'y']]);
    if (ri(0, 1)) { const T = until(() => rpoly2(4), T => dP(dP(T, v1), v2).length); return { q: `$f(x,y)=${P2(T)}$ : $${name}$`, a: `$${P2(dP(dP(T, v1), v2))}$`, chk: zero(`diff(${P2py(T)},${v1},${v2})`) }; }
    const [a, b] = until(() => [ri(1, 4), nz(-3, 4)], ([a, b]) => gcd(a, b) === 1), k = (v1 === 'x' ? a : b) * (v2 === 'x' ? a : b), lin = sum([[a, 'x'], [b, 'y']]), LIN = `((${a})*x+(${b})*y)`, co = k => (k === 1 ? '' : k === -1 ? '-' : k);
    const [f, d, expr] = pick([[`e^{${lin}}`, `${co(k)}e^{${lin}}`, `exp${LIN}`], [`\\sin(${lin})`, `${co(-k)}\\sin(${lin})`, `sin${LIN}`], [`\\cos(${lin})`, `${co(-k)}\\cos(${lin})`, `cos${LIN}`],
      [`\\ln(${lin})`, `${k > 0 ? '-' : ''}\\frac{${Math.abs(k)}}{(${lin})^2}`, `log${LIN}`]]);
    return { q: `$f(x,y)=${f}$ : $${name}$`, a: `$${d}$`, chk: zero(`diff(${expr},${v1},${v2})`) };
  } },
  { id: '30.G5', c: 30, l: 2, t: 'Point critique d’une fonction quadratique', k: 'Donner le point critique et sa nature.', make() {
    const [a, b, c] = until(() => [nz(-3, 3), ri(-3, 3), nz(-3, 3)], ([a, b, c]) => 4 * a * c - b * b), x0 = ri(-3, 3), y0 = ri(-3, 3);
    const T = [[a, 2, 0], [b, 1, 1], [c, 0, 2], [-(2 * a * x0 + b * y0), 1, 0], [-(b * x0 + 2 * c * y0), 0, 1]].filter(t => t[0]);
    return { q: `$f(x,y)=${P2(T)}$`, a: `$(${x0},${y0})$ : ${4 * a * c - b * b < 0 ? 'point col' : a > 0 ? 'minimum' : 'maximum'}`, h: 'annuler les deux dérivées partielles, puis signe de $rt-s^2$', chk: [
      { k: 'tuples', f: `lambda T: [diff(${P2py(T)},v).subs({x:T[0][0],y:T[0][1]}) for v in (x,y)]` },
      { k: 'txt', f: `lambda ANS: [(lambda H: 'point col' if H.det() < 0 else 'minimum' if H[0,0] > 0 else 'maximum')(hessian(${P2py(T)},(x,y))) in ANS]` }] };
  } },
  { id: '30.G6', c: 30, l: 2, t: 'Règle de la chaîne', make() {
    const t0 = pick([0, 1]);
    // [LaTeX, sympy, value at t0, derivative at t0]
    const lin = () => { const a = nz(-3, 4), b = ri(-3, 3); return [L(a, b, 't'), `(${a})*t+(${b})`, a * t0 + b, a]; };
    const inner = () => pick([lin(), lin(), ...(t0 ? [['t^2', 't**2', 1, 2], ['t^3', 't**3', 1, 3], ['\\ln t', 'log(t)', 0, 1], ['\\frac{1}{t}', '1/t', 1, -1]]
      : [['e^{t}', 'exp(t)', 1, 1], ['e^{2t}', 'exp(2*t)', 1, 2], ['\\cos t', 'cos(t)', 1, 0], ['\\sin t', 'sin(t)', 0, 1], ['t^2+1', 't**2+1', 1, 0]])]);
    const [X, Y] = until(() => [inner(), inner()], ([X, Y]) => X[0] !== Y[0] && (X[3] || Y[3])), p = nz(-5, 6), q = nz(-5, 6), at = `(${X[2]},${Y[2]})`;
    return { q: `$g(t)=f\\big(${X[0]},\\,${Y[0]}\\big)$, $\\dfrac{\\partial f}{\\partial x}${at}=${p}$, $\\dfrac{\\partial f}{\\partial y}${at}=${q}$ : $g'(${t0})$`, a: `$${p * X[3] + q * Y[3]}$`,
      h: "$g'(t)=x'(t)\\,\\frac{\\partial f}{\\partial x}+y'(t)\\,\\frac{\\partial f}{\\partial y}$", chk: { k: 'val', f: `lambda ANS: [ANS-diff((${p})*(${X[1]})+(${q})*(${Y[1]}),t).subs(t,${t0}), (${X[1]}).subs(t,${t0})-(${X[2]}), (${Y[1]}).subs(t,${t0})-(${Y[2]})]` } };
  } },
  { id: '30.G7', c: 30, l: 2, t: 'Plan tangent', k: 'Donner l’équation du plan tangent à la surface $z=f(x,y)$ au point indiqué.', make() {
    const T = rpoly2(3), x0 = nz(-2, 2), y0 = nz(-2, 2), fx = ev2(dP(T, 'x'), x0, y0), fy = ev2(dP(T, 'y'), x0, y0), at = `.subs({x:${x0},y:${y0}})`;
    return { q: `$f(x,y)=${P2(T)}$ en $(${x0},${y0})$`, a: `$z=${sum([[fx, 'x'], [fy, 'y'], [ev2(T, x0, y0) - fx * x0 - fy * y0, '']])}$`, h: '$z=f(a,b)+\\frac{\\partial f}{\\partial x}(a,b)(x-a)+\\frac{\\partial f}{\\partial y}(a,b)(y-b)$',
      chk: zero(`(lambda F: F${at}+diff(F,x)${at}*(x-(${x0}))+diff(F,y)${at}*(y-(${y0})))(${P2py(T)})`) };
  } },

  // ---------- 10. Suites : compléments ----------
  { id: '10.G6', c: 10, l: 1, s: S10[0], t: 'Suite arithmétique définie par deux termes', make() {
    const r = nz(-5, 6), c0 = ri(-9, 9), p = ri(0, 6), q = p + ri(2, 9);
    return { q: `$(u_n)$ arithmétique, $u_{${p}}=${c0 + r * p}$, $u_{${q}}=${c0 + r * q}$`, a: `$u_n=${sum([[r, 'n'], [c0, '']])}$`, h: `raison : $\\frac{u_{${q}}-u_{${p}}}{${q - p}}=${r}$`,
      chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,${p})-(${c0 + r * p}), ANS.subs(n,${q})-(${c0 + r * q}), diff(ANS,n,2)]` } };
  } },
  { id: '10.G7', c: 10, l: 1, s: S10[0], t: 'Suite géométrique définie par deux termes', make() {
    const [r, c0, p, d] = until(() => [pick([2, 3, -2, 4, 5, -3, 10]), nz(-5, 6), ri(0, 3), ri(1, 3)], ([r, c0, p, d]) => Math.abs(c0 * r ** (p + d)) <= 5000), q = p + d;
    return { q: `$(u_n)$ géométrique${d % 2 ? '' : ` de raison ${r > 0 ? 'positive' : 'négative'}`}, $u_{${p}}=${c0 * r ** p}$, $u_{${q}}=${c0 * r ** q}$`, a: `$u_n=${sum([[c0, pn(r)]])}$`, h: `$${pw('q', d)}=${r ** d}$`,
      chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,${p})-(${c0 * r ** p}), ANS.subs(n,${q})-(${c0 * r ** q}), ANS.subs(n,2)*ANS.subs(n,0)-ANS.subs(n,1)**2, (ANS.subs(n,1)/ANS.subs(n,0) > 0) == ${r > 0 ? 'True' : 'False'}]` } };
  } },
];
