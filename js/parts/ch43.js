// Chapter 43 — Variables à densité (ECG, second year only: density variables are explicitly outside the MP
// program, so the chapter title carries "(ECG)" and no family is flagged): normalisation of a density,
// distribution function, expectation and variance by integrals, uniform and exponential laws, transformations,
// moments of the exponential law, symmetry and quantiles. The normal and gamma laws are chapter 44.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where the
// densities are integrated by sympy (helpers c43_* of tools/chk/ch43.py).
import { ri, pick, until } from '../gen.js';
import { rsub, rpow, rpy, dec, LAW, follows, fr, fl, radd, rmul, rdiv, sized } from './lib-proba.js';

const ONE = [1, 1], R = k => [k, 1], INF = '+\\infty';
// a chain of equal expressions ending with the value, consecutive duplicates removed
const eqs = (...parts) => `$${parts.map(String).filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
const val = expr => ({ k: 'val', f: `lambda ANS: [${expr}]` });
const txt = expr => ({ k: 'txt', f: `lambda ANS: ${expr}` });
const fact = k => (k < 2 ? 1 : k * fact(k - 1));
// k·v in an exponent: "x", "2x", "x/2", "3x/2"; e^{-kx}; e^{-r} for a number r
const kx = (k, v = 'x') => `${k[0] === 1 ? '' : k[0]}${v}${k[1] === 1 ? '' : `/${k[1]}`}`;
const em = (k, v = 'x') => `e^{-${kx(k, v)}}`;
const en = r => (r[0] === 0 ? '1' : `e^{-${r[1] === 1 ? r[0] : `${r[0]}/${r[1]}`}}`);
// a coefficient in front of a symbol: "", "3", "\frac{1}{2}"
const cf = c => (c[1] === 1 ? (c[0] === 1 ? '' : String(c[0])) : fl(c));
const par = p => (p[1] === 1 && p[0] >= 0 ? String(p[0]) : `\\left(${fl(p)}\\right)`);
const sq = p => `${par(p)}^{2}`;
const LAMBDA = [[1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [1, 2], [1, 3], [1, 4], [2, 3], [3, 2], [1, 10]];
const PE = l => `('E',${rpy(l)})`, PU = (a, b) => `('U',${a},${b})`;
// c·ln m, simplified: "\ln 2", "2\ln 2", "\frac{\ln 2}{3}", "\frac{3\ln 2}{2}"
const cln = (c, m) => (c[1] === 1 ? `${c[0] === 1 ? '' : c[0]}\\ln ${m}` : `\\frac{${c[0] === 1 ? '' : c[0]}\\ln ${m}}{${c[1]}}`);

// Distribution functions of 43.G2, 43.G3 and 43.G9. F and f are LaTeX in the variable v; py and fpy are sympy
// expressions in x; lo, hi are the ends of the interval carrying the law; at(p) is the exact value F(p) for a
// rational p of pts (null for the exponential type, handled apart); med is the median [LaTeX, python].
function cdf() {
  const t = pick(['pow', 'pow', 'exp', 'par', 'par', 'hom', 'hom2', 'sq', 'pc', 'rt']);
  if (t === 'pow') {
    const n = ri(2, 3);
    return { t, F: v => `${v}^{${n}}`, f: v => `${n}${v}${n === 2 ? '' : '^{2}'}`, py: `x**${n}`, fpy: `${n}*x**${n - 1}`, dom: 'sur $[0,1]$', lo: '0', hi: '1', plo: '0', phi: '1',
      pts: pick([[[1, 4], [1, 2], [3, 4]], [[1, 3], [2, 3]]]), at: p => rpow(p, n), med: n === 2 ? ['\\frac{\\sqrt{2}}{2}', 'sqrt(2)/2'] : null };
  }
  if (t === 'exp') {
    const k = pick([[1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [1, 2]]);
    return { t, k, F: v => `1-${em(k, v)}`, f: v => `${cf(k)}${em(k, v)}`, py: `1-exp(-${rpy(k)}*x)`, fpy: `${rpy(k)}*exp(-${rpy(k)}*x)`, dom: 'pour $x\\geqslant 0$', lo: '0', hi: INF, plo: '0', phi: 'oo',
      pts: [[1, 1], [2, 1], [3, 1], [4, 1]], at: null, med: null };
  }
  if (t === 'par') {
    const n = ri(1, 3), xn = v => (n === 1 ? v : `${v}^{${n}}`);
    return { t, F: v => `1-\\frac{1}{${xn(v)}}`, f: v => `\\frac{${n}}{${v}^{${n + 1}}}`, py: `1-1/x**${n}`, fpy: `${n}/x**${n + 1}`, dom: 'pour $x\\geqslant 1$', lo: '1', hi: INF, plo: '1', phi: 'oo',
      pts: n === 3 ? [[2, 1], [3, 1]] : [[2, 1], [3, 1], [4, 1], [5, 1]], at: p => rsub(ONE, rpow(rdiv(ONE, p), n)), med: n === 1 ? ['2', '2'] : n === 2 ? ['\\sqrt{2}', 'sqrt(2)'] : null };
  }
  if (t === 'hom') {
    return { t, F: v => `\\frac{${v}}{${v}+1}`, f: v => `\\frac{1}{(${v}+1)^{2}}`, py: 'x/(x+1)', fpy: '1/(x+1)**2', dom: 'pour $x\\geqslant 0$', lo: '0', hi: INF, plo: '0', phi: 'oo',
      pts: [[1, 1], [2, 1], [3, 1], [4, 1], [1, 2]], at: p => rdiv(p, radd(p, ONE)), med: ['1', '1'] };
  }
  if (t === 'hom2') {
    return { t, F: v => `\\frac{${v}^{2}}{${v}^{2}+1}`, f: v => `\\frac{2${v}}{(${v}^{2}+1)^{2}}`, py: 'x**2/(x**2+1)', fpy: '2*x/(x**2+1)**2', dom: 'pour $x\\geqslant 0$', lo: '0', hi: INF, plo: '0', phi: 'oo',
      pts: [[1, 2], [1, 1], [2, 1], [3, 1]], at: p => fr(p[0] * p[0], p[0] * p[0] + p[1] * p[1]), med: ['1', '1'] };
  }
  if (t === 'sq') {
    const a = ri(2, 7);
    return { t, F: v => `\\frac{${v}^{2}}{${a * a}}`, f: v => (a % 2 ? `\\frac{2${v}}{${a * a}}` : `\\frac{${v}}{${a * a / 2}}`), py: `x**2/${a * a}`, fpy: `2*x/${a * a}`, dom: `sur $[0,${a}]$`, lo: '0', hi: String(a), plo: '0', phi: String(a),
      pts: a === 2 ? [[1, 2], [1, 1], [3, 2]] : Array.from({ length: a - 1 }, (_, i) => [i + 1, 1]), at: p => fr(p[0] * p[0], a * a * p[1] * p[1]), med: [a % 2 ? `\\frac{${a}\\sqrt{2}}{2}` : `${a === 2 ? '' : a / 2}\\sqrt{2}`, `${a}*sqrt(2)/2`] };
  }
  if (t === 'pc') {
    const n = ri(2, 3);
    return { t, F: v => `1-(1-${v})^{${n}}`, f: v => `${n}(1-${v})${n === 2 ? '' : '^{2}'}`, py: `1-(1-x)**${n}`, fpy: `${n}*(1-x)**${n - 1}`, dom: 'sur $[0,1]$', lo: '0', hi: '1', plo: '0', phi: '1',
      pts: pick([[[1, 4], [1, 2], [3, 4]], [[1, 3], [2, 3]]]), at: p => rsub(ONE, rpow(rsub(ONE, p), n)), med: n === 2 ? ['1-\\frac{\\sqrt{2}}{2}', '1-sqrt(2)/2'] : null };
  }
  return { t, F: v => `\\sqrt{${v}}`, f: v => `\\frac{1}{2\\sqrt{${v}}}`, py: 'sqrt(x)', fpy: '1/(2*sqrt(x))', dom: 'sur $]0,1]$', lo: '0', hi: '1', plo: '0', phi: '1',
    pts: [[1, 9], [1, 4], [4, 9], [9, 16], [1, 16]], at: p => fr(Math.round(Math.sqrt(p[0])), Math.round(Math.sqrt(p[1]))), med: ['\\frac{1}{4}', 'Rational(1,4)'] };
}
const two = L => { const i = ri(0, L.length - 2), j = ri(i + 1, L.length - 1); return [L[i], L[j]]; };
const byValue = L => [...L].sort((p, q) => p[0] * q[1] - q[0] * p[1]);

// Densities of 43.G4 on an interval: LaTeX of f, of x·f and of x²·f, python of f, ends, first two moments.
function density() {
  const t = pick(['A', 'A', 'A', 'B', 'C', 'D', 'D', 'E', 'F', 'F', 'G', 'H']);
  const seg = (lo, hi) => ({ I: `[${lo},${hi}]`, lo: String(lo), hi: String(hi), plo: String(lo), phi: String(hi) });
  if (t === 'A') {
    const n = ri(1, 5), p = k => (k === 1 ? 'x' : `x^{${k}}`);
    return { f: `${n + 1}${p(n)}`, xf: `${n + 1}${p(n + 1)}`, x2f: `${n + 1}${p(n + 2)}`, py: `${n + 1}*x**${n}`, ...seg(0, 1), m1: fr(n + 1, n + 2), m2: fr(n + 1, n + 3) };
  }
  if (t === 'B') return ri(0, 1) ? { f: '2(1-x)', xf: '2x(1-x)', x2f: '2x^{2}(1-x)', py: '2*(1-x)', ...seg(0, 1), m1: [1, 3], m2: [1, 6] }
    : { f: '3(1-x)^{2}', xf: '3x(1-x)^{2}', x2f: '3x^{2}(1-x)^{2}', py: '3*(1-x)**2', ...seg(0, 1), m1: [1, 4], m2: [1, 10] };
  if (t === 'C') return { f: '6x(1-x)', xf: '6x^{2}(1-x)', x2f: '6x^{3}(1-x)', py: '6*x*(1-x)', ...seg(0, 1), m1: [1, 2], m2: [3, 10] };
  if (t === 'D') {
    const a = ri(2, 4), c = fr(2, a * a), w = s => (c[0] === 1 ? `\\frac{${s}}{${c[1]}}` : `\\frac{${c[0]}${s}}{${c[1]}}`);
    return { f: w('x'), xf: w('x^{2}'), x2f: w('x^{3}'), py: `${rpy(c)}*x`, ...seg(0, a), m1: fr(2 * a, 3), m2: fr(a * a, 2) };
  }
  if (t === 'E') return { f: '\\frac{3x^{2}}{8}', xf: '\\frac{3x^{3}}{8}', x2f: '\\frac{3x^{4}}{8}', py: '3*x**2/8', ...seg(0, 2), m1: [3, 2], m2: [12, 5] };
  if (t === 'F') {
    const n = ri(3, 4), d = k => (k === 1 ? 'x' : `x^{${k}}`);
    return { f: `\\frac{${n}}{${d(n + 1)}}`, xf: `\\frac{${n}}{${d(n)}}`, x2f: `\\frac{${n}}{${d(n - 1)}}`, py: `${n}/x**${n + 1}`, I: `[1,${INF}[`, lo: '1', hi: INF, plo: '1', phi: 'oo', m1: fr(n, n - 1), m2: fr(n, n - 2) };
  }
  if (t === 'G') return { f: '\\frac{1}{2\\sqrt{x}}', xf: '\\frac{\\sqrt{x}}{2}', x2f: '\\frac{x\\sqrt{x}}{2}', py: '1/(2*sqrt(x))', I: ']0,1]', lo: '0', hi: '1', plo: '0', phi: '1', m1: [1, 3], m2: [1, 5] };
  return { f: '\\frac{3}{2}x^{2}', xf: '\\frac{3}{2}x^{3}', x2f: '\\frac{3}{2}x^{4}', py: 'Rational(3,2)*x**2', ...seg(-1, 1), m1: [0, 1], m2: [3, 5], even: true };
}

export const FAMILIES = [
  { id: '43.G1', c: 43, l: 1, t: 'Constante de normalisation', k: 'Déterminer la constante $c$ pour que $f$, nulle en dehors de l’intervalle indiqué, soit une densité de probabilité.', make() {
    const t = pick([0, 0, 1, 2, 2, 3, 4, 5, 6, 7]);
    let f, I, g, py, lo = '0', hi, plo = '0', phi, v;       // g: integrand without c, v: its integral
    if (t === 0) { const n = ri(1, 3), a = ri(1, 4), p = n === 1 ? 'x' : `x^{${n}}`; f = `c\\,${p}`; g = p; py = `x**${n}`; I = `[0,${a}]`; hi = phi = String(a); v = fr(a ** (n + 1), n + 1); }
    else if (t === 1) { const k = pick([[2, 1], [3, 1], [4, 1], [5, 1], [1, 2], [1, 3], [3, 2]]); f = `c\\,${em(k)}`; g = em(k); py = `exp(-${rpy(k)}*x)`; I = `[0,${INF}[`; hi = INF; phi = 'oo'; v = rdiv(ONE, k); }
    else if (t === 2) { const n = ri(2, 5), a = n <= 3 ? pick([1, 1, 2, 3]) : pick([1, 1, 2]); f = `\\frac{c}{x^{${n}}}`; g = `\\frac{1}{x^{${n}}}`; py = `x**(-${n})`; I = `[${a},${INF}[`; lo = plo = String(a); hi = INF; phi = 'oo'; v = fr(1, (n - 1) * a ** (n - 1)); }
    else if (t === 3) { const a = ri(1, 5); f = `c\\,(${a}-x)`; g = `(${a}-x)`; py = `(${a}-x)`; I = `[0,${a}]`; hi = phi = String(a); v = fr(a * a, 2); }
    else if (t === 4) { const a = ri(1, 3); f = `c\\,x(${a}-x)`; g = `x(${a}-x)`; py = `x*(${a}-x)`; I = `[0,${a}]`; hi = phi = String(a); v = fr(a ** 3, 6); }
    else if (t === 5) { const a = ri(-3, 4), L = ri(2, 8); f = 'c'; g = ''; py = '1'; I = `[${a},${a + L}]`; lo = plo = String(a); hi = phi = String(a + L); v = R(L); }
    else if (t === 6) { const s = ri(1, 3), a = s * s; f = 'c\\,\\sqrt{x}'; g = '\\sqrt{x}'; py = 'sqrt(x)'; I = `[0,${a}]`; hi = phi = String(a); v = fr(2 * s ** 3, 3); }
    else { const k = ri(1, 5), E = k === 1 ? 'e' : `e^{${k}}`; f = '\\frac{c}{x}'; g = '\\frac{1}{x}'; py = '1/x'; I = `[1,${E}]`; lo = plo = '1'; hi = E; phi = `exp(${k})`; v = R(k); }
    const integral = `\\int_{${lo}}^{${hi}}${g}${g ? '\\,' : ''}\\dd x`;
    return { q: `$f(x)=${f}$ sur $${I}$`, a: `$c=${fl(rdiv(ONE, v))}$, car $${integral}=${fl(v)}$`,
      h: `l’intégrale de $f$ sur $\\R$ vaut $1$ : calculer $${integral}$, puis prendre l’inverse`, chk: val(`ANS*integrate(${py},(x,${plo},${phi}))-1`) };
  } },
  { id: '43.G2', c: 43, l: 1, t: 'Fonction de répartition : calcul de probabilités', k: 'La variable à densité $X$ a pour fonction de répartition $F$, donnée sur l’intervalle où $X$ prend ses valeurs. Calculer.', make() {
    const [D, p, q] = until(() => { const D = cdf(); return [D, ...two(byValue(D.pts))]; }, ([D, p, q]) => !D.at || Math.max(D.at(p)[1], D.at(q)[1], rsub(D.at(q), D.at(p))[1]) <= 64);
    const ask = pick(['le', 'gt', 'ge', 'in', 'in', 'in', 'eq', 'lt']);
    const head = `$F(x)=${D.F('x')}$ ${D.dom} : `, Fpy = u => `(${D.py}).subs(x,${rpy(u)})`;
    // values: exact rationals, or powers of e for the exponential type
    const V = u => (D.at ? fl(D.at(u)) : `1-${en(rmul(D.k, u))}`), comp = u => (D.at ? fl(rsub(ONE, D.at(u))) : en(rmul(D.k, u)));
    if (ask === 'eq') return { q: `${head}$P(X=${fl(p)})$`, a: `$P(X=${fl(p)})=0$ : $F$ est continue, une variable à densité ne charge aucun point`, h: 'une variable à densité ne charge aucun point', chk: val('ANS') };
    if (ask === 'le' || ask === 'lt') {
      const E = `P(X${ask === 'le' ? '\\leqslant ' : '<'}${fl(q)})`;
      return { q: `${head}$${E}$`, a: eqs(E, `F(${fl(q)})`, V(q)), h: `$P(X\\leqslant x)=F(x)$${ask === 'lt' ? ', et l’inégalité stricte ne change rien pour une variable à densité' : ''}`, chk: val(`ANS-${Fpy(q)}`) };
    }
    if (ask === 'gt' || ask === 'ge') {
      const E = `P(X${ask === 'gt' ? '>' : '\\geqslant '}${fl(p)})`;
      return { q: `${head}$${E}$`, a: eqs(E, `1-F(${fl(p)})`, comp(p)), h: `passer au contraire : $P(X>x)=1-F(x)$${ask === 'ge' ? ', et l’inégalité large ne change rien pour une variable à densité' : ''}`, chk: val(`ANS-(1-${Fpy(p)})`) };
    }
    const E = `P(${fl(p)}<X\\leqslant ${fl(q)})`;
    const res = D.at ? eqs(E, `F(${fl(q)})-F(${fl(p)})`, `${fl(D.at(q))}-${fl(D.at(p))}`, fl(rsub(D.at(q), D.at(p)))) : eqs(E, `F(${fl(q)})-F(${fl(p)})`, `${en(rmul(D.k, p))}-${en(rmul(D.k, q))}`);
    return { q: `${head}$${E}$`, a: res, h: '$P(a<X\\leqslant b)=F(b)-F(a)$', chk: val(`ANS-(${Fpy(q)}-${Fpy(p)})`) };
  } },
  { id: '43.G3', c: 43, l: 1, t: 'Densité et fonction de répartition', k: 'Déterminer, sur l’intervalle indiqué, la densité $f$ ou la fonction de répartition $F$ de la variable $X$.', make() {
    const D = cdf(), where = D.dom;
    if (ri(0, 1)) return { q: `$F(x)=${D.F('x')}$ ${where} : $f(x)$`, a: `${eqs('f(x)', 'F\'(x)', D.f('x'))} ${where}`, h: 'une densité s’obtient en dérivant la fonction de répartition : $f=F\'$', chk: val(`ANS-diff(${D.py},x)`) };
    return { q: `$f(x)=${D.f('x')}$ ${where} : $F(x)$`, a: `${eqs('F(x)', `\\int_{${D.lo}}^{x}${D.f('t')}\\,\\dd t`, D.F('x'))} ${where}`,
      h: `$F(x)=\\int_{-\\infty}^{x}f(t)\\,\\dd t$ : ici l’intégrale part de $${D.lo}$`, chk: val(`diff(ANS,x)-(${D.fpy}), ANS.subs(x,${D.plo})`) };
  } },
  { id: '43.G4', c: 43, l: 2, t: 'Espérance et variance par intégrale', k: 'La variable $X$ a pour densité $f$, nulle en dehors de l’intervalle indiqué. Calculer.', make() {
    const D = density(), ask = pick(['E', 'E', 'E', 'E2', 'V', 'V']), head = `$f(x)=${D.f}$ sur $${D.I}$ : `, int = g => `\\int_{${D.lo}}^{${D.hi}}${g}\\,\\dd x`;
    const I = g => `integrate(${g}*(${D.py}),(x,${D.plo},${D.phi}))`;
    if (ask === 'E') {
      return { q: `${head}$E(X)$`, a: D.even ? '$E(X)=0$ : la densité est paire, l’intégrale de $x\\,f(x)$ sur $[-1,1]$ est nulle' : eqs('E(X)', int(D.xf), fl(D.m1)),
        h: `$E(X)=${int('x\\,f(x)')}$`, chk: val(`ANS-${I('x')}`) };
    }
    if (ask === 'E2') return { q: `${head}$E(X^2)$`, a: eqs('E(X^2)', int(D.x2f), fl(D.m2)), h: `théorème de transfert : $E(X^2)=${int('x^2f(x)')}$`, chk: val(`ANS-${I('x**2')}`) };
    const v = rsub(D.m2, rmul(D.m1, D.m1));
    return { q: `${head}$V(X)$`, a: eqs('V(X)', 'E(X^2)-E(X)^2', D.m1[0] === 0 ? fl(D.m2) : `${fl(D.m2)}-${sq(D.m1)}`, fl(v)),
      h: `$V(X)=E(X^2)-E(X)^2$, avec $E(X)=${int('x\\,f(x)')}$ et $E(X^2)=${int('x^2f(x)')}$`, chk: val(`ANS-(${I('x**2')}-${I('x')}**2)`) };
  } },
  { id: '43.G5', c: 43, l: 1, t: 'Loi uniforme sur un segment', make() {
    const a = ri(-5, 6), L = pick([2, 3, 4, 5, 6, 8, 10]), b = a + L, law = PU(a, b), head = `$${follows('X', LAW.Uc(a, b))}$ : `;
    const ask = pick(['E', 'V', 'in', 'in', 'gt', 'le', 'clip', 'clip', 'F', 'f']), n = x => (x < 0 ? `(${x})` : String(x));
    if (ask === 'E') return { q: `${head}$E(X)$`, a: eqs('E(X)', `\\frac{${a}+${n(b)}}{2}`, fl(fr(a + b, 2))), h: 'l’espérance est le milieu du segment : $\\frac{a+b}{2}$', chk: val(`ANS-c43_E(${law})`) };
    if (ask === 'V') return { q: `${head}$V(X)$`, a: eqs('V(X)', `\\frac{(${b}-${n(a)})^2}{12}`, `\\frac{${L * L}}{12}`, fl(fr(L * L, 12))), h: '$V(X)=\\frac{(b-a)^2}{12}$ : seule la longueur du segment compte', chk: val(`ANS-c43_V(${law})`) };
    if (ask === 'f') return { q: `${head}valeur de la densité de $X$ sur $[${a},${b}]$`, a: `$f(x)=\\frac{1}{${b}-${n(a)}}=${fl(fr(1, L))}$ sur $[${a},${b}]$`, h: 'la densité est constante sur $[a,b]$, d’intégrale $1$ : elle vaut $\\frac{1}{b-a}$', chk: val(`ANS*integrate(1,(x,${a},${b}))-1`) };
    if (ask === 'F') {
      const c = ri(a + 1, b - 1);
      return { q: `${head}$F(${c})$, où $F$ est la fonction de répartition de $X$`, a: eqs(`F(${c})`, `P(X\\leqslant ${c})`, `\\frac{${c}-${n(a)}}{${L}}`, fl(fr(c - a, L))), h: '$F(x)=\\frac{x-a}{b-a}$ sur $[a,b]$ : la proportion du segment située avant $x$', chk: val(`ANS-c43_F(${law},${c})`) };
    }
    if (ask === 'gt' || ask === 'le') {
      const c = ri(a + 1, b - 1), gt = ask === 'gt', E = gt ? `P(X>${c})` : `P(X\\leqslant ${c})`, len = gt ? b - c : c - a;
      return { q: `${head}$${E}$`, a: eqs(E, gt ? `\\frac{${b}-${n(c)}}{${L}}` : `\\frac{${c}-${n(a)}}{${L}}`, fl(fr(len, L))), h: 'une probabilité est ici un rapport de longueurs : longueur favorable sur longueur totale', chk: val(`ANS-c43_P(${law},${gt ? `${c},oo` : `-oo,${c}`})`) };
    }
    if (ask === 'in') {
      const c = ri(a, b - 1), d = until(() => ri(c + 1, b), d => d - c < L), E = `P(${c}\\leqslant X\\leqslant ${d})`;
      return { q: `${head}$${E}$`, a: eqs(E, `\\frac{${d}-${n(c)}}{${L}}`, fl(fr(d - c, L))), h: 'une probabilité est ici un rapport de longueurs : $\\frac{d-c}{b-a}$', chk: val(`ANS-c43_P(${law},${c},${d})`) };
    }
    // an interval that goes out of the segment: only the part inside counts
    if (ri(0, 1)) {
      const c = ri(a + 1, b - 1), d = b + ri(1, 4), E = `P(${c}\\leqslant X\\leqslant ${d})`;
      return { q: `${head}$${E}$`, a: `${eqs(E, `P(${c}\\leqslant X\\leqslant ${b})`, `\\frac{${b}-${n(c)}}{${L}}`, fl(fr(b - c, L)))} : $X$ ne dépasse pas $${b}$`, h: `seule la partie de l’intervalle située dans $[${a},${b}]$ compte`, chk: val(`ANS-c43_P(${law},${c},${d})`) };
    }
    const d = ri(a + 1, b - 1), c = a - ri(1, 4), E = `P(${c}\\leqslant X\\leqslant ${d})`;
    return { q: `${head}$${E}$`, a: `${eqs(E, `P(${a}\\leqslant X\\leqslant ${d})`, `\\frac{${d}-${n(a)}}{${L}}`, fl(fr(d - a, L)))} : $X$ ne descend pas sous $${a}$`, h: `seule la partie de l’intervalle située dans $[${a},${b}]$ compte`, chk: val(`ANS-c43_P(${law},${c},${d})`) };
  } },
  { id: '43.G6', c: 43, l: 1, t: 'Loi exponentielle', make() {
    const l = pick(LAMBDA), law = PE(l), head = `$${follows('X', LAW.E(fl(l)))}$ : `, inv = rdiv(ONE, l);
    const ask = pick(['E', 'V', 'gt', 'gt', 'le', 'in', 'med', 'mem', 'mem', 'ln', 'mean']);
    const T = () => (l[1] === 1 ? pick([[1, 1], [2, 1], [3, 1], [1, 2]]) : pick([[1, 1], [2, 1], [3, 1], [l[1], 1], [2 * l[1], 1]]));
    if (ask === 'E') return { q: `${head}$E(X)$`, a: eqs('E(X)', '\\frac{1}{\\lambda}', fl(inv)), h: 'l’espérance d’une loi $\\mathcal{E}(\\lambda)$ est l’inverse du paramètre', chk: val(`ANS-c43_E(${law})`) };
    if (ask === 'V') return { q: `${head}$V(X)$`, a: eqs('V(X)', '\\frac{1}{\\lambda^2}', fl(rmul(inv, inv))), h: '$V(X)=\\frac{1}{\\lambda^2}$ : l’écart type est égal à l’espérance', chk: val(`ANS-c43_V(${law})`) };
    if (ask === 'gt') { const t = T(); return { q: `${head}$P(X>${fl(t)})$`, a: eqs(`P(X>${fl(t)})`, en(rmul(l, t))), h: '$P(X>t)=e^{-\\lambda t}$ pour $t\\geqslant 0$', chk: val(`ANS-c43_P(${law},${rpy(t)},oo)`) }; }
    if (ask === 'le') { const t = T(); return { q: `${head}$P(X\\leqslant ${fl(t)})$`, a: eqs(`P(X\\leqslant ${fl(t)})`, `1-${en(rmul(l, t))}`), h: '$P(X\\leqslant t)=1-e^{-\\lambda t}$ pour $t\\geqslant 0$', chk: val(`ANS-c43_F(${law},${rpy(t)})`) }; }
    if (ask === 'in') {
      const s = T(), t = radd(s, T()), E = `P(${fl(s)}<X<${fl(t)})`;
      return { q: `${head}$${E}$`, a: eqs(E, `P(X>${fl(s)})-P(X>${fl(t)})`, `${en(rmul(l, s))}-${en(rmul(l, t))}`), h: '$P(s<X<t)=P(X>s)-P(X>t)$, avec $P(X>t)=e^{-\\lambda t}$', chk: val(`ANS-c43_P(${law},${rpy(s)},${rpy(t)})`) };
    }
    if (ask === 'med') {
      return { q: `${head}médiane de $X$ (le réel $m$ tel que $P(X\\leqslant m)=\\frac{1}{2}$)`, a: `$m=${cln(inv, 2)}$ : $e^{-\\lambda m}=\\frac{1}{2}$ donne $\\lambda m=\\ln 2$`, h: '$P(X>m)=e^{-\\lambda m}=\\frac{1}{2}$ : prendre le logarithme', chk: val(`c43_F(${law},ANS)-Rational(1,2)`) };
    }
    if (ask === 'mem') {
      const s = ri(1, 6), t = T(), u = radd(R(s), t), E = `P_{(X>${s})}(X>${fl(u)})`;
      return { q: `${head}$${E}$`, a: `${eqs(E, `P(X>${fl(t)})`, en(rmul(l, t)))} (absence de mémoire)`, h: 'absence de mémoire : $P_{(X>s)}(X>s+t)=P(X>t)$', chk: val(`ANS-c43_P(${law},${rpy(u)},oo)/c43_P(${law},${s},oo)`) };
    }
    if (ask === 'ln') {
      const k = ri(1, 3), m = k === 3 ? 2 : ri(2, 4), E = `P(X>\\ln ${m})`;
      return { q: `$${follows('X', LAW.E(k))}$ : $${E}$`, a: eqs(E, `e^{-${k === 1 ? '' : k}\\ln ${m}}`, fl(fr(1, m ** k))), h: '$P(X>t)=e^{-\\lambda t}$, et $e^{-\\lambda\\ln m}=\\frac{1}{m^{\\lambda}}$', chk: val(`ANS-c43_P(('E',${k}),log(${m}),oo)`) };
    }
    return { q: `${head}$P(X>E(X))$`, a: eqs('P(X>E(X))', `P\\left(X>${fl(inv)}\\right)`, 'e^{-1}'), h: '$E(X)=\\frac{1}{\\lambda}$, puis $P(X>t)=e^{-\\lambda t}$', chk: val(`ANS-c43_P(${law},c43_E(${law}),oo)`) };
  } },
  { id: '43.G7', c: 43, l: 2, t: 'Transformations de lois à densité', k: 'Donner la loi de la variable $Y$.', make() {
    const t = pick(['aff', 'aff', 'std', 'scale', 'scale', 'unit', 'log', 'log', 'min', 'min']), U01 = `$${follows('U', LAW.Uc(0, 1))}$`;
    if (t === 'aff') {
      // a + (b - a)U, or b - (b - a)U
      const a = ri(-4, 6), L = ri(2, 6), b = a + L, up = ri(0, 2) > 0, expr = up ? `${a === 0 ? '' : a}${a === 0 ? '' : '+'}${L}U` : `${b === 0 ? '-' : `${b}-`}${L}U`;
      return { q: `${U01} : $Y=${expr}$`, a: `$${follows('Y', LAW.Uc(a, b))}$ : une fonction affine de $U$ reste uniforme, et $Y$ parcourt $[${a},${b}]$`,
        h: 'une fonction affine d’une variable uniforme est uniforme : chercher les valeurs extrêmes de $Y$', chk: txt(`c43_same(ANS, tex, lambda y: ${up ? `c43_F(('U',0,1),(y-(${a}))/${L})` : `1-c43_F(('U',0,1),(${b}-y)/${L})`})`) };
    }
    if (t === 'std') {
      const a = ri(-4, 6), L = ri(2, 6), b = a + L, num = a === 0 ? 'X' : `X${a < 0 ? '+' : '-'}${Math.abs(a)}`;
      return { q: `$${follows('X', LAW.Uc(a, b))}$ : $Y=\\frac{${num}}{${L}}$`, a: `$${follows('Y', LAW.Uc(0, 1))}$ : $Y$ parcourt $[0,1]$ et reste uniforme`,
        h: 'une fonction affine d’une variable uniforme est uniforme : chercher les valeurs extrêmes de $Y$', chk: txt(`c43_same(ANS, tex, lambda y: c43_F(('U',${a},${b}),${a}+${L}*y))`) };
    }
    if (t === 'scale') {
      const l = pick([[1, 1], [2, 1], [3, 1], [4, 1], [6, 1], [1, 2], [1, 3]]), c = until(() => pick([[2, 1], [3, 1], [4, 1], [1, 2], [1, 3], l]), c => c[0] !== c[1]), m = rdiv(l, c);
      return { q: `$${follows('X', LAW.E(fl(l)))}$ : $Y=${cf(c)}X$`, a: `$${follows('Y', LAW.E(fl(m)))}$ : $P(Y>y)=P\\left(X>${c[1] === 1 ? `\\frac{y}{${c[0]}}` : `${c[1]}y`}\\right)=${em(m, 'y')}$`,
        h: 'calculer $P(Y>y)$ pour $y\\geqslant 0$ en revenant à $X$ : on retrouve une loi exponentielle, de paramètre $\\frac{\\lambda}{c}$', chk: txt(`c43_same(ANS, tex, lambda y: c43_F(${PE(l)},y/${rpy(c)}))`) };
    }
    if (t === 'unit') {
      const l = pick([[2, 1], [3, 1], [4, 1], [5, 1], [1, 2], [1, 3]]), inv = rdiv(ONE, l);
      return { q: `$${follows('X', LAW.E(1))}$ : $Y=${cf(inv)}X$`, a: `$${follows('Y', LAW.E(fl(l)))}$ : $P(Y>y)=P\\left(X>${l[1] === 1 ? `${l[0]}y` : `\\frac{y}{${l[1]}}`}\\right)=${em(l, 'y')}$`,
        h: 'calculer $P(Y>y)$ pour $y\\geqslant 0$ en revenant à $X$ : diviser une loi $\\mathcal{E}(1)$ par $\\lambda$ donne une loi $\\mathcal{E}(\\lambda)$', chk: txt(`c43_same(ANS, tex, lambda y: c43_F(('E',1),y*${rpy(l)}))`) };
    }
    if (t === 'log') {
      const l = pick([[1, 1], [1, 1], [2, 1], [3, 1], [4, 1], [1, 2], [1, 3]]), inv = rdiv(ONE, l), one = ri(0, 3) === 0, arg = one ? '(1-U)' : ' U';
      return { q: `${U01} : $Y=-${cf(inv)}\\ln${arg}$`, a: `$${follows('Y', LAW.E(fl(l)))}$ : pour $y\\geqslant 0$, $P(Y>y)=P\\left(${one ? '1-U' : 'U'}<${em(l, 'y')}\\right)=${em(l, 'y')}$`,
        h: `calculer $P(Y>y)$ pour $y\\geqslant 0$ : $-\\ln${arg}>t$ équivaut à $${one ? '1-U' : 'U'}<e^{-t}$${one ? ', et $1-U$ suit aussi la loi $\\mathcal{U}([0,1])$' : ''}`,
        chk: txt(`c43_same(ANS, tex, lambda y: ${one ? `c43_F(('U',0,1),1-exp(-${rpy(l)}*y))` : `1-c43_F(('U',0,1),exp(-${rpy(l)}*y))`} if y > 0 else 0)`) };
    }
    const l = pick(LAMBDA.slice(0, 8)), m = pick(LAMBDA.slice(0, 8)), s = radd(l, m);
    return { q: `$X_1$ et $X_2$ sont indépendantes, $${follows('X_1', LAW.E(fl(l)))}$ et $${follows('X_2', LAW.E(fl(m)))}$ : $Y=\\min(X_1,X_2)$`,
      a: `$${follows('Y', LAW.E(fl(s)))}$ : $P(Y>y)=P(X_1>y)\\,P(X_2>y)=${em(l, 'y')}\\times ${em(m, 'y')}=${em(s, 'y')}$`,
      h: 'le minimum dépasse $y$ quand les deux variables dépassent $y$ : multiplier les deux probabilités $e^{-\\lambda y}$', chk: txt(`c43_same(ANS, tex, lambda y: 1-(1-c43_F(${PE(l)},y))*(1-c43_F(${PE(m)},y)))`) };
  } },
  { id: '43.G8', c: 43, l: 2, t: 'Moments de la loi exponentielle', make() {
    const l = pick([[1, 1], [2, 1], [3, 1], [4, 1], [1, 2], [1, 3]]), inv = rdiv(ONE, l), law = PE(l), head = `$${follows('X', LAW.E(fl(l)))}$ : `, t = pick(['m2', 'm2', 'mn', 'lap', 'lap', 'xe', 'int', 'int']);
    const E = g => `c43_E(${law},lambda x: ${g})`;
    if (t === 'm2') return { q: `${head}$E(X^2)$`, a: eqs('E(X^2)', 'V(X)+E(X)^2', `${fl(rmul(inv, inv))}+${fl(rmul(inv, inv))}`, fl(rmul(R(2), rmul(inv, inv)))), h: '$E(X^2)=V(X)+E(X)^2$, soit $\\frac{2}{\\lambda^2}$', chk: val(`ANS-${E('x**2')}`) };
    if (t === 'mn') { const n = ri(3, 4); return { q: `${head}$E(X^${n})$`, a: eqs(`E(X^${n})`, `\\frac{${n}!}{\\lambda^${n}}`, fl(rmul(R(fact(n)), rpow(inv, n)))), h: '$E(X^n)=\\frac{n!}{\\lambda^n}$ (intégrations par parties successives)', chk: val(`ANS-${E(`x**${n}`)}`) }; }
    if (t === 'lap') {
      const s = ri(1, 4), tot = radd(l, R(s)), W = `E(e^{-${s === 1 ? '' : s}X})`;
      return { q: `${head}$${W}$`, a: eqs(W, `\\int_0^{${INF}}${cf(l)}${em(tot)}\\,\\dd x`, fl(rdiv(l, tot))), h: `théorème de transfert : $${W}=\\int_0^{${INF}}e^{-${s === 1 ? '' : s}x}\\,\\lambda e^{-\\lambda x}\\,\\dd x$, puis $\\int_0^{${INF}}e^{-ax}\\,\\dd x=\\frac{1}{a}$`, chk: val(`ANS-${E(`exp(-${s}*x)`)}`) };
    }
    if (t === 'xe') {
      const s = ri(1, 3), tot = radd(l, R(s)), W = `E(Xe^{-${s === 1 ? '' : s}X})`;
      return { q: `${head}$${W}$`, a: eqs(W, `\\int_0^{${INF}}${cf(l)}x\\,${em(tot)}\\,\\dd x`, `${cf(l) ? `${cf(l)}\\times ` : ''}\\frac{1}{${sq(tot)}}`, fl(rdiv(l, rmul(tot, tot)))), h: `théorème de transfert, puis $\\int_0^{${INF}}x\\,e^{-ax}\\,\\dd x=\\frac{1}{a^2}$`, chk: val(`ANS-${E(`x*exp(-${s}*x)`)}`) };
    }
    const k = pick([[2, 1], [3, 1], [1, 2], [4, 1]]), n = k[0] === 4 ? ri(1, 2) : ri(1, 3), W = `\\int_0^{${INF}}t${n === 1 ? '' : `^{${n}}`}${em(k, 't')}\\,\\dd t`;
    return { q: `$${W}$`, a: eqs(W, `\\frac{${n}!}{${par(k)}^{${n + 1}}}`, fl(rdiv(R(fact(n)), rpow(k, n + 1)))), h: `$\\int_0^{${INF}}t^ne^{-\\lambda t}\\,\\dd t=\\frac{n!}{\\lambda^{n+1}}$ : c’est $\\frac{1}{\\lambda}E(X^n)$ pour une loi $\\mathcal{E}(\\lambda)$`, chk: val(`ANS-integrate(t**${n}*exp(-${rpy(k)}*t),(t,0,oo))`) };
  } },
  { id: '43.G9', c: 43, l: 2, t: 'Symétrie, médiane et quantiles', make() {
    const t = pick(['abs', 'abs', 'med', 'med', 'qu', 'qe', 'qe', 'even', 'even', 'even']);
    if (t === 'abs') {
      const b = ri(2, 8), a = ri(1, b - 1), law = PU(-b, b), head = `$${follows('X', LAW.Uc(-b, b))}$ : `, v = pick([0, 1, 2]);
      if (v === 0) return { q: `${head}$P(|X|\\leqslant ${a})$`, a: eqs(`P(|X|\\leqslant ${a})`, `P(-${a}\\leqslant X\\leqslant ${a})`, `\\frac{${2 * a}}{${2 * b}}`, fl(fr(a, b))), h: '$|X|\\leqslant a$ équivaut à $-a\\leqslant X\\leqslant a$ : rapport de longueurs', chk: val(`ANS-c43_P(${law},-${a},${a})`) };
      if (v === 1) return { q: `${head}$P(|X|>${a})$`, a: eqs(`P(|X|>${a})`, `1-P(-${a}\\leqslant X\\leqslant ${a})`, `1-${fl(fr(a, b))}`, fl(fr(b - a, b))), h: 'passer au contraire : $|X|\\leqslant a$ équivaut à $-a\\leqslant X\\leqslant a$', chk: val(`ANS-(1-c43_P(${law},-${a},${a}))`) };
      return { q: `${head}$P(X^2\\leqslant ${a * a})$`, a: eqs(`P(X^2\\leqslant ${a * a})`, `P(-${a}\\leqslant X\\leqslant ${a})`, fl(fr(a, b))), h: '$X^2\\leqslant a^2$ équivaut à $-a\\leqslant X\\leqslant a$', chk: val(`ANS-c43_P(${law},-${a},${a})`) };
    }
    if (t === 'med') {
      const D = until(cdf, D => D.med);
      return { q: `$X$ a pour fonction de répartition $F(x)=${D.F('x')}$ ${D.dom} : médiane de $X$ (le réel $m$ tel que $F(m)=\\frac{1}{2}$)`, a: `$m=${D.med[0]}$ : on résout $${D.F('m')}=\\frac{1}{2}$`,
        h: 'résoudre $F(m)=\\frac{1}{2}$ dans l’intervalle où $X$ prend ses valeurs', chk: val(`(${D.py}).subs(x,ANS)-Rational(1,2)`) };
    }
    if (t === 'qu') {
      const a = ri(-4, 6), L = pick([2, 4, 5, 8, 10]), b = a + L, al = pick([[1, 4], [3, 4], [1, 5], [1, 10], [9, 10], [3, 5]]), xq = radd(R(a), rmul(al, R(L)));
      return { q: `$${follows('X', LAW.Uc(a, b))}$ : réel $x$ tel que $P(X\\leqslant x)=${fl(al)}$`, a: `$x=${a}+${fl(al)}\\times ${L}=${fl(xq)}$ : $x$ se place à la proportion $${fl(al)}$ du segment`,
        h: '$P(X\\leqslant x)=\\frac{x-a}{b-a}$ : $x$ se place à la proportion voulue du segment', chk: val(`c43_F(${PU(a, b)},ANS)-${rpy(al)}`) };
    }
    if (t === 'qe') {
      const l = pick([[1, 1], [2, 1], [3, 1], [1, 2], [1, 3]]), inv = rdiv(ONE, l), m = pick([3, 4, 5, 10]), up = ri(0, 2) > 0;
      // P(X > x) = 1/m, or P(X <= x) = 1 - 1/m
      return { q: `$${follows('X', LAW.E(fl(l)))}$ : réel $x$ tel que $${up ? `P(X>x)=\\frac{1}{${m}}` : `P(X\\leqslant x)=${fl(fr(m - 1, m))}`}$`,
        a: `$x=${cln(inv, m)}$ : $${up ? '' : `P(X>x)=\\frac{1}{${m}}$, soit $`}${em(l)}=\\frac{1}{${m}}$ donne $${l[1] === 1 ? kx(l) : `\\frac{x}{${l[1]}}`}=\\ln ${m}$`,
        h: `${up ? '' : 'passer au contraire, puis '}$P(X>x)=e^{-\\lambda x}$ : prendre le logarithme`, chk: val(`c43_P(${PE(l)},ANS,oo)-Rational(1,${m})`) };
    }
    // an even density: everything follows from the symmetry
    const a = ri(1, 5), dp = k => dec(fr(k, 20)), head = '$X$ a une densité paire et ';
    const v = pick(['gt>abs', 'abs>gt', 'le>abs', 'le>lem', 'gt>le', 'abs>le']);
    if (v === 'gt>abs') { const k = ri(1, 9), p = fr(k, 20); return { q: `${head}$P(X>${a})=${dp(k)}$ : $P(|X|\\leqslant ${a})$`, a: eqs(`P(|X|\\leqslant ${a})`, `1-2P(X>${a})`, dp(20 - 2 * k)), h: 'par symétrie $P(X<-a)=P(X>a)$ : retirer les deux queues', chk: val(`ANS-c43_sym('abs','gt',${rpy(p)})`) }; }
    if (v === 'abs>gt') { const k = 2 * ri(1, 9), p = fr(k, 20); return { q: `${head}$P(|X|\\leqslant ${a})=${dp(k)}$ : $P(X>${a})$`, a: eqs(`P(X>${a})`, `\\frac{1-${dp(k)}}{2}`, dp((20 - k) / 2)), h: 'ce qui reste, $1-P(|X|\\leqslant a)$, se partage également entre les deux queues', chk: val(`ANS-c43_sym('gt','abs',${rpy(p)})`) }; }
    if (v === 'le>abs') { const k = ri(11, 19), p = fr(k, 20); return { q: `${head}$P(X\\leqslant ${a})=${dp(k)}$ : $P(-${a}\\leqslant X\\leqslant ${a})$`, a: eqs(`P(-${a}\\leqslant X\\leqslant ${a})`, `2P(X\\leqslant ${a})-1`, dp(2 * k - 20)), h: `par symétrie $P(X<-a)=P(X>a)=1-P(X\\leqslant a)$`, chk: val(`ANS-c43_sym('abs','le',${rpy(p)})`) }; }
    if (v === 'le>lem') { const k = ri(11, 19), p = fr(k, 20); return { q: `${head}$P(X\\leqslant ${a})=${dp(k)}$ : $P(X\\leqslant -${a})$`, a: eqs(`P(X\\leqslant -${a})`, `P(X\\geqslant ${a})`, `1-${dp(k)}`, dp(20 - k)), h: 'par symétrie $P(X\\leqslant -a)=P(X\\geqslant a)$', chk: val(`ANS-c43_sym('lem','le',${rpy(p)})`) }; }
    if (v === 'gt>le') { const k = ri(1, 9), p = fr(k, 20); return { q: `${head}$P(X>${a})=${dp(k)}$ : $P(X\\geqslant -${a})$`, a: eqs(`P(X\\geqslant -${a})`, `P(X\\leqslant ${a})`, `1-${dp(k)}`, dp(20 - k)), h: 'par symétrie $P(X\\geqslant -a)=P(X\\leqslant a)$', chk: val(`ANS-c43_sym('le','gt',${rpy(p)})`) }; }
    const k = 2 * ri(1, 9), p = fr(k, 20);
    return { q: `${head}$P(|X|\\leqslant ${a})=${dp(k)}$ : $P(X\\leqslant ${a})$`, a: eqs(`P(X\\leqslant ${a})`, `\\frac{1}{2}+\\frac{${dp(k)}}{2}`, dp(10 + k / 2)), h: 'par symétrie $P(X\\leqslant 0)=\\frac{1}{2}$ et $P(0\\leqslant X\\leqslant a)$ est la moitié de $P(|X|\\leqslant a)$', chk: val(`ANS-c43_sym('le','abs',${rpy(p)})`) };
  } },
  { id: '43.G10', c: 43, l: 1, t: 'Reconnaître une loi uniforme ou exponentielle', k: 'Reconnaître la loi de la variable $X$ (les fonctions sont données sur l’intervalle où $X$ prend ses valeurs).', make() {
    if (ri(0, 2) === 0) {
      // uniform, from its density or its distribution function
      const a = ri(-4, 6), L = ri(2, 9), b = a + L, I = `sur $[${a},${b}]$`, ans = `$${follows('X', LAW.Uc(a, b))}$`, num = a === 0 ? 'x' : `x${a < 0 ? '+' : '-'}${Math.abs(a)}`;
      if (ri(0, 1)) return { q: `densité $f(x)=\\frac{1}{${L}}$ ${I}`, a: `${ans} : la densité est constante sur $[${a},${b}]$`, h: 'une densité constante sur un segment : loi uniforme sur ce segment', chk: txt(`c43_same(ANS, tex, c43_cdf(Rational(1,${L}),${a},${b}))`) };
      return { q: `fonction de répartition $F(x)=\\frac{${num}}{${L}}$ ${I}`, a: `${ans} : $F(x)=\\frac{x-a}{b-a}$ avec $a=${a}$ et $b=${b}$`, h: 'une fonction de répartition affine sur un segment : loi uniforme, $F(x)=\\frac{x-a}{b-a}$', chk: txt(`c43_same(ANS, tex, c43_clip((x-(${a}))/${L},${a},${b}))`) };
    }
    const l = pick(LAMBDA), ans = `$${follows('X', LAW.E(fl(l)))}$`, v = ri(0, 2), where = 'pour $x\\geqslant 0$';
    if (v === 0) return { q: `densité $f(x)=${cf(l)}${em(l)}$ ${where}`, a: `${ans} : $f(x)=\\lambda e^{-\\lambda x}$ avec $\\lambda=${fl(l)}$`, h: 'la densité d’une loi $\\mathcal{E}(\\lambda)$ est $\\lambda e^{-\\lambda x}$ sur $\\R_+$', chk: txt(`c43_same(ANS, tex, c43_cdf(${rpy(l)}*exp(-${rpy(l)}*x),0,oo))`) };
    if (v === 1) return { q: `fonction de répartition $F(x)=1-${em(l)}$ ${where}`, a: `${ans} : $F(x)=1-e^{-\\lambda x}$ avec $\\lambda=${fl(l)}$`, h: 'la fonction de répartition d’une loi $\\mathcal{E}(\\lambda)$ est $1-e^{-\\lambda x}$ sur $\\R_+$', chk: txt(`c43_same(ANS, tex, c43_clip(1-exp(-${rpy(l)}*x),0,oo))`) };
    return { q: `$P(X>x)=${em(l)}$ ${where}`, a: `${ans} : $P(X>x)=e^{-\\lambda x}$ avec $\\lambda=${fl(l)}$`, h: 'pour une loi $\\mathcal{E}(\\lambda)$ : $P(X>x)=e^{-\\lambda x}$ sur $\\R_+$', chk: txt(`c43_same(ANS, tex, c43_clip(1-exp(-${rpy(l)}*x),0,oo))`) };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
