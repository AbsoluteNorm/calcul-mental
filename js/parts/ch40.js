// Chapter 40 — Espérance, variance, covariance (finite or discrete real random variables; MPSI and ECG, the
// coefficient de corrélation linéaire is ECG only): expectation and variance of a law given by a table,
// König-Huygens, affine transformations, sums of independent variables, covariance and its bilinearity,
// transfer theorem, sum and mean of n independent copies, indicators, mean gain of a game.
// No named law (chapter 41), no joint table (chapter 42).
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where each
// moment is computed from its definition on an explicit law carrying the data of the statement (helpers c40_*
// of tools/chk/ch40.py), never with the formula that the JavaScript applies.
import { ri, pick, nz, until, shuffled, sum, psum, lin } from '../gen.js';
import { rsub, rsum, rcmp, rpy, dec, fr, fl, radd, rmul, sized } from './lib-proba.js';

const ONE = [1, 1], R = k => [k, 1];
// a chain of equal expressions ending with the value, consecutive duplicates removed
const eqs = (...parts) => `$${parts.map(String).filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
const br = v => (v < 0 ? `(${v})` : String(v));                                  // an integer in a product
const brf = p => (p[0] < 0 || p[1] !== 1 ? `\\left(${fl(p)}\\right)` : fl(p));   // a rational to be squared
const range = (lo, hi) => Array.from({ length: hi - lo + 1 }, (_, i) => lo + i);
// a numerical linear combination written out: comb([[2, 3], [-1, -4]], 5) -> "2\times 3-(-4)+5"
const comb = (terms, c = 0) => terms.map(([k, v], i) => `${k < 0 ? '-' : i ? '+' : ''}${Math.abs(k) === 1 ? '' : `${Math.abs(k)}\\times `}${br(v)}`).join('') + (c ? (c > 0 ? '+' : '') + c : '');
// a law on k values taken in a pool, the probabilities being multiples of 1/d
function law(k, pool, dens) {
  const d = pick(dens.filter(d => d >= k));
  const cuts = shuffled(range(1, d - 1)).slice(0, k - 1).sort((a, b) => a - b);
  const w = [...cuts, d].map((v, i) => v - (i ? cuts[i - 1] : 0));
  const xs = shuffled(pool).slice(0, k).sort((a, b) => a - b);
  return { xs, w, d, ps: w.map(v => fr(v, d)) };
}
const table = L => `\\begin{array}{c|${'c'.repeat(L.xs.length)}}x&${L.xs.join('&')}\\\\\\hline P(X=x)&${L.ps.map(fl).join('&')}\\end{array}`;
const mean = (L, g = R) => rsum(L.xs.map((x, i) => rmul(g(x), L.ps[i])));
const lpy = L => `[${L.xs.map((x, i) => `(${x},${rpy(L.ps[i])})`).join(',')}]`;
// variances and a covariance that a couple can really have: c^2 < vx·vy
const cov3 = () => until(() => [ri(1, 9), ri(1, 9), nz(-5, 5)], ([vx, vy, c]) => c * c < vx * vy);
const val = expr => ({ k: 'val', f: `lambda ANS: [${expr}]` });
const PX = 'lambda x,y: x', PY = 'lambda x,y: y';

// 40.G9: functions for the transfer theorem [LaTeX, value as a rational, Python, pool of values]
const TRANSFER = [
  () => ['X^2', x => R(x * x), 'x**2', range(-3, 3)],
  () => ['X^2', x => R(x * x), 'x**2', range(-2, 4)],
  () => ['\\frac{1}{X}', x => fr(1, x), 'Rational(1,x)', [1, 2, 3, 4, 6]],
  () => ['2^X', x => (x < 0 ? fr(1, 2 ** -x) : R(2 ** x)), 'Rational(2)**x', range(-1, 3)],
  () => ['|X|', x => R(Math.abs(x)), 'abs(x)', range(-3, 3)],
  () => { const a = ri(1, 3); return [`(${lin(a)})^2`, x => R((x - a) ** 2), `(x-${a})**2`, range(-1, 5)]; },
  () => ['(-1)^X', x => R(x % 2 ? -1 : 1), '(-1)**x', range(0, 5)],
  () => ['X(X-1)', x => R(x * (x - 1)), 'x*(x-1)', range(0, 4)],
];

// 40.G12: events of a throw [text, Python test on the outcome u, probability, Python universe, the throw]
const DIE = 'range(1,7)', DICE = 'product(range(1,7),repeat=2)', ONE_DIE = 'on lance un dé équilibré', TWO_DICE = 'on lance deux dés équilibrés';
const EVENTS = [
  ['le $6$ sort', 'u==6', [1, 6], DIE, ONE_DIE], ['le résultat est pair', 'u%2==0', [1, 2], DIE, ONE_DIE],
  ['le résultat est un multiple de $3$', 'u%3==0', [1, 3], DIE, ONE_DIE], ['le résultat est au moins $5$', 'u>=5', [1, 3], DIE, ONE_DIE],
  ['le résultat est au plus $4$', 'u<=4', [2, 3], DIE, ONE_DIE], ['les deux numéros sont égaux', 'u[0]==u[1]', [1, 6], DICE, TWO_DICE],
  ['la somme des numéros vaut $7$', 'u[0]+u[1]==7', [1, 6], DICE, TWO_DICE], ['on obtient deux $6$', 'u[0]+u[1]==12', [1, 36], DICE, TWO_DICE],
  ['les deux numéros sont pairs', 'u[0]%2==0 and u[1]%2==0', [1, 4], DICE, TWO_DICE],
];

export const FAMILIES = [
  { id: '40.G1', c: 40, l: 1, t: 'Espérance d’une loi donnée par un tableau', make() {
    const L = law(pick([3, 3, 4]), range(-3, 6), [4, 5, 6, 8, 10]), e = mean(L);
    return { q: `$${table(L)}$ : $E(X)$`, a: `$E(X)=${fl(e)}$`, h: '$E(X)=\\sum x\\,P(X=x)$ : mettre d’abord les probabilités au même dénominateur',
      chk: val(`ANS-c40_E(${lpy(L)})`) };
  } },

  { id: '40.G2', c: 40, l: 1, t: 'Formule de König-Huygens', make() {
    const t = pick([0, 0, 0, 1, 1, 2, 3, 4]), h = 'König-Huygens : $V(X)=E(X^2)-E(X)^2$', x2 = 'lambda x: x**2';
    if (t === 4) {
      const m = fr(...pick([[1, 2], [3, 2], [1, 3], [2, 3], [5, 2], [-1, 2], [-3, 2], [4, 3]])), v = fr(...pick([[1, 4], [1, 12], [3, 4], [1, 2], [2, 9], [5, 4], [1, 3], [1, 18], [5, 12], [1, 9]]));
      const m2 = rmul(m, m), s = radd(v, m2);
      return { q: `$E(X)=${fl(m)}$ et $E(X^2)=${fl(s)}$ : $V(X)$`, a: eqs('V(X)', `${fl(s)}-${fl(m2)}`, fl(v)), h, chk: val(`c40_E(c40_two(${rpy(m)},ANS),${x2})-${rpy(s)}`) };
    }
    if (t === 3) {
      const m = ri(2, 7), v = ri(1, Math.min(12, m * m - 1)), s = v + m * m;
      return { q: `$X$ est à valeurs positives, $V(X)=${v}$ et $E(X^2)=${s}$ : $E(X)$`, a: eqs('E(X)', `\\sqrt{${s}-${v}}`, m), h: `${h}, et $E(X)\\geqslant 0$ ici`,
        chk: val(`c40_E(c40_two(ANS,${v}),${x2})-${s}, ANS>0`) };
    }
    const m = nz(-5, 6), r = ri(1, 5), v = t === 2 ? r * r : ri(1, 12), s = v + m * m;
    if (t === 0) return { q: `$E(X)=${m}$ et $E(X^2)=${s}$ : $V(X)$`, a: eqs('V(X)', `${s}-${m * m}`, v), h, chk: val(`c40_E(c40_two(${m},ANS),${x2})-${s}`) };
    if (t === 1) return { q: `$E(X)=${m}$ et $V(X)=${v}$ : $E(X^2)$`, a: eqs('E(X^2)', `${v}+${m * m}`, s), h: '$E(X^2)=V(X)+E(X)^2$ (König-Huygens)', chk: val(`ANS-c40_E(c40_two(${m},${v}),${x2})`) };
    return { q: `$E(X)=${m}$ et $E(X^2)=${s}$ : $\\sigma(X)$`, a: eqs('\\sigma(X)', `\\sqrt{${s}-${m * m}}`, r), h: `${h}, puis $\\sigma(X)=\\sqrt{V(X)}$`,
      chk: val(`c40_E(c40_two(${m},ANS**2),${x2})-${s}, ANS>0`) };
  } },

  { id: '40.G3', c: 40, l: 2, t: 'Variance d’une loi donnée par un tableau', make() {
    // the mean has a small denominator, so that its square stays easy
    const k = pick([2, 3, 3]), L = until(() => law(k, range(-2, 4), k === 2 ? [2, 3, 4, 5] : [3, 4, 5, 6]), L => mean(L)[1] <= (k === 2 ? 5 : 3));
    const e = mean(L), e2 = mean(L, x => R(x * x)), v = rsub(e2, rmul(e, e));
    return { q: `$${table(L)}$ : $V(X)$`, a: eqs('V(X)', `${fl(e2)}-${brf(e)}^2`, fl(v)), h: 'König-Huygens : calculer $E(X)$, puis $E(X^2)=\\sum x^2\\,P(X=x)$, et $V(X)=E(X^2)-E(X)^2$',
      chk: val(`ANS-c40_V(${lpy(L)})`) };
  } },

  { id: '40.G4', c: 40, l: 1, t: 'Transformation affine : $E$, $V$ et $\\sigma$ de $aX+b$', make() {
    const t = pick([0, 0, 0, 1, 1, 1, 2, 2, 3, 3]);
    const m = nz(-4, 6), s = ri(t === 3 ? 2 : 1, 5), v = t >= 2 ? s * s : ri(1, 9), a = until(() => nz(-4, 5), a => a !== 1), b = nz(-6, 6);
    const Y = pick([sum, psum])([[a, 'X'], [b, '']]), L = `c40_two(${m},${v})`, g = `lambda x: (${a})*x+(${b})`;
    if (t === 0) return { q: `$E(X)=${m}$ : $E(${Y})$`, a: eqs(`E(${Y})`, comb([[a, m]], b), a * m + b), h: 'linéarité : $E(aX+b)=a\\,E(X)+b$', chk: val(`ANS-c40_E(${L},${g})`) };
    if (t === 1) return { q: `$V(X)=${v}$ : $V(${Y})$`, a: eqs(`V(${Y})`, `${br(a)}^2\\times ${v}`, a * a * v), h: '$V(aX+b)=a^2\\,V(X)$ : la constante ne compte pas, le coefficient sort au carré',
      chk: val(`ANS-c40_V(${L},${g})`) };
    if (t === 2) {
      const given = ri(0, 1) ? `$\\sigma(X)=${s}$` : `$V(X)=${v}$`;
      return { q: `${given} : $\\sigma(${Y})$`, a: eqs(`\\sigma(${Y})`, `${a < 0 ? `|${a}|` : a}\\times ${s}`, Math.abs(a) * s), h: '$\\sigma(aX+b)=|a|\\,\\sigma(X)$',
        chk: val(`ANS**2-c40_V(${L},${g}), ANS>0`) };
    }
    return { q: `$E(X)=${m}$ et $V(X)=${v}$ : les réels $a>0$ et $b$ tels que $aX+b$ soit centrée réduite`,
      a: `$a=\\frac{1}{${s}}$ et $b=${fl(fr(-m, s))}$ : la variable centrée réduite associée à $X$ est $\\frac{${lin(m)}}{${s}}$`,
      h: 'centrée réduite : espérance $0$ et variance $1$ ; on retranche $E(X)$ puis on divise par $\\sigma(X)$',
      chk: { k: 'vals', f: `lambda ANS: [ANS[0]>0, c40_E(${L},lambda x: ANS[0]*x+ANS[1]), c40_V(${L},lambda x: ANS[0]*x+ANS[1])-1, ANS[3]-(ANS[0]*X+ANS[1])]` } };
  } },

  { id: '40.G5', c: 40, l: 1, t: 'Somme de variables indépendantes : $E$ et $V$', make() {
    const t = pick([0, 0, 1, 2, 2, 3, 3, 4, 5]);
    const mx = nz(-4, 6), my = nz(-4, 6), vx = ri(1, 9), vy = ri(1, 9), J = `c40_ind(c40_two(${mx},${vx}),c40_two(${my},${vy}))`;
    const ind = '$X$ et $Y$ indépendantes', V = f => `c40_cov(${J},${f},${f})`;
    if (t === 0) {
      const [a, b] = until(() => [nz(-3, 4), nz(-3, 4)], ([a, b]) => a !== 1 || b !== 1), c = ri(-4, 5), Z = sum([[a, 'X'], [b, 'Y'], [c, '']]);
      return { q: `$E(X)=${mx}$ et $E(Y)=${my}$ : $E(${Z})$`, a: eqs(`E(${Z})`, comb([[a, mx], [b, my]], c), a * mx + b * my + c), h: 'linéarité de l’espérance (aucune hypothèse d’indépendance n’est nécessaire)',
        chk: val(`ANS-c40_E(c40_pair(${mx},${my},2,3,1),lambda z: (${a})*z[0]+(${b})*z[1]+(${c}))`) };
    }
    if (t === 1 || t === 2) {
      const sg = t === 1 ? '+' : '-';
      return { q: `${ind}, $V(X)=${vx}$ et $V(Y)=${vy}$ : $V(X${sg}Y)$`, a: eqs(`V(X${sg}Y)`, `${vx}+${vy}`, vx + vy),
        h: t === 1 ? 'indépendantes : les variances s’ajoutent' : 'indépendantes : $V(X-Y)=V(X)+V(-Y)=V(X)+V(Y)$', chk: val(`ANS-${V(`lambda x,y: x${sg}y`)}`) };
    }
    if (t === 3) {
      const [a, b] = until(() => [nz(-3, 3), nz(-3, 3)], ([a, b]) => Math.abs(a) + Math.abs(b) > 2), Z = sum([[a, 'X'], [b, 'Y']]);
      return { q: `${ind}, $V(X)=${vx}$ et $V(Y)=${vy}$ : $V(${Z})$`, a: eqs(`V(${Z})`, `${a * a === 1 ? '' : `${a * a}\\times `}${vx}+${b * b === 1 ? '' : `${b * b}\\times `}${vy}`, a * a * vx + b * b * vy),
        h: 'indépendantes : $V(aX+bY)=a^2\\,V(X)+b^2\\,V(Y)$', chk: val(`ANS-${V(`lambda x,y: (${a})*x+(${b})*y`)}`) };
    }
    if (t === 4) {
      const [sx, sy, sz] = pick([[3, 4, 5], [4, 3, 5], [6, 8, 10], [5, 12, 13], [12, 5, 13], [8, 6, 10], [8, 15, 17]]), sg = pick(['+', '-']);
      return { q: `${ind}, $\\sigma(X)=${sx}$ et $\\sigma(Y)=${sy}$ : $\\sigma(X${sg}Y)$`, a: eqs(`\\sigma(X${sg}Y)`, `\\sqrt{${sx * sx}+${sy * sy}}`, sz),
        h: 'ce sont les variances qui s’ajoutent, pas les écarts types', chk: val(`ANS**2-c40_cov(c40_ind(c40_two(${mx},${sx * sx}),c40_two(${my},${sy * sy})),lambda x,y: x${sg}y,lambda x,y: x${sg}y), ANS>0`) };
    }
    return { q: `${ind}, $E(X)=${mx}$ et $E(Y)=${my}$ : $E(XY)$`, a: eqs('E(XY)', `${br(mx)}\\times ${br(my)}`, mx * my), h: 'indépendantes : $E(XY)=E(X)\\,E(Y)$', chk: val(`ANS-c40_E(${J},lambda z: z[0]*z[1])`) };
  } },

  { id: '40.G6', c: 40, l: 1, t: 'Covariance : $E(XY)$, variance d’une somme', make() {
    const t = pick([0, 0, 1, 2, 2, 3, 3, 4, 5]), [vx, vy, c] = cov3(), mx = nz(-4, 5), my = nz(-4, 5), e = c + mx * my, w = Math.abs(c) + 1;
    const hk = '$\\Cov(X,Y)=E(XY)-E(X)\\,E(Y)$', hv = '$V(X\\pm Y)=V(X)+V(Y)\\pm 2\\,\\Cov(X,Y)$';
    if (t === 0) return { q: `$E(X)=${mx}$, $E(Y)=${my}$ et $E(XY)=${e}$ : $\\Cov(X,Y)$`, a: eqs('\\Cov(X,Y)', `${e}-${br(mx)}\\times ${br(my)}`, c), h: hk,
      chk: val(`c40_E(c40_pair(${mx},${my},${w},${w},ANS),lambda z: z[0]*z[1])-(${e})`) };
    if (t === 1) return { q: `$E(X)=${mx}$, $E(Y)=${my}$ et $\\Cov(X,Y)=${c}$ : $E(XY)$`, a: eqs('E(XY)', `${c}+${br(mx)}\\times ${br(my)}`, e), h: hk,
      chk: val(`ANS-c40_E(c40_pair(${mx},${my},${w},${w},${c}),lambda z: z[0]*z[1])`) };
    const data = `$V(X)=${vx}$, $V(Y)=${vy}$`, P = c => `c40_pair(${mx},${my},${vx},${vy},${c})`;
    if (t === 2 || t === 3) {
      const sg = t === 2 ? '+' : '-', k = t === 2 ? 1 : -1;
      return { q: `${data} et $\\Cov(X,Y)=${c}$ : $V(X${sg}Y)$`, a: eqs(`V(X${sg}Y)`, `${vx}+${vy}${sg}2\\times ${br(c)}`, vx + vy + 2 * k * c), h: hv,
        chk: val(`ANS-c40_cov(${P(c)},lambda x,y: x${sg}y,lambda x,y: x${sg}y)`) };
    }
    const sg = t === 4 ? '+' : '-', k = t === 4 ? 1 : -1, u = vx + vy + 2 * k * c;
    return { q: `${data} et $V(X${sg}Y)=${u}$ : $\\Cov(X,Y)$`, a: eqs('\\Cov(X,Y)', k === 1 ? `\\frac{${u}-${vx}-${vy}}{2}` : `\\frac{${vx}+${vy}-${u}}{2}`, c), h: hv,
      chk: val(`c40_cov(${P('ANS')},lambda x,y: x${sg}y,lambda x,y: x${sg}y)-${u}`) };
  } },

  { id: '40.G7', c: 40, l: 2, t: 'Covariance : bilinéarité', make() {
    const t = pick([0, 0, 1, 1, 2, 3, 3, 4]), [vx, vy, c] = cov3(), P = `c40_pair(1,-2,${vx},${vy},${c})`;
    const hb = 'bilinéarité : développer comme un produit, avec $\\Cov(X,X)=V(X)$ ; les constantes disparaissent';
    const C = (f, g) => val(`ANS-c40_cov(${P},lambda x,y: ${f},lambda x,y: ${g})`), py = (a, b, k = 0) => `(${a})*x+(${b})*y+(${k})`;
    if (t === 0) {
      const [a, d] = until(() => [nz(-4, 4), nz(-4, 4)], ([a, d]) => a * d !== 1), b = nz(-5, 5), e = nz(-5, 5), U = sum([[a, 'X'], [b, '']]), W = sum([[d, 'Y'], [e, '']]);
      return { q: `$\\Cov(X,Y)=${c}$ : $\\Cov(${U},${W})$`, a: eqs(`\\Cov(${U},${W})`, `${br(a)}\\times ${br(d)}\\times ${br(c)}`, a * d * c), h: hb, chk: C(py(a, 0, b), py(0, d, e)) };
    }
    if (t === 1) {
      const [a, b] = until(() => [nz(-3, 3), nz(-3, 3)], () => true), first = ri(0, 1), U = sum([[a, 'X'], [b, 'Y']]);
      return first
        ? { q: `$V(X)=${vx}$ et $\\Cov(X,Y)=${c}$ : $\\Cov(X,${U})$`, a: eqs(`\\Cov(X,${U})`, comb([[a, vx], [b, c]]), a * vx + b * c), h: hb, chk: C('x', py(a, b)) }
        : { q: `$V(Y)=${vy}$ et $\\Cov(X,Y)=${c}$ : $\\Cov(${U},Y)$`, a: eqs(`\\Cov(${U},Y)`, comb([[a, c], [b, vy]]), a * c + b * vy), h: hb, chk: C(py(a, b), 'y') };
    }
    if (t === 2) {
      const [ux, uy] = until(() => [ri(1, 12), ri(1, 12)], ([p, q]) => p !== q);
      return { q: `$V(X)=${ux}$ et $V(Y)=${uy}$ : $\\Cov(X+Y,X-Y)$`, a: eqs('\\Cov(X+Y,X-Y)', 'V(X)-V(Y)', `${ux}-${uy}`, ux - uy), h: `${hb} ; les deux termes en $\\Cov(X,Y)$ se compensent`,
        chk: val(`ANS-c40_cov(c40_pair(1,-2,${ux},${uy},Rational(1,2)),lambda x,y: x+y,lambda x,y: x-y)`) };
    }
    if (t === 3) {
      const [a, b] = until(() => [nz(-3, 3), nz(-3, 3)], ([a, b]) => Math.abs(a) + Math.abs(b) > 2), Z = sum([[a, 'X'], [b, 'Y']]);
      const sq = k => (k * k === 1 ? '' : `${k * k}\\times `);
      return { q: `$V(X)=${vx}$, $V(Y)=${vy}$ et $\\Cov(X,Y)=${c}$ : $V(${Z})$`,
        a: eqs(`V(${Z})`, `${sq(a)}${vx}+${sq(b)}${vy}${a * b < 0 ? '-' : '+'}${2 * Math.abs(a * b)}\\times ${br(c)}`, a * a * vx + b * b * vy + 2 * a * b * c),
        h: '$V(aX+bY)=a^2\\,V(X)+b^2\\,V(Y)+2ab\\,\\Cov(X,Y)$', chk: C(py(a, b), py(a, b)) };
    }
    const [a, b] = until(() => [nz(-2, 3), nz(-2, 3)], ([a, b]) => a + b !== 0 && a !== b), U = sum([[1, 'X'], [a, 'Y']]), W = sum([[1, 'X'], [b, 'Y']]);
    return { q: `$V(X)=${vx}$, $V(Y)=${vy}$ et $\\Cov(X,Y)=${c}$ : $\\Cov(${U},${W})$`,
      a: eqs(`\\Cov(${U},${W})`, comb([[1, vx], [a + b, c], [a * b, vy]]), vx + (a + b) * c + a * b * vy), h: hb, chk: C(py(1, a), py(1, b)) };
  } },

  { id: '40.G8', c: 40, l: 1, t: 'Coefficient de corrélation linéaire (ECG)', make() {
    const t = pick([0, 0, 0, 1, 1, 2, 3]), h = '$\\rho(X,Y)=\\frac{\\Cov(X,Y)}{\\sigma(X)\\,\\sigma(Y)}$';
    const [vx, vy, r] = pick([[4, 9, 6], [9, 4, 6], [1, 4, 2], [4, 4, 4], [9, 16, 12], [2, 8, 4], [8, 2, 4], [3, 12, 6], [4, 25, 10], [1, 9, 3], [16, 25, 20], [9, 9, 9], [2, 18, 6], [4, 16, 8]]);
    const c = until(() => nz(-r + 1, r - 1), c => Math.abs(c) < r), rho = fr(c, r), P = `c40_pair(1,2,${vx},${vy},${c})`;
    if (t === 0) return { q: `$\\Cov(X,Y)=${c}$, $V(X)=${vx}$ et $V(Y)=${vy}$ : $\\rho(X,Y)$`, a: eqs('\\rho(X,Y)', `\\frac{${c}}{\\sqrt{${vx}\\times ${vy}}}`, fl(rho)), h,
      chk: val(`ANS-c40_rho(${P},${PX},${PY})`) };
    if (t === 1) {
      const [sx, sy] = pick([[2, 3], [3, 2], [2, 5], [4, 3], [2, 2], [3, 4], [5, 2], [6, 2], [3, 3]]), q = fr(...pick([[1, 2], [-1, 2], [1, 3], [-1, 3], [2, 3], [-2, 3], [1, 4], [3, 4], [-3, 4], [1, 6], [-1, 6], [5, 6]])), cv = rmul(q, R(sx * sy));
      return { q: `$\\rho(X,Y)=${fl(q)}$, $\\sigma(X)=${sx}$ et $\\sigma(Y)=${sy}$ : $\\Cov(X,Y)$`, a: eqs('\\Cov(X,Y)', `${fl(q)}\\times ${sx}\\times ${sy}`, fl(cv)), h,
        chk: val(`c40_rho(c40_pair(1,2,${sx * sx},${sy * sy},ANS),${PX},${PY})-${rpy(q)}`) };
    }
    if (t === 2) {
      const a = until(() => nz(-5, 5), a => a !== 1), b = nz(-6, 6), s = a > 0 ? 1 : -1;
      return { q: `$V(X)\\neq 0$ et $Y=${psum([[a, 'X'], [b, '']])}$ : $\\rho(X,Y)$`, a: `$${s}$ : $Y$ est une fonction affine ${s > 0 ? 'croissante' : 'décroissante'} de $X$`,
        h: '$|\\rho(X,Y)|=1$ exactement quand $Y$ est une fonction affine de $X$ ; le signe est celui de la pente',
        chk: val(`ANS-c40_rho([((x,(${a})*x+(${b})),p) for x,p in ${`[(-1,Rational(1,4)),(0,Rational(1,4)),(3,Rational(1,2))]`}],${PX},${PY})`) };
    }
    const [a, d] = until(() => [nz(-4, 4), nz(-4, 4)], ([a, d]) => a * d !== 1), b = nz(-5, 5), e = nz(-5, 5), s = a * d > 0 ? 1 : -1, U = sum([[a, 'X'], [b, '']]), W = sum([[d, 'Y'], [e, '']]);
    return { q: `$\\rho(X,Y)=${fl(rho)}$ : $\\rho(${U},${W})$`, a: `$${fl(fr(s * c, r))}$ : ${s > 0 ? 'les deux coefficients ont le même signe' : 'les deux coefficients sont de signes contraires, le signe change'}, et les constantes ne comptent pas`,
      h: '$\\rho(aX+b,cY+d)=\\pm\\rho(X,Y)$, avec le signe du produit $ac$',
      chk: val(`ANS-c40_rho(${P},lambda x,y: (${a})*x+(${b}),lambda x,y: (${d})*y+(${e}))`) };
  } },

  { id: '40.G9', c: 40, l: 2, t: 'Théorème de transfert', make() {
    const [tex, g, py, pool] = pick(TRANSFER)();
    const L = until(() => law(3, pool, [3, 4, 5, 6]), L => new Set(L.xs.map(x => fl(g(x)))).size > 1 && (tex !== '|X|' || L.xs[0] < 0) && (tex !== 'X^2' || L.xs[0] < 0));
    const terms = L.xs.map((x, i) => [g(x), L.ps[i]]).filter(([v]) => v[0]);
    const prod = ([v, p]) => (v[1] === 1 && Math.abs(v[0]) === 1 ? (v[0] < 0 ? '-' : '') + fl(p) : `${fl(v)}\\times ${fl(p)}`);
    const work = terms.map((u, i) => { const s = prod(u); return i && !s.startsWith('-') ? '+' + s : s; }).join('');
    return { q: `$${table(L)}$ : $E\\!\\left(${tex}\\right)$`, a: eqs(`E\\!\\left(${tex}\\right)`, work, fl(mean(L, g))), h: 'théorème de transfert : $E(g(X))=\\sum g(x)\\,P(X=x)$, sans chercher la loi de $g(X)$',
      chk: val(`ANS-c40_E(${lpy(L)},lambda x: ${py})`) };
  } },

  { id: '40.G10', c: 40, l: 1, t: 'Somme et moyenne de $n$ variables indépendantes de même loi', make() {
    const t = pick([0, 1, 1, 2, 3, 3, 4, 4, 5, 6]), sqn = pick([2, 3, 4, 5, 6, 10]), n = [2, 4, 5].includes(t) ? sqn * sqn : pick([4, 5, 8, 10, 12, 20, 25, 50]);
    const m = nz(-3, 6), s = ri(1, 6), v = [2, 4].includes(t) ? s * s : ri(1, 9);
    if (t === 6) {
      const [sg, k] = pick([[1, 2], [1, 3], [1, 5], [1, 10], [2, 2], [2, 5], [2, 10], [3, 2], [3, 5], [4, 5], [5, 2], [5, 4], [3, 4], [4, 3]]), N = sg * sg * k * k;
      return { q: `$X_1,\\dots,X_n$ sont indépendantes, de même loi, d’écart type $${sg}$, et $\\overline{X}_n=\\frac{X_1+\\dots+X_n}{n}$ : plus petit $n$ tel que $\\sigma(\\overline{X}_n)\\leqslant\\frac{1}{${k}}$`,
        a: `$n=${N}$, car $\\sigma(\\overline{X}_n)=\\frac{${sg}}{\\sqrt{n}}\\leqslant\\frac{1}{${k}}$ équivaut à $\\sqrt{n}\\geqslant ${sg * k}$`, h: '$\\sigma(\\overline{X}_n)=\\frac{\\sigma}{\\sqrt{n}}$',
        chk: val(`c40_V(c40_sn(0,${sg * sg},ANS))/ANS**2<=Rational(1,${k * k}), c40_V(c40_sn(0,${sg * sg},ANS-1))/(ANS-1)**2>Rational(1,${k * k})`) };
    }
    const sumT = [0, 1, 2].includes(t), given = [2, 4].includes(t) ? `d’écart type $${s}$` : t === 0 || t === 5 ? `d’espérance $${m}$` : `de variance $${v}$`;
    const def = sumT ? `$S=X_1+\\dots+X_{${n}}$` : `$\\overline{X}=\\frac{X_1+\\dots+X_{${n}}}{${n}}$`, intro = `$X_1,\\dots,X_{${n}}$ sont indépendantes, de même loi, ${given}, et ${def} : `;
    const L = `c40_sn(${m},${v},${n})`, hm = 'la variance d’une somme de variables indépendantes est la somme des variances ; diviser par $n$ divise la variance par $n^2$';
    if (t === 0) return { q: `${intro}$E(S)$`, a: eqs('E(S)', `${n}\\times ${br(m)}`, n * m), h: 'linéarité de l’espérance', chk: val(`ANS-c40_E(${L})`) };
    if (t === 1) return { q: `${intro}$V(S)$`, a: eqs('V(S)', `${n}\\times ${v}`, n * v), h: 'indépendantes : les variances s’ajoutent', chk: val(`ANS-c40_V(${L})`) };
    if (t === 2) return { q: `${intro}$\\sigma(S)$`, a: eqs('\\sigma(S)', `${s}\\sqrt{${n}}`, s * sqn), h: '$V(S)=n\\sigma^2$, donc $\\sigma(S)=\\sigma\\sqrt{n}$', chk: val(`ANS**2-c40_V(${L}), ANS>0`) };
    if (t === 3) return { q: `${intro}$V(\\overline{X})$`, a: eqs('V(\\overline{X})', `\\frac{${v}}{${n}}`, fl(fr(v, n))), h: hm, chk: val(`ANS-c40_V(${L},lambda x: x/${n})`) };
    if (t === 4) return { q: `${intro}$\\sigma(\\overline{X})$`, a: eqs('\\sigma(\\overline{X})', `\\frac{${s}}{\\sqrt{${n}}}`, fl(fr(s, sqn))), h: '$\\sigma(\\overline{X})=\\frac{\\sigma}{\\sqrt{n}}$',
      chk: val(`ANS**2-c40_V(${L},lambda x: x/${n}), ANS>0`) };
    return { q: `${intro}$E(\\overline{X})$`, a: `$E(\\overline{X})=${m}$ : la moyenne a la même espérance que chacune des variables`, h: 'linéarité : $E(S)=n\\,m$, puis on divise par $n$',
      chk: val(`ANS-c40_E(${L},lambda x: x/${n})`) };
  } },

  { id: '40.G11', c: 40, l: 2, t: 'Indicatrices : espérance, variance, nombre moyen', make() {
    const t = pick([0, 0, 0, 1, 2, 2, 3, 3, 4, 5, 5]);
    const h = 'écrire le nombre cherché comme une somme d’indicatrices : son espérance est la somme de leurs espérances, et $E(\\mathbf{1}_A)=P(A)$';
    if (t === 0) {
      const [a, b] = until(() => [ri(2, 6), ri(2, 6)], ([a, b]) => a + b <= 10), k = ri(2, Math.min(4, a + b - 2)), N = a + b;
      return { q: `Une urne contient $${a}$ boules rouges et $${b}$ boules vertes ; on en tire $${k}$ simultanément. Nombre moyen de boules rouges tirées`,
        a: `${eqs(`${k}\\times\\frac{${a}}{${N}}`, fl(fr(k * a, N)))} : chacune des $${k}$ boules tirées est rouge avec la probabilité $\\frac{${a}}{${N}}$`, h,
        chk: val(`ANS-c40_mean(combinations(range(${N}),${k}),lambda u: sum(1 for i in u if i<${a}))`) };
    }
    if (t === 1) {
      const n = ri(3, 6);
      return { q: `$${n}$ lettres sont glissées au hasard dans $${n}$ enveloppes déjà adressées, une par enveloppe. Nombre moyen de lettres placées dans la bonne enveloppe`,
        a: `${eqs(`${n}\\times\\frac{1}{${n}}`, 1)} : chaque lettre est dans la bonne enveloppe avec la probabilité $\\frac{1}{${n}}$`, h,
        chk: val(`ANS-c40_mean(permutations(range(${n})),lambda u: sum(1 for i in range(${n}) if u[i]==i))`) };
    }
    if (t === 2) {
      const coin = ri(0, 1), n = ri(3, coin ? 7 : 5), s = coin ? 2 : 6;
      return { q: `On lance $${n}$ fois ${coin ? 'une pièce équilibrée' : 'un dé équilibré'}. Nombre moyen de lancers qui donnent le même résultat que le lancer précédent`,
        a: `${eqs(`${n - 1}\\times\\frac{1}{${s}}`, fl(fr(n - 1, s)))} : à partir du deuxième, chaque lancer répète le précédent avec la probabilité $\\frac{1}{${s}}$`, h,
        chk: val(`ANS-c40_mean(product(range(${s}),repeat=${n}),lambda u: sum(1 for i in range(1,${n}) if u[i]==u[i-1]))`) };
    }
    if (t === 3) {
      const [m, n] = pick([[2, 2], [2, 3], [3, 2], [3, 3], [4, 2], [3, 4], [4, 3], [2, 4], [5, 2]]), p = fr((m - 1) ** n, m ** n);
      return { q: `On place $${n}$ jetons dans $${m}$ boîtes : chaque jeton va dans une boîte choisie au hasard, indépendamment des autres. Nombre moyen de boîtes vides`,
        a: `${eqs(`${m}\\times\\left(\\frac{${m - 1}}{${m}}\\right)^{${n}}`, fl(rmul(R(m), p)))} : une boîte donnée reste vide avec la probabilité $\\left(\\frac{${m - 1}}{${m}}\\right)^{${n}}$`, h,
        chk: val(`ANS-c40_mean(product(range(${m}),repeat=${n}),lambda u: ${m}-len(set(u)))`) };
    }
    if (t === 4) {
      const n = ri(2, 3), p = rsub(ONE, fr(5 ** n, 6 ** n));
      return { q: `On lance $${n}$ dés équilibrés. Nombre moyen de numéros différents obtenus`,
        a: `${eqs(`6\\times\\left(1-\\left(\\frac{5}{6}\\right)^{${n}}\\right)`, fl(rmul(R(6), p)))} : un numéro donné apparaît avec la probabilité $1-\\left(\\frac{5}{6}\\right)^{${n}}$`, h,
        chk: val(`ANS-c40_mean(product(range(6),repeat=${n}),lambda u: len(set(u)))`) };
    }
    // covariance or variance of indicators, from the probabilities of the events (tenths)
    const [a, b, i] = until(() => [ri(2, 8), ri(2, 8), ri(1, 7)], ([a, b, i]) => i < Math.min(a, b) && a + b - i < 10 && 10 * i !== a * b), D = p => dec(fr(p, 10));
    const atoms = `[((1,1),Rational(${i},10)),((1,0),Rational(${a - i},10)),((0,1),Rational(${b - i},10)),((0,0),Rational(${10 - a - b + i},10))]`;
    if (ri(0, 2)) return { q: `$P(A)=${D(a)}$, $P(B)=${D(b)}$ et $P(A\\cap B)=${D(i)}$ : $\\Cov(\\mathbf{1}_A,\\mathbf{1}_B)$`,
      a: eqs('\\Cov(\\mathbf{1}_A,\\mathbf{1}_B)', 'P(A\\cap B)-P(A)\\,P(B)', `${D(i)}-${D(a)}\\times ${D(b)}`, dec(fr(10 * i - a * b, 100))), h: '$\\mathbf{1}_A\\mathbf{1}_B=\\mathbf{1}_{A\\cap B}$ et $E(\\mathbf{1}_A)=P(A)$',
      chk: val(`ANS-c40_cov(${atoms},${PX},${PY})`) };
    return { q: `$P(A)=${D(a)}$ : $V(\\mathbf{1}_A)$`, a: eqs('V(\\mathbf{1}_A)', `${D(a)}\\times ${D(10 - a)}`, dec(fr(a * (10 - a), 100))), h: '$\\mathbf{1}_A$ suit une loi de Bernoulli de paramètre $P(A)$ : $V(\\mathbf{1}_A)=P(A)\\,(1-P(A))$',
      chk: val(`ANS-c40_cov(${atoms},${PX},${PX})`) };
  } },

  { id: '40.G12', c: 40, l: 1, t: 'Jeu : gain moyen, mise équitable', make() {
    const t = pick([0, 0, 0, 1, 1, 2, 3, 3]);
    if (t === 3) {
      const L = law(3, [0], [4, 5, 6, 8, 10]), [p1, p2] = L.ps, a = ri(2, 12), b = until(() => ri(1, 8), b => b !== a), c = ri(1, 6), v = rsub(radd(rmul(R(a), p1), rmul(R(b), p2)), rmul(R(c), L.ps[2]));
      return { q: `Une roue de loterie fait gagner $${a}$ € avec la probabilité $${fl(p1)}$, $${b}$ € avec la probabilité $${fl(p2)}$, et fait perdre $${c}$ € sinon. Gain algébrique moyen`,
        a: `${eqs('E(G)', `${a}\\times ${fl(p1)}+${b}\\times ${fl(p2)}-${c}\\times ${fl(L.ps[2])}`, fl(v))} €`, h: 'la probabilité de perdre est le complément à $1$ ; le gain moyen est l’espérance du gain algébrique',
        chk: val(`ANS-c40_E([(${a},${rpy(p1)}),(${b},${rpy(p2)}),(${-c},1-${rpy(p1)}-${rpy(p2)})])`) };
    }
    const [ev, pred, pr, U, thr] = pick(EVENTS), p = fr(...pr), m = ri(1, 5);
    if (t === 2) {
      const g = rmul(R(m), fr(p[1], p[0]));
      return { q: `Pour une mise de $${m}$ €, ${thr} : on reçoit $g$ € si ${ev}, rien sinon. Valeur de $g$ pour laquelle le jeu est équitable`,
        a: `$g=${fl(g)}$ € : il faut $g\\times ${fl(p)}=${m}$`, h: 'jeu équitable : le gain algébrique moyen est nul, donc la somme reçue en moyenne est égale à la mise',
        chk: val(`c40_mean(${U},lambda u: ANS*int(${pred})-${m})`) };
    }
    const g = until(() => pick([2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 60]), g => g > m && (g * p[0] % p[1] === 0 || ri(0, 3) === 0)), gp = rmul(R(g), p);
    if (t === 1) return { q: `Dans un jeu, ${thr} : on reçoit $${g}$ € si ${ev}, rien sinon. Mise pour laquelle le jeu est équitable`, a: `${eqs(`${g}\\times ${fl(p)}`, fl(gp))} €`,
      h: 'jeu équitable : la mise est égale à la somme reçue en moyenne', chk: val(`c40_mean(${U},lambda u: ${g}*int(${pred})-ANS)`) };
    const v = rsub(gp, R(m)), sg = rcmp(v, [0, 1]);
    return { q: `On mise $${m}$ €, puis ${thr} : on reçoit $${g}$ € si ${ev}, rien sinon. Gain algébrique moyen`,
      a: `${eqs('E(G)', `${g}\\times ${fl(p)}-${m}`, fl(v))} € : le jeu est ${sg > 0 ? 'favorable au joueur' : sg < 0 ? 'défavorable au joueur' : 'équitable'}`,
      h: 'gain algébrique : somme reçue moins la mise ; son espérance est la somme reçue en moyenne, moins la mise', chk: val(`ANS-c40_mean(${U},lambda u: ${g}*int(${pred})-${m})`) };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
