// Chapter 46 — Estimation (ECG). The whole chapter is ECG year 2: its title carries the flag, the families
// carry none. Kept inside the program: "sans biais" (no bias as a quantity, no quadratic risk), "estimateur
// convergent" with its sufficient condition, confidence intervals for a proportion (Bienaymé-Tchebychev, or
// asymptotic with p(1-p) bounded by 1/4) and for the mean of a normal law with a known standard deviation.
// The quantile needed is always given in the statement.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where
// the moments are obtained by summing or integrating the law, the expectation and variance of an estimator by
// expanding it on a small sample, and the levels by integrating the normal density (helpers c46_* of
// tools/chk/ch46.py).
import { ri, pick, until } from '../gen.js';
import { rsub, rpy, dec, LAW, follows, fr, fl, rmul, rdiv, sized } from './lib-proba.js';

const ONE = [1, 1], R = k => [k, 1];
const eqs = (...parts) => `$${parts.filter(p => p !== null && p !== undefined).map(String).filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
const val = expr => ({ k: 'val', f: `lambda ANS: [${expr}]` });
const txt = expr => ({ k: 'txt', f: `lambda ANS: ${expr}` });
const D = r => (dec(r) !== null ? dec(r) : fl(r));             // decimal writing when it is finite
const plus = b => (b === 0 ? '' : b > 0 ? `+${b}` : String(b));
const Xb = '\\overline{X}_n', LE = '\\leqslant ', GE = '\\geqslant ';
const isSq = k => Number.isInteger(Math.sqrt(k)), rt = ([a, b]) => [Math.round(Math.sqrt(a)), Math.round(Math.sqrt(b))];
// a product of LaTeX factors: the numbers are multiplied and written first, a sum is put in brackets
const fac = L => {
  const num = L.filter(f => /^\d+$/.test(f)).reduce((a, f) => a * +f, 1), F = [...(num === 1 ? [] : [String(num)]), ...L.filter(f => !/^\d+$/.test(f))];
  return F.length ? F.map(f => (F.length > 1 && /[+-]/.test(f) ? `(${f})` : f)).join('') : '1';
};
const frac = (N, Dn) => (Dn === '1' ? N : `\\frac{${N}}{${Dn}}`);
const M = (n, d = '1') => ({ n, d });                         // an expectation written as a quotient of factors
const times = (cn, cd, m) => frac(fac([cn, m.n]), fac([cd, m.d]));
// the python forms used by the checks: the sample is the list X, its mean is MEAN
const MEAN = 'sum(X)/len(X)';

// 46.G1: laws whose expectation is the quantity to estimate
const GEN = [
  { law: LAW.Ber('p'), py: "lambda v: ('Ber',v)", par: 'p', mu: M('p'), gpy: 'lambda v: v' },
  { law: LAW.P('\\lambda'), py: "lambda v: ('P',v)", par: 'lambda', mu: M('\\lambda'), gpy: 'lambda v: v' },
  { law: LAW.N('m', '1'), py: "lambda v: ('N',v,1)", par: 'm', mu: M('m'), gpy: 'lambda v: v' },
  { law: LAW.E('\\lambda'), py: "lambda v: ('E',v)", par: 'lambda', mu: M('1', '\\lambda'), gpy: 'lambda v: 1/v' },
  { law: LAW.G('p'), py: "lambda v: ('G',v)", par: 'p', mu: M('1', 'p'), gpy: 'lambda v: 1/v' },
];
// [T_n, python, E(T_n) with E(X), E(T_n) from E(X) = m]
const same = m => times('1', '1', m);
const EST = [
  [Xb, MEAN, 'E(X)', same], [Xb, MEAN, 'E(X)', same], ['X_1', 'X[0]', 'E(X)', same],
  ['\\frac{X_1+X_n}{2}', '(X[0]+X[-1])/2', '\\frac{E(X)+E(X)}{2}', same],
  ['\\frac{X_1+2X_2}{3}', '(X[0]+2*X[1])/3', '\\frac{E(X)+2E(X)}{3}', same],
  ['\\frac{2X_1+3X_2}{5}', '(2*X[0]+3*X[1])/5', '\\frac{2E(X)+3E(X)}{5}', same],
  ['2X_1-X_2', '2*X[0]-X[1]', '2E(X)-E(X)', same],
  ['X_1+X_2-X_3', 'X[0]+X[1]-X[2]', 'E(X)+E(X)-E(X)', same],
  ['\\frac{X_1+X_2}{3}', '(X[0]+X[1])/3', '\\frac{2}{3}E(X)', m => times('2', '3', m)],
  ['X_1+X_2', 'X[0]+X[1]', '2E(X)', m => times('2', '1', m)],
  [`${Xb}+\\frac{1}{n}`, `${MEAN}+Rational(1,len(X))`, 'E(X)+\\frac{1}{n}', m => `${same(m)}+\\frac{1}{n}`],
  [`\\frac{n}{n+1}${Xb}`, 'sum(X)/(len(X)+1)', '\\frac{n}{n+1}E(X)', m => times('n', 'n+1', m)],
  ['\\frac{1}{n+1}\\sum_{i=1}^{n}X_i', 'sum(X)/(len(X)+1)', '\\frac{n}{n+1}E(X)', m => times('n', 'n+1', m)],
  ['\\frac{1}{n-1}\\sum_{i=1}^{n}X_i', 'sum(X)/(len(X)-1)', '\\frac{n}{n-1}E(X)', m => times('n', 'n-1', m)],
  [`\\frac{n+1}{n}${Xb}`, `(len(X)+1)*${MEAN}/len(X)`, '\\frac{n+1}{n}E(X)', m => times('n+1', 'n', m)],
  [`\\frac{${Xb}}{2}`, `${MEAN}/2`, '\\frac{E(X)}{2}', m => times('1', '2', m)],
];
// laws for which the estimator must be adapted: [T_n, python, middle step, E(T_n)]
function special() {
  const N = pick([5, 10, 20]);
  return pick([
    { law: LAW.Uc(0, '\\theta'), py: "lambda v: ('Uc',0,v)", par: 'theta', g: '\\theta', gpy: 'lambda v: v', why: '$E(X)=\\frac{\\theta}{2}$', L: [
      [`2${Xb}`, `2*${MEAN}`, '2E(X)', '\\theta'], [Xb, MEAN, 'E(X)', '\\frac{\\theta}{2}'], ['2X_1', '2*X[0]', '2E(X)', '\\theta'], ['X_1+X_2', 'X[0]+X[1]', '2E(X)', '\\theta'],
      ['X_1+X_2+X_3', 'X[0]+X[1]+X[2]', '3E(X)', '\\frac{3\\theta}{2}'], [`\\frac{2n}{n+1}${Xb}`, '2*sum(X)/(len(X)+1)', '\\frac{2n}{n+1}E(X)', '\\frac{n\\theta}{n+1}'],
      [`2${Xb}-\\frac{1}{n}`, `2*${MEAN}-Rational(1,len(X))`, '2E(X)-\\frac{1}{n}', '\\theta-\\frac{1}{n}'], ['X_1', 'X[0]', 'E(X)', '\\frac{\\theta}{2}']] },
    { law: LAW.B(N, 'p'), py: `lambda v: ('B',${N},v)`, par: 'p', g: 'p', gpy: 'lambda v: v', why: `$E(X)=${N}p$`, L: [
      [Xb, MEAN, 'E(X)', `${N}p`], [`\\frac{${Xb}}{${N}}`, `${MEAN}/${N}`, `\\frac{E(X)}{${N}}`, 'p'], [`\\frac{X_1}{${N}}`, `X[0]/${N}`, `\\frac{E(X)}{${N}}`, 'p'],
      [`\\frac{X_1+X_2}{${N}}`, `(X[0]+X[1])/${N}`, `\\frac{2E(X)}{${N}}`, '2p'], [`\\frac{X_1+X_2}{${2 * N}}`, `(X[0]+X[1])/${2 * N}`, `\\frac{2E(X)}{${2 * N}}`, 'p']] },
    { law: LAW.Ber('p'), py: "lambda v: ('Ber',v)", par: 'p', g: 'p^2', gpy: 'lambda v: v**2', why: '$E(X)=p$ et $X_1^2=X_1$', prod: 1, L: [
      ['X_1X_2', 'X[0]*X[1]', 'E(X_1)E(X_2)', 'p^2'], ['X_1^2', 'X[0]**2', 'E(X_1)', 'p'], ['X_1X_n', 'X[0]*X[-1]', 'E(X_1)E(X_n)', 'p^2']] },
    { law: LAW.Ber('p'), py: "lambda v: ('Ber',v)", par: 'p', g: 'p', gpy: 'lambda v: v', why: '$E(X)=p$ et $X_1^2=X_1$', prod: 1, L: [
      ['X_1^2', 'X[0]**2', 'E(X_1)', 'p'], ['X_1X_2', 'X[0]*X[1]', 'E(X_1)E(X_2)', 'p^2']] },
    { law: LAW.P('\\lambda'), py: "lambda v: ('P',v)", par: 'lambda', g: '\\lambda^2', gpy: 'lambda v: v**2', why: '$E(X)=V(X)=\\lambda$', prod: 1, L: [
      ['X_1X_2', 'X[0]*X[1]', 'E(X_1)E(X_2)', '\\lambda^2'], ['X_1^2', 'X[0]**2', 'V(X_1)+E(X_1)^2', '\\lambda+\\lambda^2'], ['X_1^2-X_1', 'X[0]**2-X[0]', 'V(X_1)+E(X_1)^2-E(X_1)', '\\lambda^2']] },
    { law: LAW.N('m', '1'), py: "lambda v: ('N',v,1)", par: 'm', g: 'm^2', gpy: 'lambda v: v**2', why: '$E(X)=m$ et $V(X)=1$', prod: 1, L: [
      ['X_1X_2', 'X[0]*X[1]', 'E(X_1)E(X_2)', 'm^2'], ['X_1^2', 'X[0]**2', 'V(X_1)+E(X_1)^2', '1+m^2'], ['X_1^2-1', 'X[0]**2-1', 'V(X_1)+E(X_1)^2-1', 'm^2']] },
    { law: LAW.E('\\lambda'), py: "lambda v: ('E',v)", par: 'lambda', g: '\\frac{1}{\\lambda^2}', gpy: 'lambda v: 1/v**2', why: '$E(X)=\\frac{1}{\\lambda}$ et $V(X)=\\frac{1}{\\lambda^2}$', prod: 1, L: [
      ['X_1X_2', 'X[0]*X[1]', 'E(X_1)E(X_2)', '\\frac{1}{\\lambda^2}'], ['X_1^2', 'X[0]**2', 'V(X_1)+E(X_1)^2', '\\frac{2}{\\lambda^2}'], ['\\frac{X_1^2}{2}', 'X[0]**2/2', '\\frac{V(X_1)+E(X_1)^2}{2}', '\\frac{1}{\\lambda^2}']] },
  ]);
}

// 46.G5: laws with numerical parameters: [LaTeX, python, variance, how the variance is found]
const numLaws = () => [
  ...[[1, 2], [1, 5], [1, 4], [1, 10], [4, 5], [9, 10]].map(p => { const v = rmul(p, rsub(ONE, p)); return [LAW.Ber(D(p)), `('Ber',${rpy(p)})`, v, `p(1-p)=${D(v)}`]; }),
  ...[1, 2, 3, 4, 9, 16, 25].map(l => [LAW.P(l), `('P',${l})`, R(l), `\\lambda=${l}`]),
  ...[[1, 2], [1, 3], [1, 4], [1, 5]].map(p => { const v = rdiv(rsub(ONE, p), rmul(p, p)); return [LAW.G(fl(p)), `('G',${rpy(p)})`, v, `\\frac{1-p}{p^2}=${fl(v)}`]; }),
  ...[[16, [1, 2]], [100, [1, 2]], [16, [1, 4]], [25, [1, 5]], [20, [1, 2]], [100, [1, 10]]].map(([N, p]) => { const v = rmul(R(N), rmul(p, rsub(ONE, p))); return [LAW.B(N, fl(p)), `('B',${N},${rpy(p)})`, v, `Np(1-p)=${fl(v)}`]; }),
  ...[[0, 6], [0, 12], [2, 8], [0, 3], [1, 7]].map(([a, b]) => { const v = fr((b - a) ** 2, 12); return [LAW.Uc(a, b), `('Uc',${a},${b})`, v, `\\frac{(b-a)^2}{12}=${fl(v)}`]; }),
  ...[[1, 1], [2, 1], [1, 2], [5, 1], [10, 1], [1, 3], [4, 1]].map(l => { const v = rdiv(ONE, rmul(l, l)); return [LAW.E(fl(l)), `('E',${rpy(l)})`, v, `\\frac{1}{\\lambda^2}=${fl(v)}`]; }),
  ...[1, 4, 9, 16, 25, 36].map(v => { const m = ri(-5, 9); return [LAW.N(m, v), `('N',${m},${v})`, R(v), `\\sigma^2=${v}`]; }),
];

// 46.G6: a linear combination of X_1, X_2... divided by c: LaTeX, python, coefficient of sigma^2
const comb = cs => cs.map((c, i) => (c ? `${c < 0 ? '-' : '+'}${Math.abs(c) === 1 ? '' : Math.abs(c)}X_${i + 1}` : '')).join('').replace(/^\+/, '');
const lin = (cs, c) => ({ T: c === 1 ? comb(cs) : `\\frac{${comb(cs)}}{${c}}`, py: `(${cs.map((k, i) => `${k}*X[${i}]`).join('+').replace(/\+-/g, '-')})/${c}`, v: fr(cs.reduce((s, k) => s + k * k, 0), c * c),
  mid: `${c === 1 ? `(${cs.filter(k => k).map(k => k * k).join('+')})` : `\\frac{${cs.filter(k => k).map(k => k * k).join('+')}}{${c * c}}`}\\sigma^2` });
const sig2 = ([a, b]) => frac(`${a === 1 ? '' : a}\\sigma^2`, String(b));
const UNB = [[[1, 1], 2], [[1, 2], 3], [[1, 3], 4], [[2, 3], 5], [[1, 1, 1], 3], [[1, 1, 2], 4], [[1, 2, 3], 6], [[2, -1], 1], [[1], 1], [[1, 1, 1, 1], 4], [[3, -1], 2], [[1, 4], 5], [[1, 2, 2], 5]];
const TWO = "lambda s: ('two',1,s)";   // a law of standard deviation s for the checks

// 46.G8 to 46.G10: the quantiles given in the statements: t, Phi(t) as given, level 1 - alpha
const QT = [{ t: [49, 25], phi: '0{,}975', lvl: [19, 20] }, { t: [49, 25], phi: '0{,}975', lvl: [19, 20] }, { t: [41, 25], phi: '0{,}95', lvl: [9, 10] }, { t: [129, 50], phi: '0{,}995', lvl: [99, 100] }];
const given = Q => `$\\Phi(${dec(Q.t)})\\approx ${Q.phi}$`;
const close = (cover, lvl) => `abs(${cover}-${rpy(lvl)})<Rational(2,1000)`;
const ivl = (lo, hi) => `\\left[${lo}\\,;${hi}\\right]`;

export const FAMILIES = [
  { id: '46.G1', c: 46, l: 1, t: 'Espérance d’un estimateur : sans biais ?', k: 'On dispose d’un $n$-échantillon $(X_1,\\dots,X_n)$ de la loi de $X$, de moyenne empirique $\\overline{X}_n$. Calculer $E(T_n)$ et dire si $T_n$ est un estimateur sans biais de la quantité indiquée.', make() {
    const want = ri(0, 1) === 1;
    let C, T, py, mid, fin, g, why;
    if (ri(0, 4) < 3) {
      C = pick(GEN); g = same(C.mu); why = `$E(X)=${g}$`;
      [T, py, mid, fin] = pick(EST.map(([T, py, mid, E]) => [T, py, mid, E(C.mu)]).filter(e => (e[3] === g) === want));
    } else {
      C = special(); g = C.g; why = C.why;
      const L = C.L.filter(e => (e[3] === g) === want);
      [T, py, mid, fin] = pick(L.length ? L : C.L);
    }
    const ok = fin === g;
    return { q: `$${follows('X', C.law)}$ et $T_n=${T}$, estimateur de $${g}$`, a: `${eqs('E(T_n)', mid, fin)} : $T_n$ ${ok ? 'est' : 'n’est pas'} sans biais (${why})`,
      h: C.prod ? 'par indépendance, $E(X_1X_2)=E(X_1)E(X_2)$ ; et $E(X_1^2)=V(X_1)+E(X_1)^2$' : 'linéarité de l’espérance : chaque $X_i$ a l’espérance de $X$, donc $E(\\overline{X}_n)=E(X)$ ; comparer ensuite $E(T_n)$ à la quantité à estimer',
      chk: txt(`c46_bias(ANS, tex, '${C.par}', ${C.py}, lambda X: ${py}, ${C.gpy})`) };
  } },
  { id: '46.G2', c: 46, l: 1, t: 'Rendre un estimateur sans biais', k: 'Corriger l’estimateur proposé pour obtenir un estimateur sans biais de la quantité indiquée.', make() {
    const t = pick(['scale', 'scale', 'scale', 'shift', 'shift', 'aff', 'ctx', 'ctx', 'ctx']), [th, thpy] = pick([['\\theta', 'theta'], ['\\theta', 'theta'], ['\\lambda', 'lam'], ['p', 'p'], ['m', 'm']]);
    const H = 'linéarité de l’espérance : $E(aT_n+b)=aE(T_n)+b$ ; choisir $a$ et $b$ pour retrouver la quantité à estimer';
    if (t === 'scale') {
      const [cn, cd, cnp, cdp] = pick([['n', 'n+1'], ['n-1', 'n'], ['n', 'n-1'], ['n+1', 'n'], ['2', '1'], ['1', '2'], ['3', '1'], ['2', '3'], ['n', 'n+2'], ['3', '4'], ['n', '2n+1', 'n', '2*n+1'], ['n-1', 'n+1'], ['2n', 'n+1', '2*n', 'n+1'], ['n+1', '2n', 'n+1', '2*n']]);
      const E = times(cn, cd, M(th)), inv = frac(fac([cd]), fac([cn])), U = cn === '1' ? `${cd}T_n` : cd === '1' ? `\\frac{T_n}{${cn}}` : `\\frac{${cd}}{${cn}}T_n`;
      return { q: `$E(T_n)=${E}$ : estimateur sans biais de $${th}$`, a: `$${U}$ : son espérance est $${inv}\\times ${E}=${th}$`, h: H, chk: txt(`c46_fix(ANS, tex, 'T', '(${cnp || cn})*${thpy}/(${cdp || cd})', '${thpy}')`) };
    }
    if (t === 'shift') {
      const [c, cp] = pick([['\\frac{1}{n}', '1/n'], ['1', '1'], ['\\frac{1}{n+1}', '1/(n+1)'], ['2', '2'], ['\\frac{2}{n}', '2/n'], ['\\frac{1}{n^2}', '1/n**2'], ['\\frac{1}{2n}', '1/(2*n)']]), s = pick([1, -1]), sg = s > 0 ? '+' : '-', op = s > 0 ? '-' : '+';
      return { q: `$E(T_n)=${th}${sg}${c}$ : estimateur sans biais de $${th}$`, a: `$T_n${op}${c}$ : son espérance est $${th}${sg}${c}${op}${c}=${th}$`, h: H, chk: txt(`c46_fix(ANS, tex, 'T', '${thpy}${sg}${cp}', '${thpy}')`) };
    }
    if (t === 'aff') {
      if (ri(0, 3) === 0) return { q: `$E(T_n)=\\frac{n${th}+1}{n+1}$ : estimateur sans biais de $${th}$`, a: `$\\frac{(n+1)T_n-1}{n}$ : $(n+1)E(T_n)-1=n${th}$`, h: H, chk: txt(`c46_fix(ANS, tex, 'T', '(n*${thpy}+1)/(n+1)', '${thpy}')`) };
      const a = pick([2, 3, 4, 5]), b = pick([-3, -2, -1, 1, 2, 3]);
      return { q: `$E(T_n)=${a}${th}${plus(b)}$ : estimateur sans biais de $${th}$`, a: `$\\frac{T_n${plus(-b)}}{${a}}$ : $E(T_n)${plus(-b)}=${a}${th}$`, h: H, chk: txt(`c46_fix(ANS, tex, 'T', '${a}*${thpy}${plus(b)}', '${thpy}')`) };
    }
    // an estimator met in the exercises, with its expectation: [statement, answer, letter, E, target, why]
    const N = pick([5, 10, 20]), a = pick([1, 2, 3]), S = (law, E) => `$${follows('X', law)}$, donc $E(${Xb})=${E}$ : estimateur sans biais de $\\theta$`;
    const [q, U, name, ET, target, why] = pick([
      [`$${follows('X', LAW.Uc(0, '\\theta'))}$ et $M_n=\\max(X_1,\\dots,X_n)$ vérifie $E(M_n)=\\frac{n\\theta}{n+1}$ : estimateur sans biais de $\\theta$`, '\\frac{n+1}{n}M_n', 'M', 'n*theta/(n+1)', 'theta', '$\\frac{n+1}{n}\\times\\frac{n\\theta}{n+1}=\\theta$'],
      [`$${follows('X', LAW.Uc(0, '\\theta'))}$ et $U_n=\\min(X_1,\\dots,X_n)$ vérifie $E(U_n)=\\frac{\\theta}{n+1}$ : estimateur sans biais de $\\theta$`, '(n+1)U_n', 'U', 'theta/(n+1)', 'theta', '$(n+1)\\times\\frac{\\theta}{n+1}=\\theta$'],
      [`$${follows('X', LAW.E('\\lambda'))}$ et $U_n=\\min(X_1,\\dots,X_n)$ vérifie $E(U_n)=\\frac{1}{n\\lambda}$ : estimateur sans biais de $\\frac{1}{\\lambda}$`, 'nU_n', 'U', '1/(n*lam)', '1/lam', '$n\\times\\frac{1}{n\\lambda}=\\frac{1}{\\lambda}$'],
      [`$S_n=\\frac{1}{n}\\sum_{i=1}^{n}(X_i-${Xb})^2$ vérifie $E(S_n)=\\frac{n-1}{n}\\sigma^2$ : estimateur sans biais de $\\sigma^2$`, '\\frac{n}{n-1}S_n', 'S', '(n-1)*sigma**2/n', 'sigma**2', '$\\frac{n}{n-1}\\times\\frac{n-1}{n}\\sigma^2=\\sigma^2$'],
      [S(LAW.Uc(0, '\\theta'), '\\frac{\\theta}{2}'), `2${Xb}`, 'W', 'theta/2', 'theta', '$2\\times\\frac{\\theta}{2}=\\theta$'],
      [S(LAW.U(1, '\\theta'), '\\frac{\\theta+1}{2}'), `2${Xb}-1`, 'W', '(theta+1)/2', 'theta', '$2\\times\\frac{\\theta+1}{2}-1=\\theta$'],
      [S(LAW.Uc('\\theta', '\\theta+1'), '\\theta+\\frac{1}{2}'), `${Xb}-\\frac{1}{2}`, 'W', 'theta+Rational(1,2)', 'theta', '$\\theta+\\frac{1}{2}-\\frac{1}{2}=\\theta$'],
      [S(LAW.Uc(a, '\\theta'), `\\frac{${a}+\\theta}{2}`), `2${Xb}-${a}`, 'W', `(${a}+theta)/2`, 'theta', `$2\\times\\frac{${a}+\\theta}{2}-${a}=\\theta$`],
      [S(LAW.Uc('\\theta', '2\\theta'), '\\frac{3\\theta}{2}'), `\\frac{2}{3}${Xb}`, 'W', '3*theta/2', 'theta', '$\\frac{2}{3}\\times\\frac{3\\theta}{2}=\\theta$'],
      [`$${follows('X', LAW.B(N, 'p'))}$, donc $E(${Xb})=${N}p$ : estimateur sans biais de $p$`, `\\frac{${Xb}}{${N}}`, 'W', `${N}*p`, 'p', `$\\frac{${N}p}{${N}}=p$`],
    ]);
    return { q, a: `$${U}$ : son espérance est ${why}`, h: H, chk: txt(`c46_fix(ANS, tex, '${name}', '${ET}', '${target}')`) };
  } },
  { id: '46.G3', c: 46, l: 1, t: 'Estimateur construit sur la moyenne empirique', k: 'On dispose d’un $n$-échantillon de la loi de $X$, de moyenne empirique $\\overline{X}_n$. Exprimer la quantité à estimer à l’aide de $E(X)$, puis y remplacer $E(X)$ par $\\overline{X}_n$.', make() {
    const P = '[Rational(3,10),Rational(3,5)]', La = '[Rational(3,2),2]', a = pick([1, 2, 3, 4, 5]), b = pick([4, 6, 8, 10, 12]), N = pick([4, 5, 8, 10, 20]), c = pick([2, 4, 6, 8, 10]), k = pick([3, 4]), id = 'lambda v: v';
    // [law, quantity, estimator, why, python law, python quantity, values of the parameter]
    const [law, g, T, why, py, gpy, pts] = pick([
      [LAW.G('p'), 'p', `\\frac{1}{${Xb}}`, '$E(X)=\\frac{1}{p}$, donc $p=\\frac{1}{E(X)}$', "lambda v: ('G',v)", id, P],
      [LAW.G('p'), 'p', `\\frac{1}{${Xb}}`, '$E(X)=\\frac{1}{p}$, donc $p=\\frac{1}{E(X)}$', "lambda v: ('G',v)", id, P],
      [LAW.E('\\lambda'), '\\lambda', `\\frac{1}{${Xb}}`, '$E(X)=\\frac{1}{\\lambda}$, donc $\\lambda=\\frac{1}{E(X)}$', "lambda v: ('E',v)", id, La],
      [LAW.E('\\lambda'), '\\lambda', `\\frac{1}{${Xb}}`, '$E(X)=\\frac{1}{\\lambda}$, donc $\\lambda=\\frac{1}{E(X)}$', "lambda v: ('E',v)", id, La],
      [LAW.Uc(0, '\\theta'), '\\theta', `2${Xb}`, '$E(X)=\\frac{\\theta}{2}$, donc $\\theta=2E(X)$', "lambda v: ('Uc',0,v)", id, '[3,Rational(5,2)]'],
      [LAW.Uc(0, '\\theta'), '\\theta', `2${Xb}`, '$E(X)=\\frac{\\theta}{2}$, donc $\\theta=2E(X)$', "lambda v: ('Uc',0,v)", id, '[3,Rational(5,2)]'],
      [LAW.Uc(a, '\\theta'), '\\theta', `2${Xb}-${a}`, `$E(X)=\\frac{${a}+\\theta}{2}$, donc $\\theta=2E(X)-${a}$`, `lambda v: ('Uc',${a},v)`, id, '[7,Rational(15,2)]'],
      [LAW.Uc('\\theta', b), '\\theta', `2${Xb}-${b}`, `$E(X)=\\frac{\\theta+${b}}{2}$, donc $\\theta=2E(X)-${b}$`, `lambda v: ('Uc',v,${b})`, id, '[1,Rational(5,2)]'],
      [LAW.Uc('\\theta', '2\\theta'), '\\theta', `\\frac{2}{3}${Xb}`, '$E(X)=\\frac{3\\theta}{2}$, donc $\\theta=\\frac{2}{3}E(X)$', "lambda v: ('Uc',v,2*v)", id, '[3,Rational(5,2)]'],
      [LAW.Uc('\\theta', `\\theta+${c}`), '\\theta', `${Xb}-${c / 2}`, `$E(X)=\\theta+${c / 2}$, donc $\\theta=E(X)-${c / 2}$`, `lambda v: ('Uc',v,v+${c})`, id, '[3,Rational(5,2)]'],
      [LAW.Uc(0, `${k}\\theta`), '\\theta', k === 4 ? `\\frac{${Xb}}{2}` : `\\frac{2}{3}${Xb}`, `$E(X)=${k === 4 ? '2\\theta' : '\\frac{3\\theta}{2}'}$, donc $\\theta=${k === 4 ? '\\frac{E(X)}{2}' : '\\frac{2}{3}E(X)'}$`, `lambda v: ('Uc',0,${k}*v)`, id, '[3,Rational(5,2)]'],
      [LAW.Uc('-\\theta', '3\\theta'), '\\theta', Xb, '$E(X)=\\frac{-\\theta+3\\theta}{2}=\\theta$', "lambda v: ('Uc',-v,3*v)", id, '[3,Rational(5,2)]'],
      [LAW.U(1, '\\theta'), '\\theta', `2${Xb}-1`, '$E(X)=\\frac{\\theta+1}{2}$, donc $\\theta=2E(X)-1$', "lambda v: ('U',1,v)", id, '[4,7]'],
      [LAW.U(0, '\\theta'), '\\theta', `2${Xb}`, '$E(X)=\\frac{\\theta}{2}$, donc $\\theta=2E(X)$', "lambda v: ('U',0,v)", id, '[4,7]'],
      [LAW.B(N, 'p'), 'p', `\\frac{${Xb}}{${N}}`, `$E(X)=${N}p$, donc $p=\\frac{E(X)}{${N}}$`, `lambda v: ('B',${N},v)`, id, P],
      [LAW.B(N, 'p'), 'p', `\\frac{${Xb}}{${N}}`, `$E(X)=${N}p$, donc $p=\\frac{E(X)}{${N}}$`, `lambda v: ('B',${N},v)`, id, P],
      [LAW.Ber('p'), 'p', Xb, '$E(X)=p$', "lambda v: ('Ber',v)", id, P],
      [LAW.P('\\lambda'), '\\lambda', Xb, '$E(X)=\\lambda$', "lambda v: ('P',v)", id, La],
      [LAW.gam('\\nu'), '\\nu', Xb, '$E(X)=\\nu$', "lambda v: ('gam',v)", id, '[2,3]'],
      [LAW.E('\\lambda'), '\\frac{1}{\\lambda}', Xb, '$E(X)=\\frac{1}{\\lambda}$', "lambda v: ('E',v)", 'lambda v: 1/v', La],
      [LAW.G('p'), '\\frac{1}{p}', Xb, '$E(X)=\\frac{1}{p}$', "lambda v: ('G',v)", 'lambda v: 1/v', P],
      [LAW.G('p'), '1-p', `1-\\frac{1}{${Xb}}`, '$E(X)=\\frac{1}{p}$, donc $1-p=1-\\frac{1}{E(X)}$', "lambda v: ('G',v)", 'lambda v: 1-v', P],
      [LAW.P('\\lambda'), 'P(X=0)=e^{-\\lambda}', `e^{-${Xb}}`, '$E(X)=\\lambda$', "lambda v: ('P',v)", 'lambda v: exp(-v)', La],
      [LAW.P('\\lambda'), '\\lambda^2', `${Xb}^2`, '$E(X)=\\lambda$', "lambda v: ('P',v)", 'lambda v: v**2', La],
      [LAW.Ber('p'), 'V(X)=p(1-p)', `${Xb}(1-${Xb})`, '$E(X)=p$', "lambda v: ('Ber',v)", 'lambda v: v*(1-v)', P],
      [LAW.E('\\lambda'), 'V(X)=\\frac{1}{\\lambda^2}', `${Xb}^2`, '$E(X)=\\frac{1}{\\lambda}$, donc $V(X)=E(X)^2$', "lambda v: ('E',v)", 'lambda v: 1/v**2', La],
      [LAW.P('\\lambda'), 'V(X)', Xb, '$V(X)=\\lambda=E(X)$', "lambda v: ('P',v)", id, La],
    ]);
    return { q: `$${follows('X', law)}$ : estimateur de $${g}$`, a: `$${T}$ : ${why}`, h: 'retrouver $E(X)$ en fonction du paramètre, puis inverser cette relation', chk: txt(`c46_plug(ANS, tex, ${py}, ${gpy}, ${pts})`) };
  } },
  { id: '46.G4', c: 46, l: 1, t: 'Estimation à partir d’un échantillon observé', k: 'On observe un échantillon de la loi de $X$. Calculer la moyenne observée $\\overline{x}$, puis l’estimation du paramètre obtenue en remplaçant $E(X)$ par $\\overline{x}$.', make() {
    const t = pick(['P', 'G', 'G', 'E', 'E', 'Uc', 'Uc', 'Ber', 'B', 'U']), n = t === 'Ber' ? 10 : pick([4, 5, 5, 6]), N = pick([10, 20]);
    const [lo, hi] = { P: [0, 6], G: [1, 8], E: [1, 9], Uc: [0, 12], Ber: [0, 1], B: [N / 5, N * 4 / 5], U: [1, 12] }[t];
    const fit = ([xs, m]) => {
      if (dec(m) === null || new Set(xs).size < 2 || m[0] === 0) return false;
      if (t === 'Ber') return m[0] < m[1];
      if (t === 'G' || t === 'E') return m[0] > m[1] && m[0] <= 12;                             // 1/x keeps a small denominator
      if (t === 'B') return dec(rdiv(m, R(N))) !== null;
      if (t === 'Uc') return 2 * m[0] >= Math.max(...xs) * m[1];                                   // the estimate 2x is not below an observed value
      if (t === 'U') return (2 * m[0]) % m[1] === 0 && 2 * m[0] / m[1] - 1 >= Math.max(...xs);
      return true;
    };
    const [xs, m] = until(() => { const xs = Array.from({ length: n }, () => ri(lo, hi)); return [xs, fr(xs.reduce((a, b) => a + b, 0), n)]; }, fit);
    const s = xs.reduce((a, b) => a + b, 0), list = `$${xs.join(',\\ ')}$`, mean = eqs('\\overline{x}', `\\frac{${s}}{${n}}`, D(m)), X = '\\overline{x}';
    // [law, parameter, estimate as a formula of the mean (null: the mean itself), its value, python law of the estimated parameter]
    const [law, par, form, est, py] = {
      P: [LAW.P('\\lambda'), '\\lambda', null, m, "('P',ANS[0])"], Ber: [LAW.Ber('p'), 'p', null, m, "('Ber',ANS[0])"],
      G: [LAW.G('p'), 'p', `\\frac{1}{${X}}`, rdiv(ONE, m), "('G',ANS[1])"], E: [LAW.E('\\lambda'), '\\lambda', `\\frac{1}{${X}}`, rdiv(ONE, m), "('E',ANS[1])"],
      Uc: [LAW.Uc(0, '\\theta'), '\\theta', `2${X}`, rmul(R(2), m), "('Uc',0,ANS[1])"], U: [LAW.U(1, '\\theta'), '\\theta', `2${X}-1`, rsub(rmul(R(2), m), ONE), "('U',1,ANS[1])"],
      B: [LAW.B(N, 'p'), 'p', `\\frac{${X}}{${N}}`, rdiv(m, R(N)), `('B',${N},ANS[1])`],
    }[t];
    return { q: `$${follows('X', law)}$ ; valeurs observées : ${list}. Estimation de $${par}$`, a: form ? `${mean}, d’où l’estimation $${form}=${D(est)}$ de $${par}$` : `${mean}, qui est l’estimation de $${par}$`,
      h: 'la moyenne observée remplace $E(X)$ : écrire le paramètre en fonction de $E(X)$', chk: { k: 'vals', f: `lambda ANS: [ANS[0]-Rational(${s},${n}), c46_mom(${py})-ANS[0]]` } };
  } },
  { id: '46.G5', c: 46, l: 1, t: 'Variance de la moyenne empirique', k: 'On dispose d’un $n$-échantillon $(X_1,\\dots,X_n)$ de la loi indiquée, de moyenne empirique $\\overline{X}_n$.', make() {
    const t = pick(['Vn', 'Vn', 'Vnum', 'sd', 'sd', 'nsd', 'nv']), sq = t === 'sd' || t === 'nsd';
    const C = [[1, 10], [1, 100], [1, 20], [1, 5], [1, 2], [1, 4], [1, 50], [1, 1000]], whole = k => k[1] === 1 && k[0] >= 2;
    // the threshold c is drawn with the law, so that the bound on n is an integer
    const [[law, py, v, why], c] = until(() => [pick(numLaws().filter(L => !sq || (isSq(L[2][0]) && isSq(L[2][1])))), pick(C)],
      ([L, c]) => t === 'nsd' ? whole(rdiv(rt(L[2]), c)) && rdiv(rt(L[2]), c)[0] <= 400 : t !== 'nv' || (whole(rdiv(L[2], c)) && rdiv(L[2], c)[0] <= 100000)), head = `$${follows('X_1', law)}$ : `, car = `, car $V(X_1)=${why}$`, H = 'par indépendance, $V(\\overline{X}_n)=\\frac{V(X_1)}{n}$ : retrouver d’abord la variance de la loi';
    if (t === 'Vn') return { q: `${head}$V(${Xb})$ en fonction de $n$`, a: `${eqs(`V(${Xb})`, '\\frac{V(X_1)}{n}', frac(String(v[0]), fac([String(v[1]), 'n'])))}${car}`, h: H, chk: val(`ANS*n-c46_var(${py})`) };
    if (t === 'Vnum') {
      const n = pick([4, 5, 10, 20, 25, 50, 100]), r = rdiv(v, R(n)), W = `\\overline{X}_{${n}}`;
      return { q: `${head}$V(${W})$`, a: `${eqs(`V(${W})`, `\\frac{V(X_1)}{${n}}`, D(r))}${car}`, h: H, chk: val(`ANS*${n}-c46_var(${py})`) };
    }
    if (t === 'sd') {
      const n = pick([4, 9, 16, 25, 36, 100, 400]), s = rt(v), r = rdiv(s, R(Math.sqrt(n))), W = `\\overline{X}_{${n}}`;
      return { q: `${head}écart type $\\sigma(${W})$`, a: `${eqs(`\\sigma(${W})`, `\\frac{\\sigma(X_1)}{\\sqrt{${n}}}`, D(r))}${car}`, h: 'l’écart type de la moyenne est $\\frac{\\sigma(X_1)}{\\sqrt{n}}$ : retrouver d’abord la variance de la loi', chk: val(`ANS**2*${n}-c46_var(${py}), ANS>0`) };
    }
    if (t === 'nsd') {
      const s = rt(v), k = rdiv(s, c);
      return { q: `${head}plus petit $n$ tel que $\\sigma(${Xb})${LE}${D(c)}$`, a: `$n=${k[0] ** 2}$ : $\\sigma(${Xb})=\\frac{${D(s)}}{\\sqrt{n}}${LE}${D(c)}$ équivaut à $\\sqrt{n}${GE}${k[0]}$${car}`, h: 'résoudre $\\frac{\\sigma(X_1)}{\\sqrt{n}}\\leqslant c$, soit $\\sqrt{n}\\geqslant\\frac{\\sigma(X_1)}{c}$',
        chk: val(`c46_nmin(ANS, lambda k: c46_var(${py})/k, ${rpy(rmul(c, c))})`) };
    }
    const k = rdiv(v, c);
    return { q: `${head}plus petit $n$ tel que $V(${Xb})${LE}${D(c)}$`, a: `$n=${k[0]}$ : $V(${Xb})=${frac(String(v[0]), fac([String(v[1]), 'n']))}${LE}${D(c)}$ équivaut à $n${GE}${k[0]}$${car}`, h: 'résoudre $\\frac{V(X_1)}{n}\\leqslant c$, soit $n\\geqslant\\frac{V(X_1)}{c}$',
      chk: val(`c46_nmin(ANS, lambda k: c46_var(${py})/k, ${rpy(c)})`) };
  } },
  { id: '46.G6', c: 46, l: 2, t: 'Variance d’un estimateur', k: 'On dispose d’un $n$-échantillon $(X_1,\\dots,X_n)$, de moyenne empirique $\\overline{X}_n$, d’une loi de variance $\\sigma^2$ ou de la loi de $X$ indiquée. Calculer la variance demandée.', make() {
    const t = pick(['lin', 'lin', 'n', 'n', 'law', 'law', 'law', 'cmp', 'cmp']), H = 'les $X_i$ sont indépendantes : $V(aX_1+bX_2)=a^2V(X_1)+b^2V(X_2)$, les constantes ajoutées ne comptent pas, et $V(\\overline{X}_n)=\\frac{\\sigma^2}{n}$';
    if (t === 'lin') {
      const [cs, c] = until(() => [[ri(1, 3), ri(-2, 4), pick([0, 0, 1, 2, 3])], pick([1, 2, 3, 4, 5, 6])], ([cs, c]) => cs[1] !== 0 && cs.reduce((s, k) => s + k * k, 0) > c * c / 6), L = lin(cs, c);
      return { q: `$T=${L.T}$ : $V(T)$ en fonction de $\\sigma^2$`, a: eqs('V(T)', L.mid, sig2(L.v)), h: H, chk: txt(`c46_var_of(ANS, tex, 0, 'sigma', ${TWO}, lambda X: ${L.py})`) };
    }
    if (t === 'n') {
      // [T_n, python, middle step, V(T_n)]
      const [T, py, mid, fin] = pick([
        [`${Xb}+\\frac{1}{n}`, `${MEAN}+Rational(1,len(X))`, `V(${Xb})`, '\\frac{\\sigma^2}{n}'], [`1-${Xb}`, `1-${MEAN}`, `V(${Xb})`, '\\frac{\\sigma^2}{n}'],
        [`\\frac{n}{n+1}${Xb}`, 'sum(X)/(len(X)+1)', '\\frac{n^2}{(n+1)^2}\\times\\frac{\\sigma^2}{n}', '\\frac{n\\sigma^2}{(n+1)^2}'], [`2${Xb}`, `2*${MEAN}`, '4\\times\\frac{\\sigma^2}{n}', '\\frac{4\\sigma^2}{n}'],
        [`3${Xb}-1`, `3*${MEAN}-1`, '9\\times\\frac{\\sigma^2}{n}', '\\frac{9\\sigma^2}{n}'], ['\\frac{1}{n-1}\\sum_{i=1}^{n}X_i', 'sum(X)/(len(X)-1)', '\\frac{1}{(n-1)^2}\\times n\\sigma^2', '\\frac{n\\sigma^2}{(n-1)^2}'],
        ['\\frac{1}{n+1}\\sum_{i=1}^{n}X_i', 'sum(X)/(len(X)+1)', '\\frac{1}{(n+1)^2}\\times n\\sigma^2', '\\frac{n\\sigma^2}{(n+1)^2}'], ['\\frac{X_1+X_n}{2}', '(X[0]+X[-1])/2', '\\frac{\\sigma^2+\\sigma^2}{4}', '\\frac{\\sigma^2}{2}'],
        [`\\frac{${Xb}}{2}`, `${MEAN}/2`, '\\frac{1}{4}\\times\\frac{\\sigma^2}{n}', '\\frac{\\sigma^2}{4n}'], ['X_1+\\dots+X_n', 'sum(X)', null, 'n\\sigma^2'], [`\\frac{n+1}{n}${Xb}`, `(len(X)+1)*${MEAN}/len(X)`, '\\frac{(n+1)^2}{n^2}\\times\\frac{\\sigma^2}{n}', '\\frac{(n+1)^2\\sigma^2}{n^3}'],
      ]);
      return { q: `$T_n=${T}$ : $V(T_n)$ en fonction de $n$ et de $\\sigma^2$`, a: eqs('V(T_n)', mid, fin), h: H, chk: txt(`c46_var_of(ANS, tex, 0, 'sigma', ${TWO}, lambda X: ${py})`) };
    }
    if (t === 'law') {
      const N = pick([5, 10, 20]);
      // [law, python, parameter, V(X), estimators [T, python, middle step, variance]]
      const [law, py, par, vx, L] = pick([
        [LAW.P('\\lambda'), "lambda v: ('P',v)", 'lambda', '\\lambda', [[Xb, MEAN, '\\frac{V(X)}{n}', '\\frac{\\lambda}{n}'], ['\\frac{X_1+X_2}{2}', '(X[0]+X[1])/2', '\\frac{2V(X)}{4}', '\\frac{\\lambda}{2}'], ['2X_1-X_2', '2*X[0]-X[1]', '4V(X)+V(X)', '5\\lambda']]],
        [LAW.Ber('p'), "lambda v: ('Ber',v)", 'p', 'p(1-p)', [[Xb, MEAN, '\\frac{V(X)}{n}', '\\frac{p(1-p)}{n}'], ['X_1-X_2', 'X[0]-X[1]', 'V(X)+V(X)', '2p(1-p)'], ['\\frac{X_1+X_2}{2}', '(X[0]+X[1])/2', '\\frac{2V(X)}{4}', '\\frac{p(1-p)}{2}']]],
        [LAW.E('\\lambda'), "lambda v: ('E',v)", 'lambda', '\\frac{1}{\\lambda^2}', [[Xb, MEAN, '\\frac{V(X)}{n}', '\\frac{1}{n\\lambda^2}'], ['\\frac{X_1+X_2}{2}', '(X[0]+X[1])/2', '\\frac{2V(X)}{4}', '\\frac{1}{2\\lambda^2}'], ['X_1+X_2', 'X[0]+X[1]', '2V(X)', '\\frac{2}{\\lambda^2}']]],
        [LAW.Uc(0, '\\theta'), "lambda v: ('Uc',0,v)", 'theta', '\\frac{\\theta^2}{12}', [[Xb, MEAN, '\\frac{V(X)}{n}', '\\frac{\\theta^2}{12n}'], [`2${Xb}`, `2*${MEAN}`, '\\frac{4V(X)}{n}', '\\frac{\\theta^2}{3n}'], ['2X_1', '2*X[0]', '4V(X)', '\\frac{\\theta^2}{3}'], ['X_1+X_2', 'X[0]+X[1]', '2V(X)', '\\frac{\\theta^2}{6}']]],
        [LAW.Uc(0, '\\theta'), "lambda v: ('Uc',0,v)", 'theta', '\\frac{\\theta^2}{12}', [[`2${Xb}`, `2*${MEAN}`, '\\frac{4V(X)}{n}', '\\frac{\\theta^2}{3n}']]],
        [LAW.G('p'), "lambda v: ('G',v)", 'p', '\\frac{1-p}{p^2}', [[Xb, MEAN, '\\frac{V(X)}{n}', '\\frac{1-p}{np^2}']]],
        [LAW.B(N, 'p'), `lambda v: ('B',${N},v)`, 'p', `${N}p(1-p)`, [[`\\frac{${Xb}}{${N}}`, `${MEAN}/${N}`, `\\frac{V(X)}{${N * N}n}`, `\\frac{p(1-p)}{${N}n}`], [Xb, MEAN, '\\frac{V(X)}{n}', `\\frac{${N}p(1-p)}{n}`]]],
      ]), [T, tp, mid, fin] = pick(L);
      return { q: `$${follows('X', law)}$ : $V\\left(${T}\\right)$`, a: `${eqs(`V\\left(${T}\\right)`, mid, fin)}, car $V(X)=${vx}$`, h: `${H} ; retrouver d’abord $V(X)$`, chk: txt(`c46_var_of(ANS, tex, 0, '${par}', ${py}, lambda X: ${tp})`) };
    }
    const [A, B] = until(() => [pick(UNB), pick(UNB)], ([A, B]) => { const a = lin(...A).v, b = lin(...B).v; return a[0] * b[1] !== b[0] * a[1]; }), T = lin(...A), U = lin(...B), best = T.v[0] * U.v[1] < U.v[0] * T.v[1] ? 'T' : 'U';
    return { q: `$T=${T.T}$ et $U=${U.T}$ sont deux estimateurs sans biais de l’espérance : variances en fonction de $\\sigma^2$, et estimateur de plus petite variance`, a: `$V(T)=${sig2(T.v)}$ et $V(U)=${sig2(U.v)}$ : $${best}$ a la plus petite variance`, h: H,
      chk: txt(`c46_var_of(ANS, tex, 0, 'sigma', ${TWO}, lambda X: ${T.py}) and c46_var_of(ANS, tex, 1, 'sigma', ${TWO}, lambda X: ${U.py}) and c46_smaller(ANS, ('two',1,2), lambda X: ${T.py}, lambda X: ${U.py})`) };
  } },
  { id: '46.G7', c: 46, l: 2, t: 'Estimateur convergent : la condition suffisante', k: 'Pour l’estimateur $T_n$ de $\\theta$, donner les limites de $E(T_n)$ et de $V(T_n)$ quand $n$ tend vers $+\\infty$, puis dire si elles assurent que $T_n$ est un estimateur convergent de $\\theta$ (il suffit que ces limites soient $\\theta$ et $0$).', make() {
    const H = 'condition suffisante : $\\lim E(T_n)=\\theta$ et $\\lim V(T_n)=0$ ; pour une fraction en $n$, comparer les termes de plus haut degré';
    const why = (e, v) => (e && v ? '' : e ? ' ; la limite de $V(T_n)$ n’est pas $0$' : v ? ' ; la limite de $E(T_n)$ n’est pas $\\theta$' : ' ; aucune des deux limites ne convient');
    if (ri(0, 1)) {
      // E(T_n) and V(T_n) are given: [LaTeX, python, limit]
      const ES = [['\\theta', 'theta', '\\theta'], ['\\frac{n\\theta}{n+1}', 'n*theta/(n+1)', '\\theta'], ['\\theta+\\frac{1}{n}', 'theta+1/n', '\\theta'], ['\\frac{(n+1)\\theta}{n}', '(n+1)*theta/n', '\\theta'], ['\\frac{(n-1)\\theta}{n+1}', '(n-1)*theta/(n+1)', '\\theta'],
        ['\\frac{n\\theta+1}{n+2}', '(n*theta+1)/(n+2)', '\\theta'], ['\\theta-\\frac{2}{n+1}', 'theta-2/(n+1)', '\\theta'], ['\\frac{2n\\theta}{n+1}', '2*n*theta/(n+1)', '2\\theta'], ['\\theta+1', 'theta+1', '\\theta+1'],
        ['\\frac{(n+1)\\theta}{2n}', '(n+1)*theta/(2*n)', '\\frac{\\theta}{2}'], ['\\frac{n\\theta}{2n+1}', 'n*theta/(2*n+1)', '\\frac{\\theta}{2}'], ['\\theta+\\frac{n}{n+1}', 'theta+n/(n+1)', '\\theta+1'], ['\\frac{(2n+1)\\theta}{n}', '(2*n+1)*theta/n', '2\\theta']];
      const VS = [['\\frac{\\theta^2}{n}', 'theta**2/n', '0'], ['\\frac{\\theta}{n^2}', 'theta/n**2', '0'], ['\\frac{n\\theta^2}{(n+1)^2}', 'n*theta**2/(n+1)**2', '0'], ['\\frac{\\theta^2}{n(n+2)}', 'theta**2/(n*(n+2))', '0'], ['\\frac{\\theta^2}{\\sqrt{n}}', 'theta**2/sqrt(n)', '0'],
        ['\\frac{(n+1)\\theta^2}{n^2}', '(n+1)*theta**2/n**2', '0'], ['\\frac{\\theta^2}{3n}', 'theta**2/(3*n)', '0'], ['\\theta^2', 'theta**2', '\\theta^2'], ['\\frac{n\\theta^2}{n+1}', 'n*theta**2/(n+1)', '\\theta^2'], ['\\frac{\\theta^2}{4}', 'theta**2/4', '\\frac{\\theta^2}{4}'],
        ['\\frac{(n+1)\\theta^2}{3n}', '(n+1)*theta**2/(3*n)', '\\frac{\\theta^2}{3}'], ['\\frac{n^2\\theta^2}{(n+1)^2}', 'n**2*theta**2/(n+1)**2', '\\theta^2']];
      const yes = ri(0, 1), [E, V] = until(() => [pick(ES), pick(VS)], ([E, V]) => (E[2] === '\\theta' && V[2] === '0') === !!yes), e = E[2] === '\\theta', v = V[2] === '0';
      return { q: `$E(T_n)=${E[0]}$ et $V(T_n)=${V[0]}$`, a: `${yes ? 'Oui' : 'Non'} : $\\lim E(T_n)=${E[2]}$ et $\\lim V(T_n)=${V[2]}$${why(e, v)}`, h: H, chk: txt(`c46_conv(ANS, tex, '${E[1]}', '${V[1]}')`) };
    }
    // T_n built on a sample of expectation theta and variance sigma^2: [T_n, python, E, limit, V, limit]
    const s2n = '\\frac{\\sigma^2}{n}', [T, py, E, le, V, lv] = pick([
      [Xb, MEAN, '\\theta', '\\theta', s2n, '0'], [Xb, MEAN, '\\theta', '\\theta', s2n, '0'], ['X_1', 'X[0]', '\\theta', '\\theta', '\\sigma^2', '\\sigma^2'], ['\\frac{X_1+X_2}{2}', '(X[0]+X[1])/2', '\\theta', '\\theta', '\\frac{\\sigma^2}{2}', '\\frac{\\sigma^2}{2}'],
      ['\\frac{X_1+X_n}{2}', '(X[0]+X[-1])/2', '\\theta', '\\theta', '\\frac{\\sigma^2}{2}', '\\frac{\\sigma^2}{2}'], ['\\frac{1}{n+1}\\sum_{i=1}^{n}X_i', 'sum(X)/(len(X)+1)', '\\frac{n\\theta}{n+1}', '\\theta', '\\frac{n\\sigma^2}{(n+1)^2}', '0'],
      ['\\frac{1}{n-1}\\sum_{i=1}^{n}X_i', 'sum(X)/(len(X)-1)', '\\frac{n\\theta}{n-1}', '\\theta', '\\frac{n\\sigma^2}{(n-1)^2}', '0'], [`${Xb}+\\frac{1}{n}`, `${MEAN}+Rational(1,len(X))`, '\\theta+\\frac{1}{n}', '\\theta', s2n, '0'],
      [`${Xb}-\\frac{1}{n^2}`, `${MEAN}-Rational(1,len(X)**2)`, '\\theta-\\frac{1}{n^2}', '\\theta', s2n, '0'], [`${Xb}+1`, `${MEAN}+1`, '\\theta+1', '\\theta+1', s2n, '0'], [`2${Xb}`, `2*${MEAN}`, '2\\theta', '2\\theta', '\\frac{4\\sigma^2}{n}', '0'],
      [`\\frac{${Xb}}{2}`, `${MEAN}/2`, '\\frac{\\theta}{2}', '\\frac{\\theta}{2}', '\\frac{\\sigma^2}{4n}', '0'], [`\\frac{n+1}{n}${Xb}`, `(len(X)+1)*${MEAN}/len(X)`, '\\frac{(n+1)\\theta}{n}', '\\theta', '\\frac{(n+1)^2\\sigma^2}{n^3}', '0'],
      [`\\frac{n}{n+2}${Xb}`, 'sum(X)/(len(X)+2)', '\\frac{n\\theta}{n+2}', '\\theta', '\\frac{n\\sigma^2}{(n+2)^2}', '0'],
    ]), e = le === '\\theta', v = lv === '0';
    return { q: `Échantillon $(X_1,\\dots,X_n)$ d’une loi d’espérance $\\theta$ et de variance $\\sigma^2$, et $T_n=${T}$`, a: `${e && v ? 'Oui' : 'Non'} : $E(T_n)=${E}$, de limite $${le}$, et $V(T_n)=${V}$, de limite $${lv}$${why(e, v)}`,
      h: `calculer $E(T_n)$ par linéarité et $V(T_n)$ par indépendance, avec $V(${Xb})=\\frac{\\sigma^2}{n}$ ; puis vérifier $\\lim E(T_n)=\\theta$ et $\\lim V(T_n)=0$`, chk: txt(`c46_conv_T(ANS, tex, lambda X: ${py})`) };
  } },
  { id: '46.G8', c: 46, l: 2, t: 'Intervalle de confiance d’une proportion', k: 'Sur $n$ épreuves indépendantes de même probabilité de succès $p$ inconnue, $F_n$ est la fréquence des succès. On cherche un intervalle de confiance de $p$ de la forme $[F_n-\\varepsilon,F_n+\\varepsilon]$, en majorant $p(1-p)$ par $\\frac{1}{4}$.', make() {
    const bt = ri(0, 1) === 1, obs = ri(0, 2) === 0;
    let eps, head, how, hint, cover;
    if (bt) {
      const [n, al] = pick([[1000, [1, 10]], [250, [1, 10]], [4000, [1, 10]], [25000, [1, 10]], [2000, [1, 20]], [500, [1, 20]], [8000, [1, 20]], [10000, [1, 100]], [2500, [1, 100]], [40000, [1, 100]]]), r = Math.round(Math.sqrt(n * al[0] / al[1]));
      eps = fr(1, 2 * r); head = `Inégalité de Bienaymé-Tchebychev, $n=${n}$, niveau de confiance $${D(rsub(ONE, al))}$`;
      how = eqs('\\varepsilon', '\\frac{1}{2\\sqrt{n\\alpha}}', `\\frac{1}{2\\sqrt{${n}\\times ${D(al)}}}`, `\\frac{1}{2\\times ${r}}`, D(eps));
      hint = `$P(|F_n-p|${GE}\\varepsilon)${LE}\\frac{p(1-p)}{n\\varepsilon^2}${LE}\\frac{1}{4n\\varepsilon^2}$ : choisir $\\varepsilon$ pour que ce majorant vaille $\\alpha$, où $1-\\alpha$ est le niveau de confiance`;
      cover = h => `c46_freq_worst(${n},${h})-${rpy(al)}`;
    } else {
      const [Q, n] = until(() => [pick(QT), pick([100, 196, 400, 625, 784, 1600, 2500, 3600, 4900, 6400, 10000])], ([Q, n]) => { const e = dec(rdiv(Q.t, R(2 * Math.sqrt(n)))); return e !== null && e.length <= 8; }), rn = Math.sqrt(n);
      eps = rdiv(Q.t, R(2 * rn)); head = `Théorème limite central, $n=${n}$, niveau de confiance $${D(Q.lvl)}$, ${given(Q)}`;
      how = eqs('\\varepsilon', '\\frac{t}{2\\sqrt{n}}', `\\frac{${dec(Q.t)}}{2\\times ${rn}}`, D(eps));
      hint = '$\\frac{F_n-p}{\\sqrt{p(1-p)/n}}$ suit à peu près la loi $\\mathcal{N}(0,1)$ : $\\varepsilon=t\\sqrt{\\frac{p(1-p)}{n}}$ avec $\\Phi(t)=1-\\frac{\\alpha}{2}$, que l’on majore par $\\frac{t}{2\\sqrt{n}}$';
      cover = h => close(`c46_cover(${h},Rational(1,${4 * n}))`, Q.lvl);
    }
    if (!obs) return { q: `${head} : valeur de $\\varepsilon$`, a: how, h: hint, chk: val(`${cover('ANS')}, ANS>0`) };
    const f = until(() => fr(ri(10, 90), 100), f => f[0] * eps[1] > 2 * eps[0] * f[1] && (f[1] - f[0]) * eps[1] > 2 * eps[0] * f[1]), lo = rsub(f, eps), hi = [f[0] * eps[1] + eps[0] * f[1], f[1] * eps[1]];
    return { q: `${head}, fréquence observée $${D(f)}$ : intervalle de confiance obtenu`, a: `$${ivl(`${D(f)}-${D(eps)}`, `${D(f)}+${D(eps)}`)}=${ivl(D(lo), D(fr(...hi)))}$, avec ${how}`, h: hint,
      chk: txt(`[c46_ivl(ANS, tex)[0]-${rpy(f)}, ${cover('c46_ivl(ANS, tex)[1]')}]`) };
  } },
  { id: '46.G9', c: 46, l: 2, t: 'Intervalle de confiance de la moyenne d’une loi normale', k: 'On dispose d’un $n$-échantillon de la loi $\\mathcal{N}(m,\\sigma^2)$, d’écart type $\\sigma$ connu, de moyenne observée $\\overline{x}$. On cherche un intervalle de confiance de $m$ centré en $\\overline{x}$.', make() {
    const t = pick(['half', 'half', 'ivl', 'ivl', 'ivl', 'quant', 'factor']), W = 't\\frac{\\sigma}{\\sqrt{n}}';
    const H = `$\\frac{${Xb}-m}{\\sigma/\\sqrt{n}}$ suit la loi $\\mathcal{N}(0,1)$ : l’intervalle est $\\left[\\overline{x}-${W},\\overline{x}+${W}\\right]$ avec $\\Phi(t)=1-\\frac{\\alpha}{2}$, où $1-\\alpha$ est le niveau de confiance`;
    if (t === 'quant') {
      const al = pick([[1, 10], [1, 20], [1, 100], [1, 50], [1, 5], [1, 25]]), lvl = rsub(ONE, al);
      return { q: `Niveau de confiance $${D(lvl)}$ : valeur que doit prendre $\\Phi(t)$ pour que $\\left[\\overline{x}-${W},\\overline{x}+${W}\\right]$ convienne`, a: eqs('\\Phi(t)', '1-\\frac{\\alpha}{2}', `1-\\frac{${D(al)}}{2}`, D(rsub(ONE, rdiv(al, R(2))))),
        h: 'il faut $P(-t\\leqslant Z\\leqslant t)=2\\Phi(t)-1=1-\\alpha$ pour $Z$ de loi $\\mathcal{N}(0,1)$', chk: val(`2*ANS-1-${rpy(lvl)}`) };
    }
    if (t === 'factor') {
      const k = pick([2, 3, 4, 5, 10]), why = `la demi-largeur $${W}$ est proportionnelle à $\\frac{1}{\\sqrt{n}}$`;
      if (ri(0, 1)) return { q: `Si l’on multiplie $n$ par $${k * k}$, par combien la demi-largeur de l’intervalle est-elle divisée ?`, a: `Par $${k}$ : ${why}`, h: `la demi-largeur est $${W}$`, chk: { k: 'vals', f: `lambda ANS: [abs(c46_cover(Rational(1,ANS[0]),Rational(1,${k * k}))-c46_cover(1,1))<Rational(1,10**12)]` } };
      return { q: `Pour diviser par $${k}$ la demi-largeur de l’intervalle, par combien faut-il multiplier $n$ ?`, a: `Par $${k * k}$ : ${why}`, h: `la demi-largeur est $${W}$`, chk: { k: 'vals', f: `lambda ANS: [abs(c46_cover(Rational(1,${k}),Rational(1,ANS[0]))-c46_cover(1,1))<Rational(1,10**12)]` } };
    }
    const [Q, sg, n, h] = until(() => { const Q = pick(QT), sg = pick([1, 2, 3, 4, 5, 6, 10]), n = pick([4, 9, 16, 25, 36, 64, 100, 400]); return [Q, sg, n, rmul(Q.t, fr(sg, Math.sqrt(n)))]; }, ([, , , h]) => dec(h) !== null && dec(h).length <= 9), rn = Math.sqrt(n);
    const head = `$\\sigma=${sg}$, $n=${n}$, niveau de confiance $${D(Q.lvl)}$, ${given(Q)}`, how = eqs(W, `${dec(Q.t)}\\times\\frac{${sg}}{${rn}}`, D(h)), cover = x => close(`c46_cover(${x},Rational(${sg * sg},${n}))`, Q.lvl);
    if (t === 'half') return { q: `${head} : demi-largeur de l’intervalle`, a: how, h: H, chk: val(`${cover('ANS')}, ANS>0`) };
    const x = fr(ri(40, 900), 10), lo = rsub(x, h), hi = fr(x[0] * h[1] + h[0] * x[1], x[1] * h[1]);
    return { q: `${head}, $\\overline{x}=${D(x)}$ : intervalle de confiance de $m$`, a: `$${ivl(`${D(x)}-${D(h)}`, `${D(x)}+${D(h)}`)}=${ivl(D(lo), D(hi))}$, car ${how}`, h: H, chk: txt(`[c46_ivl(ANS, tex)[0]-${rpy(x)}, ${cover('c46_ivl(ANS, tex)[1]')}]`) };
  } },
  { id: '46.G10', c: 46, l: 2, t: 'Taille de l’échantillon', k: 'Donner le plus petit entier $n$ pour lequel la demi-largeur de l’intervalle de confiance est au plus égale à la valeur demandée.', make() {
    const t = pick(['ptcl', 'ptcl', 'pbt', 'norm', 'norm']);
    if (t === 'pbt') {
      const al = pick([[1, 10], [1, 20], [1, 100]]), e = pick([[1, 10], [1, 20], [1, 50], [1, 100]]), n = rdiv(ONE, rmul(R(4), rmul(al, rmul(e, e))))[0];
      return { q: `Proportion, inégalité de Bienaymé-Tchebychev, niveau de confiance $${D(rsub(ONE, al))}$ : demi-largeur $\\frac{1}{2\\sqrt{n\\alpha}}$ au plus égale à $${D(e)}$`,
        a: `$n=${n}$ : $\\frac{1}{2\\sqrt{n\\alpha}}${LE}\\varepsilon$ équivaut à $n${GE}\\frac{1}{4\\alpha\\varepsilon^2}=\\frac{1}{4\\times ${D(al)}\\times ${D(e)}^2}=${n}$`, h: 'élever au carré : $4n\\alpha\\geqslant\\frac{1}{\\varepsilon^2}$, avec $\\alpha=1-\\text{niveau}$',
        chk: val(`c46_nmin(ANS, lambda k: c46_freq_worst(k,${rpy(e)}), ${rpy(al)})`) };
    }
    const Q = pick(QT), tq = dec(Q.t), end = r => `$\\sqrt{n}${GE}${D(r)}$, soit $n${GE}${D(rmul(r, r))}$`, up = r => Math.ceil(r[0] * r[0] / (r[1] * r[1]) - 1e-9);
    if (t === 'ptcl') {
      const e = pick([[1, 100], [1, 50], [1, 20], [1, 10], [1, 200], [1, 40], [1, 25]]), r = rdiv(Q.t, rmul(R(2), e));
      return { q: `Proportion, intervalle asymptotique au niveau de confiance $${D(Q.lvl)}$, ${given(Q)} : demi-largeur $\\frac{t}{2\\sqrt{n}}$ au plus égale à $${D(e)}$`,
        a: `$n=${up(r)}$ : $\\frac{${tq}}{2\\sqrt{n}}${LE}${D(e)}$ équivaut à ${end(r)}`, h: 'isoler $\\sqrt{n}$ : $\\sqrt{n}\\geqslant\\frac{t}{2\\varepsilon}$, puis élever au carré et arrondir à l’entier supérieur',
        chk: val(`c46_nmin(ANS, lambda k: -c46_cover(${rpy(e)},Rational(1,4*k)), -c46_cover(${rpy(Q.t)},1))`) };
    }
    const [sg, h] = pick([[5, [1, 1]], [10, [2, 1]], [10, [1, 1]], [1, [1, 10]], [2, [1, 5]], [2, [1, 1]], [4, [2, 1]], [4, [1, 1]], [2, [1, 2]], [20, [1, 1]], [2, [1, 10]], [5, [2, 1]], [10, [4, 1]], [3, [3, 10]], [3, [3, 5]], [1, [1, 5]], [1, [1, 2]], [6, [3, 1]], [15, [3, 1]], [5, [1, 2]]]), r = rmul(Q.t, rdiv(R(sg), h));
    return { q: `Loi normale d’écart type $\\sigma=${sg}$, niveau de confiance $${D(Q.lvl)}$, ${given(Q)} : demi-largeur $t\\frac{\\sigma}{\\sqrt{n}}$ au plus égale à $${D(h)}$`,
      a: `$n=${up(r)}$ : $${tq}\\times\\frac{${sg}}{\\sqrt{n}}${LE}${D(h)}$ équivaut à ${end(r)}`, h: 'isoler $\\sqrt{n}$ : $\\sqrt{n}\\geqslant\\frac{t\\sigma}{h}$ pour une demi-largeur au plus $h$, puis élever au carré et arrondir à l’entier supérieur',
      chk: val(`c46_nmin(ANS, lambda k: -c46_cover(${rpy(h)},Rational(${sg * sg},k)), -c46_cover(${rpy(Q.t)},1))`) };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
