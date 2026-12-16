// Chapter 44 — Lois normales et gamma (ECG, second year only: the chapter title carries "(ECG)" and no family is
// flagged). Centring and reducing, properties of Φ, affine transformations and independent sums of normal laws,
// moments, the function Γ at the points the program allows (Γ(ν+1)=νΓ(ν), Γ(n+1)=n! — never Γ(1/2)), the law
// γ(ν) with ONE parameter, the Gauss integral read on the normal density, quantiles given in the statement.
// The second parameter of N is the variance. No quantile is assumed known: a statement gives the value it needs.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where the
// normal density is integrated numerically and the gamma density exactly (helpers c44_* of tools/chk/ch44.py).
import { ri, pick, until } from '../gen.js';
import { rsub, rpy, dec, LAW, follows, fr, fl, radd, rmul, rdiv, sized } from './lib-proba.js';

const ONE = [1, 1], R = k => [k, 1], INF = '+\\infty', ALL = `\\int_{-\\infty}^{${INF}}`;
const eqs = (...parts) => `$${parts.map(String).filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
const val = expr => ({ k: 'val', f: `lambda ANS: [${expr}]` });
const txt = expr => ({ k: 'txt', f: `lambda ANS: ${expr}` });
const fact = k => (k < 2 ? 1 : k * fact(k - 1));
const VARK = 'Le second paramètre d’une loi normale est sa variance.';
const sg = x => (x < 0 ? `(${x})` : String(x));                 // a number inside a product or a sum
const plus = b => (b === 0 ? '' : b > 0 ? `+${b}` : String(b));
const Phi = z => `\\Phi(${dec(z)})`;                            // z: a positive rational with a finite decimal writing
const neg = z => [-z[0], z[1]];
// the reduced variable of X: "\frac{X-3}{2}"
const red = (mu, s, X = 'X') => { const num = mu === 0 ? X : `${X}${mu < 0 ? '+' : '-'}${Math.abs(mu)}`; return s === 1 ? num : `\\frac{${num}}{${s}}`; };
// a normal law with integer mean and integer standard deviation
const normal = (sds = [1, 2, 2, 3, 3, 4, 5]) => { const mu = ri(-5, 10), s = pick(sds); return { mu, s, v: s * s, law: LAW.N(mu, s * s) }; };
// values of Φ given in statements: [100·z, Φ(z) as written]
const TABLE = [[50, '0{,}691', [691, 1000]], [100, '0{,}841', [841, 1000]], [128, '0{,}9', [9, 10]], [150, '0{,}933', [933, 1000]], [164, '0{,}95', [95, 100]], [196, '0{,}975', [975, 1000]], [200, '0{,}977', [977, 1000]], [258, '0{,}995', [995, 1000]]];
// sqrt(2·pi·v) for the variances used in 44.G8, and the exponent x²/(2v) as it is written
const GAUSS = [
  { v: [1, 1], root: '\\sqrt{2\\pi}', den: '/2', sd: '1' }, { v: [4, 1], root: '2\\sqrt{2\\pi}', den: '/8', sd: '2' }, { v: [9, 1], root: '3\\sqrt{2\\pi}', den: '/18', sd: '3' },
  { v: [2, 1], root: '2\\sqrt{\\pi}', den: '/4', sd: '\\sqrt{2}' }, { v: [1, 2], root: '\\sqrt{\\pi}', den: '', sd: '\\frac{1}{\\sqrt{2}}' }, { v: [8, 1], root: '4\\sqrt{\\pi}', den: '/16', sd: '2\\sqrt{2}' },
  { v: [1, 4], root: '\\frac{\\sqrt{2\\pi}}{2}', den: null, sd: '\\frac{1}{2}' },
];
const expo = (G, u = 'x^2') => (G.den === null ? `e^{-2${u}}` : `e^{-${u}${G.den}}`);

export const FAMILIES = [
  { id: '44.G1', c: 44, l: 1, t: 'Centrer et réduire', k: `Exprimer avec la fonction de répartition $\\Phi$ de la loi $\\mathcal{N}(0,1)$, prise en des points positifs. ${VARK}`, make() {
    const { mu, s, v, law } = normal(), head = `$${follows('X', law)}$ : `, half = k => fr(k, 2), at = k => fr(2 * mu + k * s, 2), A = k => dec(at(k));
    const K = () => until(() => ri(-6, 6), k => k !== 0), ask = pick(['le', 'le', 'gt', 'gt', 'in', 'in', 'in', 'mid']);
    const PN = (lo, hi) => `c44_phi(ANS, tex)-c44_PN(${mu},${v},${lo},${hi})`, Z = red(mu, s);
    if (ask === 'mid') return { q: `${head}$P(X\\leqslant ${mu})$`, a: `${eqs(`P(X\\leqslant ${mu})`, '\\Phi(0)', '\\frac{1}{2}')} : $${mu}$ est la moyenne de $X$`, h: 'la densité d’une loi normale est symétrique par rapport à sa moyenne', chk: txt(PN('-oo', mu)) };
    if (ask === 'le' || ask === 'gt') {
      const k = K(), z = half(Math.abs(k)), le = ask === 'le', E = `P(X${le ? '\\leqslant ' : '>'}${A(k)})`, mid = `P\\left(${Z}${le ? '\\leqslant ' : '>'}${dec(half(k))}\\right)`;
      const end = le ? (k > 0 ? [Phi(z)] : [`\\Phi(${dec(half(k))})`, `1-${Phi(z)}`]) : (k > 0 ? [`1-${Phi(z)}`] : [`1-\\Phi(${dec(half(k))})`, Phi(z)]);
      return { q: `${head}$${E}$`, a: eqs(E, mid, ...end), h: `centrer et réduire : $${Z}$ suit la loi $\\mathcal{N}(0,1)$ ; puis $\\Phi(-x)=1-\\Phi(x)$ si besoin`,
        chk: txt(PN(le ? '-oo' : rpy(at(k)), le ? rpy(at(k)) : 'oo')) };
    }
    const [k1, k2] = until(() => [K(), K()].sort((a, b) => a - b), ([a, b]) => a < b), z1 = half(Math.abs(k1)), z2 = half(Math.abs(k2)), E = `P(${A(k1)}\\leqslant X\\leqslant ${A(k2)})`;
    const mid = `P\\left(${dec(half(k1))}\\leqslant ${Z}\\leqslant ${dec(half(k2))}\\right)`;
    const end = k1 > 0 ? [`${Phi(z2)}-${Phi(z1)}`] : k2 < 0 ? [`\\Phi(${dec(half(k2))})-\\Phi(${dec(half(k1))})`, `${Phi(z1)}-${Phi(z2)}`]
      : -k1 === k2 ? [`${Phi(z2)}-\\Phi(${dec(half(k1))})`, `2${Phi(z2)}-1`] : [`${Phi(z2)}-\\Phi(${dec(half(k1))})`, `${Phi(z2)}+${Phi(z1)}-1`];
    return { q: `${head}$${E}$`, a: eqs(E, mid, ...end), h: `centrer et réduire : $${Z}$ suit la loi $\\mathcal{N}(0,1)$, et $P(a\\leqslant Z\\leqslant b)=\\Phi(b)-\\Phi(a)$ ; puis $\\Phi(-x)=1-\\Phi(x)$`,
      chk: txt(PN(rpy(at(k1)), rpy(at(k2)))) };
  } },
  { id: '44.G2', c: 44, l: 1, t: 'Propriétés de $\\Phi$', k: '$Z$ suit la loi $\\mathcal{N}(0,1)$, de fonction de répartition $\\Phi$. Exprimer avec $\\Phi$ en des points positifs, ou donner la valeur approchée demandée.', make() {
    if (ri(0, 2) === 0) {
      // numerical: a value of Φ is given
      const [h, shown, r] = pick(TABLE), z = fr(h, 100), zs = dec(z), given = `On donne $\\Phi(${zs})\\approx ${shown}$ : `, t = ri(0, 4), F = `\\Phi(${zs})`, V = rpy(r);
      const one = dec(rsub(ONE, r)), two = dec(rsub(rmul(R(2), r), ONE)), twoc = dec(rmul(R(2), rsub(ONE, r))), halfc = dec(rsub(r, [1, 2]));
      const C = (num, lo, hi) => txt(`[c44_approx(ANS, tex)-(${num}), abs(c44_approx(ANS, tex)-c44_PN(0,1,${lo},${hi}))<Rational(3,1000)]`), zp = rpy(z);
      if (t === 0) return { q: `${given}$P(Z>${zs})$`, a: `$P(Z>${zs})=1-${F}\\approx ${one}$`, h: 'passer au contraire : $P(Z>a)=1-\\Phi(a)$', chk: C(`1-${V}`, zp, 'oo') };
      if (t === 1) return { q: `${given}$P(|Z|\\leqslant ${zs})$`, a: `$P(|Z|\\leqslant ${zs})=2${F}-1\\approx ${two}$`, h: '$P(|Z|\\leqslant a)=\\Phi(a)-\\Phi(-a)=2\\Phi(a)-1$', chk: C(`2*${V}-1`, `-${zp}`, zp) };
      if (t === 2) return { q: `${given}$P(|Z|>${zs})$`, a: `$P(|Z|>${zs})=2(1-${F})\\approx ${twoc}$`, h: 'deux queues symétriques : $P(|Z|>a)=2(1-\\Phi(a))$', chk: txt(`[c44_approx(ANS, tex)-2*(1-${V}), abs(c44_approx(ANS, tex)-2*c44_PN(0,1,${zp},oo))<Rational(3,1000)]`) };
      if (t === 3) return { q: `${given}$P(Z\\leqslant -${zs})$`, a: `$P(Z\\leqslant -${zs})=1-${F}\\approx ${one}$`, h: 'par symétrie : $\\Phi(-a)=1-\\Phi(a)$', chk: C(`1-${V}`, '-oo', `-${zp}`) };
      return { q: `${given}$P(0\\leqslant Z\\leqslant ${zs})$`, a: `$P(0\\leqslant Z\\leqslant ${zs})=${F}-\\Phi(0)\\approx ${halfc}$`, h: '$P(0\\leqslant Z\\leqslant a)=\\Phi(a)-\\Phi(0)$ et $\\Phi(0)=\\frac{1}{2}$', chk: C(`${V}-Rational(1,2)`, '0', zp) };
    }
    const k = ri(1, 6), z = fr(k, 2), zs = dec(z), F = Phi(z), zp = rpy(z), t = ri(0, 7), C = (lo, hi) => txt(`c44_phi(ANS, tex)-c44_PN(0,1,${lo},${hi})`);
    if (t === 0) return { q: `$P(Z>${zs})$`, a: eqs(`P(Z>${zs})`, `1-${F}`), h: 'passer au contraire', chk: C(zp, 'oo') };
    if (t === 1) return { q: `$P(Z\\leqslant -${zs})$`, a: eqs(`P(Z\\leqslant -${zs})`, `P(Z\\geqslant ${zs})`, `1-${F}`), h: 'par symétrie de la densité : $\\Phi(-a)=1-\\Phi(a)$', chk: C('-oo', `-${zp}`) };
    if (t === 2) return { q: `$P(Z>-${zs})$`, a: eqs(`P(Z>-${zs})`, `P(Z<${zs})`, F), h: 'par symétrie de la densité : $P(Z>-a)=P(Z<a)$', chk: C(`-${zp}`, 'oo') };
    if (t === 3) return { q: `$P(|Z|\\leqslant ${zs})$`, a: eqs(`P(|Z|\\leqslant ${zs})`, `${F}-\\Phi(-${zs})`, `2${F}-1`), h: '$|Z|\\leqslant a$ équivaut à $-a\\leqslant Z\\leqslant a$, et $\\Phi(-a)=1-\\Phi(a)$', chk: C(`-${zp}`, zp) };
    if (t === 4) return { q: `$P(|Z|>${zs})$`, a: eqs(`P(|Z|>${zs})`, `2P(Z>${zs})`, `2(1-${F})`), h: 'deux queues symétriques', chk: txt(`c44_phi(ANS, tex)-2*c44_PN(0,1,${zp},oo)`) };
    if (t === 5) {
      const k2 = until(() => ri(1, 6), j => j !== k), w = fr(k2, 2);
      return { q: `$P(-${zs}\\leqslant Z\\leqslant ${dec(w)})$`, a: eqs(`P(-${zs}\\leqslant Z\\leqslant ${dec(w)})`, `${Phi(w)}-\\Phi(-${zs})`, `${Phi(w)}+${F}-1`), h: '$P(a\\leqslant Z\\leqslant b)=\\Phi(b)-\\Phi(a)$, puis $\\Phi(-a)=1-\\Phi(a)$', chk: C(`-${zp}`, rpy(w)) };
    }
    if (t === 6) return ri(0, 1) ? { q: '$\\Phi(0)$', a: '$\\Phi(0)=\\frac{1}{2}$ : la densité est paire', h: 'la densité de $\\mathcal{N}(0,1)$ est paire', chk: C('-oo', '0') }
      : { q: `$\\Phi(${zs})+\\Phi(-${zs})$`, a: eqs(`\\Phi(${zs})+\\Phi(-${zs})`, `${F}+1-${F}`, '1'), h: '$\\Phi(-a)=1-\\Phi(a)$', chk: txt(`c44_phi(ANS, tex)-(c44_PN(0,1,-oo,${zp})+c44_PN(0,1,-oo,-${zp}))`) };
    return { q: `$P(0\\leqslant Z\\leqslant ${zs})$`, a: eqs(`P(0\\leqslant Z\\leqslant ${zs})`, `${F}-\\Phi(0)`, `${F}-\\frac{1}{2}`), h: '$\\Phi(0)=\\frac{1}{2}$', chk: C('0', zp) };
  } },
  { id: '44.G3', c: 44, l: 1, t: 'Transformation affine d’une loi normale', k: `${VARK} Donner la loi ou la valeur demandée.`, make() {
    const { mu, s, v, law } = normal(), head = `$${follows('X', law)}$ : `, t = pick(['law', 'law', 'law', 'sd', 'std', 'neg', 'EV']);
    const a = pick([2, 3, 4, -1, -2, -3, [1, 2], [-1, 2]]), b = ri(-6, 6), ar = Array.isArray(a) ? a : [a, 1];
    const aX = `${ar[1] === 1 ? (ar[0] === -1 ? '-' : ar[0]) : `${ar[0] < 0 ? '-' : ''}\\frac{1}{2}`}X`, Y = `${aX}${plus(b)}`, m = radd(rmul(ar, R(mu)), R(b)), vy = rmul(rmul(ar, ar), R(v)), sdy = rmul([Math.abs(ar[0]), ar[1]], R(s));
    const af = ar[1] === 1 ? sg(ar[0]) : `\\left(${fl(ar)}\\right)`, terms = `[(${rpy(ar)},${mu},${v})]`;
    if (t === 'std') return { q: `${head}loi de $Y=${red(mu, s)}$`, a: `$${follows('Y', LAW.N(0, 1))}$ : $Y$ est la variable centrée réduite associée à $X$`, h: `retrancher la moyenne, puis diviser par l’écart type $\\sigma=${s}$`, chk: txt(`c44_sameN(ANS, tex, [(Rational(1,${s}),${mu},${v})], Rational(${-mu},${s}))`) };
    if (t === 'neg') return { q: `${head}loi de $Y=-X$`, a: `$${follows('Y', LAW.N(-mu, v))}$ : la moyenne change de signe, la variance est inchangée`, h: '$E(-X)=-E(X)$ et $V(-X)=(-1)^2V(X)$', chk: txt(`c44_sameN(ANS, tex, [(-1,${mu},${v})])`) };
    if (t === 'sd') return { q: `${head}écart type de $Y=${Y}$`, a: eqs('\\sigma(Y)', `|${fl(ar)}|\\,\\sigma(X)`, `${fl([Math.abs(ar[0]), ar[1]])}\\times ${s}`, fl(sdy)), h: `$\\sigma(aX+b)=|a|\\,\\sigma(X)$, et ici $\\sigma(X)=${s}$ : le second paramètre est la variance`, chk: val(`ANS**2-c44_comb(${terms},${b})[1], ANS>0`) };
    if (t === 'EV') {
      return ri(0, 1) ? { q: `${head}$E(${Y})$`, a: eqs(`E(${Y})`, `${af}\\times ${sg(mu)}${plus(b)}`, fl(m)), h: 'linéarité : $E(aX+b)=aE(X)+b$', chk: val(`ANS-c44_comb(${terms},${b})[0]`) }
        : { q: `${head}$V(${Y})$`, a: eqs(`V(${Y})`, `${af}^{2}\\times ${v}`, fl(vy)), h: '$V(aX+b)=a^2V(X)$ : la constante ne compte pas', chk: val(`ANS-c44_comb(${terms},${b})[1]`) };
    }
    return { q: `${head}loi de $Y=${Y}$`, a: `$${follows('Y', LAW.N(fl(m), fl(vy)))}$ : $E(Y)=${af}\\times ${sg(mu)}${plus(b)}=${fl(m)}$ et $V(Y)=${af}^{2}\\times ${v}=${fl(vy)}$`,
      h: 'une fonction affine d’une variable normale est normale : $E(aX+b)=aE(X)+b$ et $V(aX+b)=a^2V(X)$', chk: txt(`c44_sameN(ANS, tex, ${terms}, ${b})`) };
  } },
  { id: '44.G4', c: 44, l: 2, t: 'Sommes de lois normales indépendantes', k: `${VARK} Donner la loi ou la valeur demandée.`, make() {
    const t = pick(['sum', 'diff', 'diff', 'comb', 'comb', 'mean', 'mean', 'sn', 'sdm', 'cmp']);
    if (t === 'mean' || t === 'sn' || t === 'sdm') {
      const mu = ri(-5, 10), [v, n] = pick([[4, 4], [4, 16], [9, 9], [16, 4], [16, 16], [25, 25], [1, 4], [1, 9], [4, 100], [9, 36], [100, 25], [36, 4], [25, 100], [1, 100]]), s = Math.round(Math.sqrt(v));
      const head = `$X_1,\\dots,X_{${n}}$ sont indépendantes, de même loi $${LAW.N(mu, v)}$ : `, terms = `[(Rational(1,${n}),${mu},${v})]*${n}`;
      if (t === 'sn') return { q: `${head}loi de $S=X_1+\\dots+X_{${n}}$`, a: `$${follows('S', LAW.N(n * mu, n * v))}$ : $E(S)=${n}\\times ${sg(mu)}$ et $V(S)=${n}\\times ${v}$`, h: 'une somme de variables normales indépendantes est normale : les espérances s’ajoutent, les variances aussi', chk: txt(`c44_sameN(ANS, tex, [(1,${mu},${v})]*${n})`) };
      if (t === 'sdm') return { q: `${head}écart type de la moyenne $\\overline{X}=\\frac{1}{${n}}(X_1+\\dots+X_{${n}})$`, a: eqs('\\sigma(\\overline{X})', '\\frac{\\sigma}{\\sqrt{n}}', `\\frac{${s}}{${Math.round(Math.sqrt(n))}}`, fl(fr(s, Math.round(Math.sqrt(n))))), h: '$V(\\overline{X})=\\frac{\\sigma^2}{n}$, donc $\\sigma(\\overline{X})=\\frac{\\sigma}{\\sqrt{n}}$', chk: val(`ANS**2-c44_comb(${terms})[1], ANS>0`) };
      return { q: `${head}loi de la moyenne $\\overline{X}=\\frac{1}{${n}}(X_1+\\dots+X_{${n}})$`, a: `$${follows('\\overline{X}', LAW.N(mu, fl(fr(v, n))))}$ : même espérance, variance divisée par $n=${n}$`, h: '$E(\\overline{X})=\\mu$ et $V(\\overline{X})=\\frac{\\sigma^2}{n}$ ; la moyenne de variables normales indépendantes est normale', chk: txt(`c44_sameN(ANS, tex, ${terms})`) };
    }
    const m1 = ri(-5, 9), m2 = ri(-5, 9), intro = (v1, v2) => `$X$ et $Y$ sont indépendantes, $${follows('X', LAW.N(m1, v1))}$ et $${follows('Y', LAW.N(m2, v2))}$ : `;
    if (t === 'cmp') {
      // P(X > Y): the difference is normal; variances chosen so that their sum is a square
      const [v1, v2, s] = pick([[9, 16, 5], [16, 9, 5], [5, 4, 3], [3, 1, 2], [1, 3, 2], [2, 2, 2], [8, 1, 3], [7, 9, 4], [12, 4, 4], [10, 6, 4], [20, 5, 5]]);
      const d = until(() => ri(-8, 8), d => d !== 0 && dec(fr(d, s)) !== null), M2 = m1 - d, z = fr(Math.abs(d), s);
      const q = `$X$ et $Y$ sont indépendantes, $${follows('X', LAW.N(m1, v1))}$ et $${follows('Y', LAW.N(M2, v2))}$ : $P(X>Y)$ à l’aide de $\\Phi$`;
      return { q, a: `${eqs('P(X>Y)', 'P(X-Y>0)', `P\\left(${red(d, s, 'D')}>${dec(fr(-d, s))}\\right)`, d > 0 ? Phi(z) : `1-${Phi(z)}`)}, où $${follows('D=X-Y', LAW.N(d, v1 + v2))}$`,
        h: '$X-Y$ suit une loi normale : les espérances se retranchent, les variances s’ajoutent ; puis centrer et réduire', chk: txt(`c44_phi(ANS, tex)-c44_PN(${d},${v1 + v2},0,oo)`) };
    }
    const v1 = pick([1, 2, 3, 4, 5, 9]), v2 = pick([1, 2, 3, 4, 7, 16]);
    if (t === 'sum') return { q: `${intro(v1, v2)}loi de $X+Y$`, a: `$${follows('X+Y', LAW.N(m1 + m2, v1 + v2))}$ : les espérances s’ajoutent, les variances aussi`, h: 'une somme de variables normales indépendantes est normale ; ajouter les espérances et les variances', chk: txt(`c44_sameN(ANS, tex, [(1,${m1},${v1}),(1,${m2},${v2})])`) };
    if (t === 'diff') return { q: `${intro(v1, v2)}loi de $X-Y$`, a: `$${follows('X-Y', LAW.N(m1 - m2, v1 + v2))}$ : les espérances se retranchent, mais les variances s’ajoutent`, h: '$V(X-Y)=V(X)+V(Y)$ pour des variables indépendantes : les variances s’ajoutent toujours', chk: txt(`c44_sameN(ANS, tex, [(1,${m1},${v1}),(-1,${m2},${v2})])`) };
    const a = pick([2, 3, -2, 1]), b = until(() => pick([2, 3, -1, -2, -3]), b => a !== 1 || b !== -1), W = `${a === 1 ? '' : a}X${b === -1 ? '-' : b > 0 ? `+${b}` : b}Y`;
    return { q: `${intro(v1, v2)}loi de $${W}$`, a: `$${follows(W, LAW.N(a * m1 + b * m2, a * a * v1 + b * b * v2))}$ : $E=${a === 1 ? '' : `${a}\\times `}${sg(m1)}${b > 0 ? '+' : '-'}${Math.abs(b) === 1 ? '' : `${Math.abs(b)}\\times `}${sg(m2)}$ et $V=${a === 1 ? '' : `${a * a}\\times `}${v1}+${b * b === 1 ? '' : `${b * b}\\times `}${v2}$`,
      h: '$E(aX+bY)=aE(X)+bE(Y)$ et, par indépendance, $V(aX+bY)=a^2V(X)+b^2V(Y)$', chk: txt(`c44_sameN(ANS, tex, [(${a},${m1},${v1}),(${b},${m2},${v2})])`) };
  } },
  { id: '44.G5', c: 44, l: 1, t: 'Moments d’une loi normale', k: `${VARK} Calculer.`, make() {
    const { mu, s, v, law } = until(() => normal([1, 2, 2, 3, 3, 4]), N => N.mu !== 0), head = `$${follows('X', law)}$ : `, t = pick(['m2', 'm2', 'm2', 'cen', 'shift', 'shift', 'fall', 'fall', 'lin', 'lin', 'odd', 'z4']), E = g => `c44_EN(${mu},${v},lambda x: ${g})`;
    if (t === 'm2') return { q: `${head}$E(X^2)$`, a: eqs('E(X^2)', 'V(X)+E(X)^2', `${v}+${sg(mu)}^2`, v + mu * mu), h: 'formule de König-Huygens à l’envers : $E(X^2)=V(X)+E(X)^2$', chk: val(`ANS-${E('x**2')}`) };
    if (t === 'cen') return { q: `${head}$E\\left((X${plus(-mu)})^2\\right)$`, a: `${eqs(`E\\left((X${plus(-mu)})^2\\right)`, 'V(X)', v)} : c’est la définition de la variance, car $E(X)=${mu}$`, h: 'reconnaître $E\\left((X-E(X))^2\\right)$', chk: val(`ANS-${E(`(x-(${mu}))**2`)}`) };
    if (t === 'shift') {
      const c = until(() => ri(-4, 8), c => c !== mu && c !== 0), W = `E\\left((X${plus(-c)})^2\\right)`;
      return { q: `${head}$${W}$`, a: eqs(W, `V(X)+\\left(E(X)${plus(-c)}\\right)^2`, `${v}+${sg(mu - c)}^2`, v + (mu - c) ** 2), h: `poser $Y=X${plus(-c)}$ : $E(Y^2)=V(Y)+E(Y)^2$, avec $V(Y)=V(X)$`, chk: val(`ANS-${E(`(x-(${c}))**2`)}`) };
    }
    if (t === 'fall') return { q: `${head}$E(X(X-1))$`, a: eqs('E(X(X-1))', 'E(X^2)-E(X)', `${v + mu * mu}-${sg(mu)}`, v + mu * mu - mu), h: 'développer : $E(X^2)-E(X)$, avec $E(X^2)=V(X)+E(X)^2$', chk: val(`ANS-${E('x*(x-1)')}`) };
    if (t === 'lin') {
      const a = pick([2, 3, -1, -2]), b = ri(-5, 5), W = `E(${a === -1 ? '-' : a}X^2${plus(b)})`;
      return { q: `${head}$${W}$`, a: eqs(W, `${a === -1 ? '-' : a}E(X^2)${plus(b)}`, `${a === -1 ? '-' : `${a}\\times `}${v + mu * mu}${plus(b)}`, a * (v + mu * mu) + b), h: 'linéarité, puis $E(X^2)=V(X)+E(X)^2$', chk: val(`ANS-${E(`${a}*x**2+(${b})`)}`) };
    }
    if (t === 'odd') return { q: `${head}$E\\left((X${plus(-mu)})^3\\right)$`, a: `$E\\left((X${plus(-mu)})^3\\right)=0$ : la densité est symétrique par rapport à $${mu}$, et le cube est impair`, h: 'la densité est symétrique par rapport à la moyenne : les moments centrés d’ordre impair sont nuls', chk: val(`ANS-${E(`(x-(${mu}))**3`)}`) };
    // the fourth moment: 3 for the reduced law (integration by parts), then scaling
    const sd = pick([1, 1, 2, 3]);
    if (sd === 1) return { q: `$${follows('Z', LAW.N(0, 1))}$ : $E(Z^4)$`, a: `${eqs('E(Z^4)', '3E(Z^2)', '3')} (intégration par parties)`, h: `intégrer par parties $${ALL}z^3\\times z\\,e^{-z^2/2}\\,\\dd z$ : on obtient $E(Z^4)=3E(Z^2)$`, chk: val('ANS-c44_EN(0,1,lambda x: x**4)') };
    return { q: `$${follows('X', LAW.N(0, sd * sd))}$ : $E(X^4)$, sachant que $E(Z^4)=3$ si $${follows('Z', LAW.N(0, 1))}$`, a: `${eqs('E(X^4)', `${sd}^4E(Z^4)`, `${sd ** 4}\\times 3`, 3 * sd ** 4)}, car $X=${sd}Z$ avec $${follows('Z', LAW.N(0, 1))}$`, h: `écrire $X=\\sigma Z$ avec $\\sigma=${sd}$ : le second paramètre est la variance`, chk: val(`ANS-c44_EN(0,${sd * sd},lambda x: x**4)`) };
  } },
  { id: '44.G6', c: 44, l: 1, t: 'Fonction $\\Gamma$', make() {
    const t = pick(['int', 'int', 'ratio', 'ratio', 'half', 'half', 'val', 'mix']);
    if (t === 'val') { const n = ri(2, 7); return { q: `$\\Gamma(${n})$`, a: eqs(`\\Gamma(${n})`, `${n - 1}!`, fact(n - 1)), h: '$\\Gamma(n+1)=n!$ : attention au décalage', chk: val(`ANS-gamma(${n})`) }; }
    if (t === 'int') {
      const n = ri(2, 6), W = `\\int_0^{${INF}}t^{${n}}e^{-t}\\,\\dd t`;
      return { q: `$${W}$`, a: eqs(W, `\\Gamma(${n + 1})`, `${n}!`, fact(n)), h: '$\\Gamma(\\nu)=\\int_0^{+\\infty}t^{\\nu-1}e^{-t}\\,\\dd t$ : ici $\\nu-1$ est l’exposant de $t$', chk: val(`ANS-integrate(t**${n}*exp(-t),(t,0,oo))`) };
    }
    if (t === 'ratio') {
      const n = ri(2, 9), k = ri(1, 3), W = `\\frac{\\Gamma(${n + k})}{\\Gamma(${n})}`, F = Array.from({ length: k }, (_, i) => n + k - 1 - i);
      return { q: `$${W}$`, a: eqs(W, F.join('\\times '), F.reduce((p, c) => p * c, 1)), h: '$\\Gamma(\\nu+1)=\\nu\\,\\Gamma(\\nu)$, appliqué autant de fois qu’il faut', chk: val(`ANS-gamma(${n + k})/gamma(${n})`) };
    }
    if (t === 'half') {
      // only the functional equation is needed: the unknown value Γ(1/2) cancels
      const j = ri(0, 2), k = ri(1, 2), lo = fr(2 * j + 1, 2), hi = radd(lo, R(k)), W = `\\frac{\\Gamma\\left(${fl(hi)}\\right)}{\\Gamma\\left(${fl(lo)}\\right)}`;
      const F = Array.from({ length: k }, (_, i) => rsub(hi, R(i + 1)));
      return { q: `$${W}$`, a: eqs(W, F.map(fl).join('\\times '), fl(F.reduce(rmul, ONE))), h: '$\\Gamma(\\nu+1)=\\nu\\,\\Gamma(\\nu)$ : descendre de $1$ en $1$ jusqu’à simplifier', chk: val(`ANS-gamma(${rpy(hi)})/gamma(${rpy(lo)})`) };
    }
    const n = ri(3, 7), W = `\\frac{\\Gamma(${n + 1})}{${n}\\,\\Gamma(${n - 1})}`;
    return { q: `$${W}$`, a: eqs(W, `\\frac{${n}\\times ${n - 1}\\,\\Gamma(${n - 1})}{${n}\\,\\Gamma(${n - 1})}`, n - 1), h: '$\\Gamma(n+1)=n\\,\\Gamma(n)=n(n-1)\\,\\Gamma(n-1)$', chk: val(`ANS-gamma(${n + 1})/(${n}*gamma(${n - 1}))`) };
  } },
  { id: '44.G7', c: 44, l: 1, t: 'Loi gamma', make() {
    const t = pick(['E', 'V', 'm2', 'sum', 'sum', 'exp', 'exp', 'cst', 'rec', 'inv']), nu = pick([[2, 1], [3, 1], [4, 1], [5, 1], [6, 1], [1, 2], [3, 2], [5, 2]]), head = `$${follows('X', LAW.gam(fl(nu)))}$ : `, G = rpy(nu);
    if (t === 'E') return { q: `${head}$E(X)$`, a: eqs('E(X)', '\\nu', fl(nu)), h: 'l’espérance d’une loi $\\gamma(\\nu)$ est son paramètre', chk: val(`ANS-c44_Eg(${G})`) };
    if (t === 'V') return { q: `${head}$V(X)$`, a: eqs('V(X)', '\\nu', fl(nu)), h: 'pour une loi $\\gamma(\\nu)$, l’espérance et la variance valent toutes deux $\\nu$', chk: val(`ANS-(c44_Eg(${G},lambda u: u**2)-c44_Eg(${G})**2)`) };
    if (t === 'm2') return { q: `${head}$E(X^2)$`, a: eqs('E(X^2)', 'V(X)+E(X)^2', `${fl(nu)}+${nu[1] === 1 ? `${nu[0]}^2` : `\\left(${fl(nu)}\\right)^2`}`, fl(radd(nu, rmul(nu, nu)))), h: '$E(X^2)=V(X)+E(X)^2=\\nu+\\nu^2$', chk: val(`ANS-c44_Eg(${G},lambda u: u**2)`) };
    if (t === 'sum') {
      const mu = pick([[1, 1], [2, 1], [3, 1], [1, 2], [3, 2]]), s = radd(nu, mu);
      return { q: `$X$ et $Y$ sont indépendantes, $${follows('X', LAW.gam(fl(nu)))}$ et $${follows('Y', LAW.gam(fl(mu)))}$ : loi de $X+Y$`, a: `$${follows('X+Y', LAW.gam(fl(s)))}$ : les paramètres s’ajoutent`, h: 'stabilité : la somme de deux variables indépendantes de lois $\\gamma(\\nu_1)$ et $\\gamma(\\nu_2)$ suit la loi $\\gamma(\\nu_1+\\nu_2)$', chk: txt(`c44_readG(ANS, tex)-(c44_Eg(${G})+c44_Eg(${rpy(mu)}))`) };
    }
    if (t === 'exp') {
      const n = ri(2, 9), head2 = `$X_1,\\dots,X_{${n}}$ sont indépendantes, de même loi $${LAW.E(1)}$, et $S=X_1+\\dots+X_{${n}}$ : `;
      if (ri(0, 1)) return { q: `${head2}loi de $S$`, a: `$${follows('S', LAW.gam(n))}$ : $${LAW.E(1)}$ est la loi $\\gamma(1)$, et les paramètres s’ajoutent`, h: 'la loi $\\mathcal{E}(1)$ est la loi $\\gamma(1)$ ; les paramètres s’ajoutent pour une somme de variables indépendantes', chk: txt(`c44_readG(ANS, tex)-${n}*c44_Eg(1)`) };
      return { q: `${head2}$V(S)$`, a: `${eqs('V(S)', n)} : $S$ suit la loi $\\gamma(${n})$, de variance $${n}$`, h: 'la somme suit la loi $\\gamma(n)$ ; ou bien ajouter $n$ variances égales à $1$', chk: val(`ANS-${n}*(c44_Eg(1,lambda u: u**2)-c44_Eg(1)**2)`) };
    }
    if (t === 'cst') {
      const n = ri(2, 5);
      return { q: `$f(t)=c\\,t^{${n}}e^{-t}$ sur $\\R_+$, nulle ailleurs, est une densité : constante $c$`, a: `$c=\\frac{1}{\\Gamma(${n + 1})}=\\frac{1}{${n}!}=${fl(fr(1, fact(n)))}$ : on reconnaît la densité de la loi $\\gamma(${n + 1})$`, h: `$\\int_0^{+\\infty}t^{${n}}e^{-t}\\,\\dd t=\\Gamma(${n + 1})$`, chk: val(`ANS*integrate(t**${n}*exp(-t),(t,0,oo))-1`) };
    }
    if (t === 'rec') {
      const n = ri(1, 4), c = fr(1, fact(n)), f = `${c[1] === 1 ? '' : fl(c)}${n === 1 ? 't' : `t^{${n}}`}e^{-t}`;
      return { q: `$X$ a pour densité $f(t)=${f}$ sur $\\R_+$ (nulle ailleurs) : loi de $X$`, a: `$${follows('X', LAW.gam(n + 1))}$ : la densité de $\\gamma(\\nu)$ est $\\frac{1}{\\Gamma(\\nu)}t^{\\nu-1}e^{-t}$, avec ici $\\nu-1=${n}$`, h: 'la densité de $\\gamma(\\nu)$ est $\\frac{1}{\\Gamma(\\nu)}t^{\\nu-1}e^{-t}$ sur $\\R_+^*$ : lire $\\nu-1$ sur l’exposant', chk: txt(`c44_densG(c44_readG(ANS, tex), ${rpy(c)}*t**${n}*exp(-t))`) };
    }
    const m = pick([[2, 1], [3, 1], [4, 1], [5, 1], [3, 2], [5, 2]]), W = 'E\\left(\\frac{1}{X}\\right)';
    return { q: `$${follows('X', LAW.gam(fl(m)))}$ : $${W}$`, a: eqs(W, `\\frac{\\Gamma(\\nu-1)}{\\Gamma(\\nu)}`, '\\frac{1}{\\nu-1}', fl(rdiv(ONE, rsub(m, ONE)))), h: 'théorème de transfert : $\\frac{1}{\\Gamma(\\nu)}\\int_0^{+\\infty}t^{\\nu-2}e^{-t}\\,\\dd t=\\frac{\\Gamma(\\nu-1)}{\\Gamma(\\nu)}$, puis $\\Gamma(\\nu)=(\\nu-1)\\Gamma(\\nu-1)$', chk: val(`ANS-c44_Eg(${rpy(m)},lambda u: 1/u)`) };
  } },
  { id: '44.G8', c: 44, l: 2, t: 'Intégrale de Gauss', make() {
    const t = pick(['all', 'all', 'shift', 'half', 'x2', 'x2', 'x', 'aff']), G = pick(t === 'x2' ? GAUSS.slice(0, 3) : GAUSS), V = rpy(G.v), why = ` : $\\frac{1}{\\sigma\\sqrt{2\\pi}}e^{-x^2/(2\\sigma^2)}$ est une densité, ici avec $\\sigma=${G.sd}$`;
    const I = (g, lo = '-oo') => `integrate(${g}*exp(-x**2/(2*${V})),(x,${lo},oo))`;
    if (t === 'all') { const W = `${ALL}${expo(G)}\\,\\dd x`; return { q: `$${W}$`, a: `${eqs(W, '\\sigma\\sqrt{2\\pi}', G.root)}${why}`, h: 'faire apparaître la densité d’une loi $\\mathcal{N}(0,\\sigma^2)$, d’intégrale $1$ : lire $2\\sigma^2$ au dénominateur de l’exposant', chk: val(`ANS-${I('1')}`) }; }
    if (t === 'shift') {
      const m = until(() => ri(-5, 5), m => m !== 0), u = `(x${plus(-m)})^2`, W = `${ALL}${expo(G, u)}\\,\\dd x`;
      return { q: `$${W}$`, a: `${eqs(W, '\\sigma\\sqrt{2\\pi}', G.root)} : densité de la loi $\\mathcal{N}(${m},\\sigma^2)$ avec $\\sigma=${G.sd}$ ; le décalage ne change rien`, h: 'faire apparaître la densité d’une loi $\\mathcal{N}(m,\\sigma^2)$ : l’intégrale ne dépend pas de $m$', chk: val(`ANS-integrate(exp(-(x-(${m}))**2/(2*${V})),(x,-oo,oo))`) };
    }
    if (t === 'half') {
      const G1 = pick(GAUSS.slice(0, 6)), W = `\\int_0^{${INF}}${expo(G1)}\\,\\dd x`, half = { '\\sqrt{2\\pi}': '\\frac{\\sqrt{2\\pi}}{2}', '2\\sqrt{2\\pi}': '\\sqrt{2\\pi}', '3\\sqrt{2\\pi}': '\\frac{3\\sqrt{2\\pi}}{2}', '2\\sqrt{\\pi}': '\\sqrt{\\pi}', '\\sqrt{\\pi}': '\\frac{\\sqrt{\\pi}}{2}', '4\\sqrt{\\pi}': '2\\sqrt{\\pi}' }[G1.root];
      return { q: `$${W}$`, a: `${eqs(W, `\\frac{1}{2}${ALL}${expo(G1)}\\,\\dd x`, half)} : la fonction est paire`, h: 'la fonction est paire : la moitié de l’intégrale sur $\\R$, qui vaut $\\sigma\\sqrt{2\\pi}$', chk: val(`ANS-integrate(exp(-x**2/(2*${rpy(G1.v)})),(x,0,oo))`) };
    }
    if (t === 'x2') {
      const W = `${ALL}x^2${expo(G)}\\,\\dd x`, s = G.v[0], res = { 1: '\\sqrt{2\\pi}', 4: '8\\sqrt{2\\pi}', 9: '27\\sqrt{2\\pi}' }[s];
      return { q: `$${W}$`, a: `${eqs(W, '\\sigma\\sqrt{2\\pi}\\times E(X^2)', `${G.root}\\times ${s}`, res)}, où $${follows('X', LAW.N(0, s))}$ et $E(X^2)=V(X)=${s}$`, h: 'c’est $\\sigma\\sqrt{2\\pi}\\,E(X^2)$ pour $X$ de loi $\\mathcal{N}(0,\\sigma^2)$, et $E(X^2)=\\sigma^2$', chk: val(`ANS-${I('x**2')}`) };
    }
    if (t === 'x') {
      if (ri(0, 1)) { const W = `${ALL}x\\,${expo(G)}\\,\\dd x`; return { q: `$${W}$`, a: `$${W}=0$ : la fonction est impaire (et l’intégrale converge)`, h: 'regarder la parité', chk: val(`ANS-${I('x')}`) }; }
      const W = `\\int_0^{${INF}}x\\,e^{-x^2/2}\\,\\dd x`;
      return { q: `$${W}$`, a: `${eqs(W, `\\left[-e^{-x^2/2}\\right]_0^{${INF}}`, '1')}`, h: '$x\\,e^{-x^2/2}$ est la dérivée de $-e^{-x^2/2}$', chk: val('ANS-integrate(x*exp(-x**2/2),(x,0,oo))') };
    }
    const a = pick([1, 2, 3, -1]), b = until(() => ri(-4, 5), b => b !== 0 && b !== 1), W = `${ALL}(${a === 1 ? '' : a === -1 ? '-' : a}x${plus(b)})\\,e^{-x^2/2}\\,\\dd x`;
    const cb = b === -1 ? '-' : String(b);
    return { q: `$${W}$`, a: `${eqs(W, `${cb}\\sqrt{2\\pi}`)} : le terme en $x$ est impair, il reste $${cb}${ALL}e^{-x^2/2}\\,\\dd x$`, h: `séparer : le terme en $x$ est impair, et $${ALL}e^{-x^2/2}\\,\\dd x=\\sqrt{2\\pi}$`, chk: val(`ANS-integrate((${a}*x+(${b}))*exp(-x**2/2),(x,-oo,oo))`) };
  } },
  { id: '44.G9', c: 44, l: 2, t: 'Quantiles et valeurs approchées', k: `${VARK} Utiliser la valeur de $\\Phi$ donnée.`, make() {
    const mu = ri(-5, 20), s = pick([2, 3, 4, 5, 10]), v = s * s, law = LAW.N(mu, v), [h, shown, r] = pick(TABLE.slice(1)), z = fr(h, 100), zs = dec(z), given = `On donne $\\Phi(${zs})\\approx ${shown}$. $${follows('X', law)}$ : `;
    const w = rmul(z, R(s)), t = pick(['up', 'up', 'down', 'abs', 'abs', 'pr', 'pr']), tol = 'Rational(3,1000)';
    if (t === 'up') { const xq = radd(R(mu), w); return { q: `${given}réel $x$ tel que $P(X\\leqslant x)\\approx ${shown}$`, a: eqs('x', `\\mu+${zs}\\,\\sigma`, `${mu}+${zs}\\times ${s}`, dec(xq)), h: `centrer et réduire : $P(X\\leqslant x)=\\Phi\\left(\\frac{x-\\mu}{\\sigma}\\right)$, donc $\\frac{x-\\mu}{\\sigma}=${zs}$ ; ici $\\sigma=${s}$`, chk: val(`ANS-(${mu}+${rpy(z)}*${s}), abs(c44_PN(${mu},${v},-oo,ANS)-${rpy(r)})<${tol}`) }; }
    if (t === 'down') { const xq = rsub(R(mu), w); return { q: `${given}réel $x$ tel que $P(X>x)\\approx ${shown}$`, a: eqs('x', `\\mu-${zs}\\,\\sigma`, `${mu}-${zs}\\times ${s}`, dec(xq)), h: `par symétrie, $P(X>\\mu-a)=P(X\\leqslant \\mu+a)$ : prendre $\\frac{x-\\mu}{\\sigma}=-${zs}$ ; ici $\\sigma=${s}$`, chk: val(`ANS-(${mu}-${rpy(z)}*${s}), abs(c44_PN(${mu},${v},ANS,oo)-${rpy(r)})<${tol}`) }; }
    if (t === 'abs') {
      const p = rsub(rmul(R(2), r), ONE), E = `P(|X${plus(-mu)}|\\leqslant a)`;
      return { q: `${given}réel $a>0$ tel que $${E}\\approx ${dec(p)}$`, a: `${eqs('a', `${zs}\\,\\sigma`, `${zs}\\times ${s}`, dec(w))} : $${E}=2\\Phi\\left(\\frac{a}{\\sigma}\\right)-1$, et $2\\times ${shown}-1=${dec(p)}$`, h: `$P(|X-\\mu|\\leqslant a)=2\\Phi\\left(\\frac{a}{\\sigma}\\right)-1$ : chercher $\\Phi\\left(\\frac{a}{\\sigma}\\right)\\approx ${shown}$`, chk: val(`ANS-${rpy(z)}*${s}, abs(c44_PN(${mu},${v},${mu}-ANS,${mu}+ANS)-${rpy(p)})<${tol}`) };
    }
    // a probability, the bound being mu ± z·sigma
    const up = ri(0, 1), b = up ? radd(R(mu), w) : rsub(R(mu), w), bs = dec(b), C = (num, lo, hi) => txt(`[c44_approx(ANS, tex)-(${num}), abs(c44_approx(ANS, tex)-c44_PN(${mu},${v},${lo},${hi}))<${tol}]`), Z = red(mu, s);
    if (up) return ri(0, 1) ? { q: `${given}$P(X\\leqslant ${bs})$`, a: `$P(X\\leqslant ${bs})=P\\left(${Z}\\leqslant ${zs}\\right)=\\Phi(${zs})\\approx ${shown}$`, h: `centrer et réduire avec $\\sigma=${s}$`, chk: C(rpy(r), '-oo', rpy(b)) }
      : { q: `${given}$P(X>${bs})$`, a: `$P(X>${bs})=P\\left(${Z}>${zs}\\right)=1-\\Phi(${zs})\\approx ${dec(rsub(ONE, r))}$`, h: `centrer et réduire avec $\\sigma=${s}$, puis passer au contraire`, chk: C(`1-${rpy(r)}`, rpy(b), 'oo') };
    return ri(0, 1) ? { q: `${given}$P(X\\leqslant ${bs})$`, a: `$P(X\\leqslant ${bs})=P\\left(${Z}\\leqslant -${zs}\\right)=1-\\Phi(${zs})\\approx ${dec(rsub(ONE, r))}$`, h: `centrer et réduire avec $\\sigma=${s}$, puis $\\Phi(-a)=1-\\Phi(a)$`, chk: C(`1-${rpy(r)}`, '-oo', rpy(b)) }
      : { q: `${given}$P(X>${bs})$`, a: `$P(X>${bs})=P\\left(${Z}>-${zs}\\right)=\\Phi(${zs})\\approx ${shown}$`, h: `centrer et réduire avec $\\sigma=${s}$, puis utiliser la symétrie`, chk: C(rpy(r), rpy(b), 'oo') };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
