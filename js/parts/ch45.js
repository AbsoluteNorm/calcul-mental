// Chapter 45 — Inégalités et théorèmes limites. Markov and Bienaymé-Tchebychev (MPSI and ECG1) and the weak law
// of large numbers (MP and ECG1) carry no flag. Flag (ECG): théorème limite central, normal and Poisson
// approximations, limit of B(n, λ/n). Flag (MP): Cauchy-Schwarz for expectations. No continuity correction and
// no validity threshold: the statement says which approximation to use.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where
// the laws are summed, the bounds compared with extremal laws and the normal density integrated numerically
// (helpers c45_* of tools/chk/ch45.py).
import { ri, pick, until } from '../gen.js';
import { rsub, rpy, dec, LAW, follows, fr, fl, radd, rmul, rdiv, sized } from './lib-proba.js';

const ONE = [1, 1], R = k => [k, 1];
const eqs = (...parts) => `$${parts.map(String).filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
const val = expr => ({ k: 'val', f: `lambda ANS: [${expr}]` });
const txt = expr => ({ k: 'txt', f: `lambda ANS: ${expr}` });
const fact = k => (k < 2 ? 1 : k * fact(k - 1));
const D = r => (dec(r) !== null ? dec(r) : fl(r));             // decimal writing when it is finite
const sg = x => (x < 0 ? `(${x})` : String(x));
const plus = b => (b === 0 ? '' : b > 0 ? `+${b}` : String(b));
const Phi = z => `\\Phi(${dec(z)})`;
const PB = (n, p) => `('B',${n},${rpy(p)})`, PG = p => `('G',${rpy(p)})`, PP = l => `('P',${rpy(l)})`, PU = (a, b) => `('U',${a},${b})`, PBer = p => `('Ber',${rpy(p)})`;
const sqr = e => (/^\d+$/.test(e) ? `${e}^2` : `\\left(${e}\\right)^2`);
const LE = '\\leqslant ', GE = '\\geqslant ';
// a law with a simple expectation and variance: [LaTeX, python, E, V, reminder, largest value]
const NAMED = [
  ...[[100, [1, 2]], [400, [1, 2]], [100, [1, 5]], [20, [1, 2]], [180, [1, 6]], [36, [1, 2]], [72, [1, 3]], [64, [1, 4]], [48, [1, 4]]].map(([n, p]) => {
    const m = rmul(R(n), p), v = rmul(m, rsub(ONE, p));
    return [LAW.B(n, fl(p)), PB(n, p), m, v, `$E(X)=np=${fl(m)}$ et $V(X)=np(1-p)=${fl(v)}$`, n];
  }),
  ...[1, 2, 4, 9, 16].map(l => [LAW.P(l), PP(R(l)), R(l), R(l), `$E(X)=V(X)=\\lambda=${l}$`, Infinity]),
  ...[5, 7, 11].map(n => [LAW.U(1, n), PU(1, n), fr(n + 1, 2), fr(n * n - 1, 12), `$E(X)=\\frac{n+1}{2}=${fl(fr(n + 1, 2))}$ et $V(X)=\\frac{n^2-1}{12}=${fl(fr(n * n - 1, 12))}$`, n]),
  ...[[1, 2], [1, 3], [1, 4], [1, 5]].map(p => { const m = rdiv(ONE, p), v = rdiv(rsub(ONE, p), rmul(p, p)); return [LAW.G(fl(p)), PG(p), m, v, `$E(X)=\\frac{1}{p}=${fl(m)}$ et $V(X)=\\frac{1-p}{p^2}=${fl(v)}$`, Infinity]; }),
];
// 45.G6: a sum to which the central limit theorem applies: intro, name, mean and standard deviation of the sum,
// python (mean, variance) computed from the law of one term
function clt() {
  const t = pick(['bin', 'bin', 'gen', 'gen', 'poi']);
  if (t === 'bin') {
    const [n, p, m, s] = pick([[100, [1, 2], 50, 5], [400, [1, 2], 200, 10], [100, [1, 5], 20, 4], [400, [1, 5], 80, 8], [100, [1, 10], 10, 3], [900, [1, 2], 450, 15], [225, [1, 5], 45, 6], [900, [1, 10], 90, 9], [64, [1, 2], 32, 4], [144, [1, 2], 72, 6], [400, [1, 10], 40, 6], [48, [1, 4], 12, 3], [192, [1, 4], 48, 6]]);
    return { whole: true, intro: `$${follows('S', LAW.B(n, fl(p)))}$`, m, s, py: `${n}*c45_E(${PBer(p)}),${n}*c45_V(${PBer(p)})`, why: `$E(S)=np=${m}$ et $V(S)=np(1-p)=${s * s}$` };
  }
  if (t === 'gen') {
    const n = pick([25, 36, 64, 100, 400]), mu = ri(1, 10), sd = pick([1, 2, 3, 5]), rn = Math.round(Math.sqrt(n));
    return { intro: `$X_1,\\dots,X_{${n}}$ sont indépendantes, de même loi, d’espérance $${mu}$ et d’écart type $${sd}$, et $S=X_1+\\dots+X_{${n}}$`, m: n * mu, s: sd * rn, py: `${n}*${mu},${n}*${sd * sd}`, why: `$E(S)=${n}\\times ${mu}=${n * mu}$ et $\\sigma(S)=${sd === 1 ? '' : sd}\\sqrt{${n}}=${sd * rn}$` };
  }
  const [l, n] = pick([[1, 100], [4, 25], [1, 36], [4, 100], [1, 64], [2, 50], [4, 9], [1, 400], [9, 4], [9, 100]]), s = Math.round(Math.sqrt(l * n));
  return { whole: true, intro: `$X_1,\\dots,X_{${n}}$ sont indépendantes, de même loi $${LAW.P(l)}$, et $S=X_1+\\dots+X_{${n}}$`, m: l * n, s, py: `${n}*c45_E(${PP(R(l))}),${n}*c45_V(${PP(R(l))})`, why: `$E(S)=V(S)=${n}\\times ${l}=${l * n}$` };
}

export const FAMILIES = [
  { id: '45.G1', c: 45, l: 1, t: 'Inégalité de Markov', k: 'Donner la borne fournie par l’inégalité de Markov.', make() {
    const lower = ri(0, 3) === 0;
    if (ri(0, 2)) {
      // E(X) given
      const m = pick([1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 50]), a = until(() => m * pick([2, 3, 4, 5, 10]) / pick([1, 1, 2]), a => Number.isInteger(a) && a > m), b = fr(m, a);
      const head = `$X$ est positive et $E(X)=${m}$ : `, E = `P(X${GE}${a})`;
      if (lower) return { q: `${head}minorant de $P(X<${a})$`, a: eqs(`P(X<${a})`, `1-${E}${GE}1-\\frac{${m}}{${a}}`, fl(rsub(ONE, b))), h: `passer au contraire, puis $P(X${GE}a)${LE}\\frac{E(X)}{a}$`, chk: val(`ANS-(1-c45_markov_ext(${m},${a}))`) };
      return { q: `${head}majorant de $${E}$`, a: eqs(`${E}${LE}\\frac{E(X)}{${a}}`, `\\frac{${m}}{${a}}`, fl(b)), h: `pour $X$ positive et $a>0$ : $P(X${GE}a)${LE}\\frac{E(X)}{a}$`, chk: val(`ANS-c45_markov_ext(${m},${a})`) };
    }
    // a named positive law: the expectation must be recalled
    const [law, py, m, , , top] = pick(NAMED.filter(L => L[2][1] === 1 && L[5] >= 2 * L[2][0])), a = until(() => m[0] * pick([2, 2, 3, 4, 5, 10]) / pick([1, 1, 2]), a => Number.isInteger(a) && a > m[0] && a < top), b = fr(m[0], a), E = `P(X${GE}${a})`;
    return { q: `$${follows('X', law)}$ : majorant de $${E}$`, a: `${eqs(`${E}${LE}\\frac{E(X)}{${a}}`, `\\frac{${m[0]}}{${a}}`, fl(b))}, car $E(X)=${m[0]}$`, h: `$X$ est positive : $P(X${GE}a)${LE}\\frac{E(X)}{a}$ ; retrouver d’abord $E(X)$`,
      chk: val(`ANS-c45_E(${py})/${a}, c45_P(${py},lambda k: k>=${a})<=ANS`) };
  } },
  { id: '45.G2', c: 45, l: 1, t: 'Inégalité de Bienaymé-Tchebychev', k: 'Donner la borne fournie par l’inégalité de Bienaymé-Tchebychev.', make() {
    const m = ri(-5, 60), t = pick(['up', 'up', 'low', 'ivl', 'ivl', 'sd']), X = `|X${plus(-m)}|`;
    if (t === 'sd') {
      const s = pick([2, 3, 4, 5, 10]), k = pick([2, 3, 4, 5]), e = k * s, E = `P(${X}${GE}${e})`;
      return { q: `$E(X)=${m}$ et $\\sigma(X)=${s}$ : majorant de $${E}$`, a: eqs(`${E}${LE}\\frac{\\sigma(X)^2}{${e}^2}`, `\\frac{${s * s}}{${e * e}}`, fl(fr(1, k * k))), h: `$P(|X-E(X)|${GE}\\varepsilon)${LE}\\frac{V(X)}{\\varepsilon^2}$, avec $V(X)=\\sigma(X)^2$`, chk: val(`ANS-c45_bt_ext(${m},${s * s},${e})`) };
    }
    const [v, e] = until(() => [pick([1, 2, 3, 4, 5, 8, 9, 10, 16, 25]), pick([2, 3, 4, 5, 6, 8, 10, 20])], ([v, e]) => v < e * e && fr(v, e * e)[1] <= 50), b = fr(v, e * e), head = `$E(X)=${m}$ et $V(X)=${v}$ : `;
    if (t === 'up') { const E = `P(${X}${GE}${e})`; return { q: `${head}majorant de $${E}$`, a: eqs(`${E}${LE}\\frac{V(X)}{${e}^2}`, `\\frac{${v}}{${e * e}}`, fl(b)), h: `$P(|X-E(X)|${GE}\\varepsilon)${LE}\\frac{V(X)}{\\varepsilon^2}$`, chk: val(`ANS-c45_bt_ext(${m},${v},${e})`) }; }
    if (t === 'low') { const E = `P(${X}<${e})`; return { q: `${head}minorant de $${E}$`, a: eqs(`${E}${GE}1-\\frac{V(X)}{${e}^2}`, `1-\\frac{${v}}{${e * e}}`, fl(rsub(ONE, b))), h: `passer au contraire : $P(|X-E(X)|<\\varepsilon)${GE}1-\\frac{V(X)}{\\varepsilon^2}$`, chk: val(`ANS-(1-c45_bt_ext(${m},${v},${e}))`) }; }
    const E = `P(${m - e}<X<${m + e})`;
    return { q: `${head}minorant de $${E}$`, a: eqs(`${E}=P(${X}<${e})${GE}1-\\frac{${v}}{${e}^2}`, fl(rsub(ONE, b))), h: `l’intervalle est centré en $E(X)$ : l’écrire $|X-E(X)|<\\varepsilon$, puis passer au contraire`, chk: val(`ANS-(1-c45_bt_ext(${m},${v},${e}))`) };
  } },
  { id: '45.G3', c: 45, l: 2, t: 'Bienaymé-Tchebychev avec une loi usuelle', k: 'Donner la borne fournie par l’inégalité de Bienaymé-Tchebychev.', make() {
    const [[law, py, m, v, why], e, b] = until(() => { const L = pick(NAMED.filter(L => L[2][1] === 1)), e = pick([2, 3, 4, 5, 6, 8, 10, 15, 20, 25, 40, 50]); return [L, e, rdiv(L[3], R(e * e))]; }, ([L, e, b]) => b[0] < b[1] && b[1] <= 40 && b[0] * 20 >= b[1] && e <= L[5] - L[2][0]);
    const X = `|X-${m[0]}|`, low = ri(0, 2) === 0, E = `P(${X}${low ? '<' : GE}${e})`;
    const chk = val(`${low ? '(1-ANS)' : 'ANS'}-c45_V(${py})/${e * e}, c45_P(${py},lambda k: abs(k-${m[0]})>=${e})<=${low ? '1-ANS' : 'ANS'}, ${m[0]}-c45_E(${py})`);
    if (low) return { q: `$${follows('X', law)}$ : minorant de $${E}$`, a: `${eqs(`${E}${GE}1-\\frac{V(X)}{${e}^2}`, `1-\\frac{${fl(v)}}{${e * e}}`, fl(rsub(ONE, b)))}, car ${why}`, h: `retrouver $E(X)$ et $V(X)$ ; puis $P(|X-E(X)|<\\varepsilon)${GE}1-\\frac{V(X)}{\\varepsilon^2}$`, chk };
    return { q: `$${follows('X', law)}$ : majorant de $${E}$`, a: `${eqs(`${E}${LE}\\frac{V(X)}{${e}^2}`, `\\frac{${fl(v)}}{${e * e}}`, fl(b))}, car ${why}`, h: `retrouver $E(X)$ et $V(X)$ ; puis $P(|X-E(X)|${GE}\\varepsilon)${LE}\\frac{V(X)}{\\varepsilon^2}$`, chk };
  } },
  { id: '45.G4', c: 45, l: 2, t: 'Bienaymé-Tchebychev pour une moyenne ou une fréquence', k: 'Utiliser l’inégalité de Bienaymé-Tchebychev.', make() {
    const t = pick(['mean', 'mean', 'freq', 'freq', 'fp', 'n', 'nf']), EPS = [[1, 10], [1, 5], [1, 2], [1, 1], [1, 20]];
    const Xn = '\\overline{X}_n', intro = (v, n) => (n ? `$X_1,\\dots,X_{${n}}$ sont indépendantes, de même loi, d’espérance $m$ et de variance $${v}$, et $\\overline{X}_{${n}}$ est leur moyenne : ` : `$X_1,X_2,\\dots$ sont indépendantes, de même loi, d’espérance $m$ et de variance $${v}$, et $${Xn}=\\frac{1}{n}(X_1+\\dots+X_n)$ : `);
    if (t === 'mean') {
      const [v, n, e, b] = until(() => { const v = pick([1, 2, 4, 9, 16, 25]), n = pick([50, 100, 200, 400, 1000, 2500]), e = pick(EPS); return [v, n, e, rdiv(R(v), rmul(R(n), rmul(e, e)))]; }, ([, , , b]) => b[0] < b[1] && dec(b) !== null && b[1] <= 1000);
      const E = `P(|\\overline{X}_{${n}}-m|${GE}${D(e)})`;
      return { q: `${intro(v, n)}majorant de $${E}$`, a: eqs(`${E}${LE}\\frac{${v}}{${n}\\times ${sqr(D(e))}}`, D(b)), h: `$V(${Xn})=\\frac{\\sigma^2}{n}$, donc $P(|${Xn}-m|${GE}\\varepsilon)${LE}\\frac{\\sigma^2}{n\\,\\varepsilon^2}$`, chk: val(`ANS-c45_bt_ext(0,Rational(${v},${n}),${rpy(e)})`) };
    }
    if (t === 'freq' || t === 'fp') {
      const known = t === 'fp', p = known ? pick([[1, 2], [1, 5], [1, 10], [1, 4]]) : null, pq = known ? rmul(p, rsub(ONE, p)) : [1, 4];
      const [n, e, b] = until(() => { const n = pick([100, 250, 400, 500, 1000, 2500, 10000]), e = pick([[1, 10], [1, 20], [1, 5], [1, 50]]); return [n, e, rdiv(pq, rmul(R(n), rmul(e, e)))]; }, ([, , b]) => b[0] < b[1] && dec(b) !== null && b[1] <= 2000);
      const who = known ? `de probabilité de succès $p=${D(p)}$` : 'de même probabilité de succès $p$ inconnue', E = `P(|F-${known ? D(p) : 'p'}|${GE}${D(e)})`;
      const q = `$F$ est la fréquence des succès au cours de $${n}$ épreuves indépendantes ${who} : majorant de $${E}$${known ? '' : ', valable pour tout $p$'}`;
      if (known) return { q, a: eqs(`${E}${LE}\\frac{p(1-p)}{n\\,\\varepsilon^2}`, `\\frac{${D(pq)}}{${n}\\times ${sqr(D(e))}}`, D(b)), h: `$E(F)=p$ et $V(F)=\\frac{p(1-p)}{n}$`, chk: val(`ANS-c45_V(${PBer(p)})/${n}/${rpy(e)}**2`) };
      return { q, a: `${eqs(`${E}${LE}\\frac{p(1-p)}{n\\,\\varepsilon^2}${LE}\\frac{1}{4n\\,\\varepsilon^2}`, `\\frac{1}{4\\times ${n}\\times ${sqr(D(e))}}`, D(b))}, car $p(1-p)${LE}\\frac{1}{4}$`, h: `$V(F)=\\frac{p(1-p)}{n}$ et $p(1-p)${LE}\\frac{1}{4}$ pour tout $p$`, chk: val(`ANS-c45_freq_worst(${n},${rpy(e)})`) };
    }
    // the smallest n for which the bound is at most alpha
    const freq = t === 'nf', [v, e, al, n] = until(() => { const v = freq ? [1, 4] : R(pick([1, 4, 9, 16])), e = pick(freq ? [[1, 10], [1, 20], [1, 100], [1, 50]] : EPS), al = pick([[1, 20], [1, 10], [1, 100], [1, 5]]); return [v, e, al, rdiv(v, rmul(al, rmul(e, e)))]; }, ([, , , n]) => n[1] === 1 && n[0] >= 10 && n[0] <= 100000);
    const bound = N => (freq ? `c45_freq_worst(${N},${rpy(e)})` : `c45_bt_ext(0,Rational(${v[0]},${N}),${rpy(e)})`), chk = val(`${bound('ANS')}<=${rpy(al)}, ${bound('(ANS-1)')}>${rpy(al)}`);
    if (freq) return { q: `$F_n$ est la fréquence des succès au cours de $n$ épreuves indépendantes de même probabilité de succès $p$ inconnue : plus petit $n$ tel que la borne $\\frac{1}{4n\\,\\varepsilon^2}$ de $P(|F_n-p|${GE}\\varepsilon)$, où $\\varepsilon=${D(e)}$, soit au plus $${D(al)}$`,
      a: `$n=${n[0]}$ : $\\frac{1}{4n\\times ${sqr(D(e))}}${LE}${D(al)}$ équivaut à $n${GE}\\frac{1}{4\\times ${D(al)}\\times ${sqr(D(e))}}$`, h: `résoudre $\\frac{1}{4n\\,\\varepsilon^2}${LE}\\alpha$, soit $n${GE}\\frac{1}{4\\alpha\\,\\varepsilon^2}$`, chk };
    return { q: `${intro(v[0], 0)}plus petit $n$ tel que la borne $\\frac{${v[0]}}{n\\,\\varepsilon^2}$ de $P(|${Xn}-m|${GE}\\varepsilon)$, où $\\varepsilon=${D(e)}$, soit au plus $${D(al)}$`,
      a: `$n=${n[0]}$ : $\\frac{${v[0]}}{n\\times ${sqr(D(e))}}${LE}${D(al)}$ équivaut à $n${GE}\\frac{${v[0]}}{${D(al)}\\times ${sqr(D(e))}}$`, h: `résoudre $\\frac{\\sigma^2}{n\\,\\varepsilon^2}${LE}\\alpha$, soit $n${GE}\\frac{\\sigma^2}{\\alpha\\,\\varepsilon^2}$`, chk };
  } },
  { id: '45.G5', c: 45, l: 1, t: 'Loi faible des grands nombres', k: 'Les variables $X_1,X_2,\\dots$ sont indépendantes, de même loi, et $\\overline{X}_n=\\frac{1}{n}(X_1+\\dots+X_n)$. Utiliser la loi faible des grands nombres.', make() {
    // [LaTeX, python, E, E(X²), a threshold step]
    const L = pick([
      ...[[1, 2], [1, 5], [3, 10], [7, 10], [1, 4]].map(p => [LAW.Ber(D(p)), PBer(p), p, p]),
      ...[[10, [3, 10]], [4, [1, 2]], [5, [1, 5]], [6, [1, 3]], [8, [1, 4]]].map(([n, p]) => { const m = rmul(R(n), p); return [LAW.B(n, D(p)), PB(n, p), m, radd(rmul(m, rsub(ONE, p)), rmul(m, m))]; }),
      ...[2, 3, 4, 5].map(l => [LAW.P(l), PP(R(l)), R(l), R(l + l * l)]),
      ...[[1, 2], [1, 3], [1, 4], [1, 5]].map(p => { const m = rdiv(ONE, p); return [LAW.G(fl(p)), PG(p), m, radd(rdiv(rsub(ONE, p), rmul(p, p)), rmul(m, m))]; }),
      ...[6, 4, 9].map(n => [LAW.U(1, n), PU(1, n), fr(n + 1, 2), fr((n + 1) * (2 * n + 1), 6)]),
    ]), [law, py, m, m2] = L, head = `$${follows('X_1', law)}$ : `, t = pick(['lim', 'lim', 'sq', 'P', 'P']), conv = (W, c) => `\\lim_{n\\to+\\infty}P\\left(|${W}-${c}|${GE}\\varepsilon\\right)=0`;
    if (t === 'lim') return { q: `${head}réel $c$ tel que $${conv('\\overline{X}_n', 'c')}$ pour tout $\\varepsilon>0$`, a: `${eqs('c', 'E(X_1)', fl(m))} : la moyenne $\\overline{X}_n$ se concentre autour de l’espérance`, h: 'la moyenne empirique se concentre autour de l’espérance commune des $X_i$', chk: val(`ANS-c45_E(${py})`) };
    if (t === 'sq') {
      const W = '\\frac{1}{n}\\sum_{i=1}^{n}X_i^2';
      return { q: `${head}réel $c$ tel que $${conv(W, 'c')}$ pour tout $\\varepsilon>0$`, a: `${eqs('c', 'E(X_1^2)', 'V(X_1)+E(X_1)^2', fl(m2))} : on applique la loi des grands nombres aux variables $X_i^2$`, h: 'appliquer la loi des grands nombres aux variables $X_i^2$, indépendantes et de même loi : la limite est $E(X_1^2)=V(X_1)+E(X_1)^2$', chk: val(`ANS-c45_E(${py},lambda k: k**2)`) };
    }
    // limit of P(mean <= a) or P(mean >= a): 0 or 1 according to the side of the expectation
    const step = m[1] === 1 ? [1, 2] : [1, 10], above = ri(0, 1), a = above ? radd(m, step) : rsub(m, step), le = ri(0, 1), E = `P(\\overline{X}_n${le ? LE : GE}${D(a)})`, one = above === le;
    return { q: `${head}$\\lim_{n\\to+\\infty}${E}$`, a: `$\\lim_{n\\to+\\infty}${E}=${one ? 1 : 0}$ : $\\overline{X}_n$ se concentre autour de $E(X_1)=${D(m)}$, qui est ${above ? 'inférieur' : 'supérieur'} à $${D(a)}$`,
      h: 'comparer le seuil à l’espérance $E(X_1)$, autour de laquelle $\\overline{X}_n$ se concentre', chk: val(`abs(ANS-c45_lgn(${py},${rpy(a)},${le ? 'True' : 'False'}))<Rational(1,1000)`) };
  } },
  { id: '45.G6', c: 45, l: 2, t: 'Théorème limite central (ECG)', k: 'Utiliser le théorème limite central (sans correction de continuité) ; exprimer les probabilités avec la fonction de répartition $\\Phi$ de la loi $\\mathcal{N}(0,1)$, en des points positifs.', make() {
    const C = clt(), { m, s } = C, t = pick(['par', 'le', 'le', 'gt', 'gt', 'in', 'in']), at = k => fr(2 * m + k * s, 2), A = k => dec(at(k)), half = k => fr(k, 2), K = () => until(() => ri(-5, 5), k => k !== 0 && (!C.whole || (k * s) % 2 === 0));
    const red = k => `\\frac{${A(k)}-${m}}{${s}}`, PN = (lo, hi) => `c45_phi(ANS, tex)-c45_PN(${C.py},${lo},${hi})`;
    if (t === 'par') return { q: `${C.intro} : espérance et écart type de $S$`, a: `$E(S)=${m}$ et $\\sigma(S)=${s}$ : ${C.why}`, h: 'les espérances s’ajoutent ; par indépendance les variances aussi, et l’écart type est la racine de la variance', chk: { k: 'vals', f: `lambda ANS: [ANS[0]-(${C.py})[0], ANS[1]**2-(${C.py})[1], ANS[1]>0]` } };
    if (t === 'le' || t === 'gt') {
      const k = K(), z = half(Math.abs(k)), le = t === 'le', E = `P(S${le ? LE : '>'}${A(k)})`;
      const end = le ? (k > 0 ? [Phi(z)] : [`\\Phi(${dec(half(k))})`, `1-${Phi(z)}`]) : (k > 0 ? [`1-${Phi(z)}`] : [`1-\\Phi(${dec(half(k))})`, Phi(z)]);
      return { q: `${C.intro} : valeur approchée de $${E}$`, a: `$${E}\\approx ${le ? '' : '1-'}\\Phi\\left(${red(k)}\\right)=${end.join('=')}$, car ${C.why}`,
        h: 'centrer et réduire $S$ : $\\frac{S-E(S)}{\\sigma(S)}$ suit approximativement la loi $\\mathcal{N}(0,1)$', chk: txt(PN(le ? '-oo' : rpy(at(k)), le ? rpy(at(k)) : 'oo')) };
    }
    const [k1, k2] = until(() => [K(), K()].sort((a, b) => a - b), ([a, b]) => a < b), z1 = half(Math.abs(k1)), z2 = half(Math.abs(k2)), E = `P(${A(k1)}${LE}S${LE}${A(k2)})`;
    const raw = `\\Phi(${dec(half(k2))})-\\Phi(${dec(half(k1))})`, fin = k1 > 0 ? null : k2 < 0 ? `${Phi(z1)}-${Phi(z2)}` : -k1 === k2 ? `2${Phi(z2)}-1` : `${Phi(z2)}+${Phi(z1)}-1`;
    return { q: `${C.intro} : valeur approchée de $${E}$`, a: `$${E}\\approx \\Phi\\left(${red(k2)}\\right)-\\Phi\\left(${red(k1)}\\right)=${raw}${fin ? `=${fin}` : ''}$, car ${C.why}`,
      h: 'centrer et réduire les deux bornes : $\\frac{S-E(S)}{\\sigma(S)}$ suit approximativement la loi $\\mathcal{N}(0,1)$ ; puis $\\Phi(-x)=1-\\Phi(x)$', chk: txt(PN(rpy(at(k1)), rpy(at(k2)))) };
  } },
  { id: '45.G7', c: 45, l: 1, t: 'Approximations de lois (ECG)', make() {
    const t = pick(['poi', 'poi', 'p0', 'p0', 'norm', 'norm', 'npoi', 'lim', 'lim']);
    if (t === 'poi' || t === 'p0') {
      const [n, p] = pick([[100, [1, 100]], [100, [2, 100]], [100, [3, 100]], [200, [1, 100]], [200, [2, 100]], [300, [1, 100]], [500, [1, 100]], [500, [2, 1000]], [400, [1, 100]], [200, [1, 200]], [50, [2, 100]], [250, [2, 100]]]), l = rmul(R(n), p), ls = fl(l), law = LAW.B(n, dec(p));
      if (t === 'poi') return { q: `$${follows('X', law)}$ : paramètre de la loi de Poisson qui approche la loi de $X$`, a: eqs('\\lambda', 'np', `${n}\\times ${dec(p)}`, ls), h: 'on garde la même espérance : $\\lambda=np$', chk: val(`ANS-c45_E(${PB(n, p)})`) };
      const k = ri(0, 2), c = fr(l[0] ** k, l[1] ** k * fact(k)), cs = c[1] === 1 ? (c[0] === 1 ? '' : String(c[0])) : fl(c), E = `P(X=${k})`;
      return { q: `$${follows('X', law)}$ : valeur approchée de $${E}$ donnée par l’approximation de Poisson`, a: `$${E}\\approx ${cs}e^{-${ls}}$ : on approche par $${LAW.P(ls)}$, de paramètre $np=${ls}$${k ? ', et $P(Y=k)=e^{-\\lambda}\\frac{\\lambda^k}{k!}$' : ''}`,
        h: 'approcher par la loi de Poisson de paramètre $\\lambda=np$, pour laquelle $P(Y=k)=e^{-\\lambda}\\frac{\\lambda^k}{k!}$', chk: txt(`[c45_approx(ANS, tex)-c45_pois(c45_E(${PB(n, p)}),${k}), abs(c45_approx(ANS, tex)-c45_P(${PB(n, p)},lambda j: j==${k}))<Rational(1,50)]`) };
    }
    if (t === 'norm') {
      const [n, p] = pick([[100, [1, 2]], [400, [1, 2]], [100, [1, 5]], [400, [1, 5]], [100, [1, 10]], [900, [1, 2]], [225, [1, 5]], [64, [1, 2]], [48, [1, 4]], [150, [2, 5]], [200, [1, 2]], [180, [1, 6]]]), m = rmul(R(n), p), v = rmul(m, rsub(ONE, p));
      return { q: `$${follows('X', LAW.B(n, fl(p)))}$ : loi normale qui approche la loi de $X$`, a: `$${LAW.N(fl(m), fl(v))}$ : même espérance $np=${fl(m)}$ et même variance $np(1-p)=${fl(v)}$`, h: 'garder la même espérance et la même variance ; le second paramètre d’une loi normale est sa variance',
        chk: txt(`[c45_params(ANS, tex, 'N')[0]-c45_E(${PB(n, p)}), c45_params(ANS, tex, 'N')[1]-c45_V(${PB(n, p)})]`) };
    }
    if (t === 'npoi') {
      const l = pick([25, 36, 49, 64, 100, 400]);
      return { q: `$${follows('X', LAW.P(l))}$ : loi normale qui approche la loi de $X$`, a: `$${LAW.N(l, l)}$ : même espérance et même variance, toutes deux égales à $\\lambda=${l}$`, h: 'garder la même espérance et la même variance ; pour une loi de Poisson, elles valent toutes deux $\\lambda$',
        chk: txt(`[c45_params(ANS, tex, 'N')[0]-${l}*c45_E(('P',1)), c45_params(ANS, tex, 'N')[1]-${l}*c45_V(('P',1))]`) };
    }
    const l = ri(1, 5), k = ri(0, 3), c = fr(l ** k, fact(k)), cs = c[1] === 1 ? (c[0] === 1 ? '' : String(c[0])) : fl(c), W = `\\lim_{n\\to+\\infty}P(X_n=${k})`;
    return { q: `Pour tout $n>${l}$, $${follows('X_n', LAW.B('n', `\\frac{${l}}{n}`))}$ : $${W}$`, a: `${eqs(W, k > 1 ? `e^{-${l}}\\frac{${l}^{${k}}}{${k}!}` : `${cs}e^{-${l}}`, `${cs}e^{-${l}}`)} : la loi $\\mathcal{B}\\left(n,\\frac{\\lambda}{n}\\right)$ tend vers la loi $${LAW.P('\\lambda')}$`,
      h: 'la loi $\\mathcal{B}\\left(n,\\frac{\\lambda}{n}\\right)$ tend vers la loi de Poisson de paramètre $\\lambda$ : $P(X_n=k)\\to e^{-\\lambda}\\frac{\\lambda^k}{k!}$', chk: val(`abs(ANS-c45_binlim(${l},${k}))<Rational(1,10**6), ANS-c45_pois(${l},${k})`) };
  } },
  { id: '45.G8', c: 45, l: 2, t: 'Inégalité de Markov appliquée à $X^2$ ou à $e^{X}$', k: 'Donner la borne obtenue en appliquant l’inégalité de Markov à la variable indiquée.', make() {
    const t = pick(['sq', 'sq', 'kh', 'kh', 'four', 'exp', 'exp']);
    if (t === 'sq') {
      const [m2, a] = until(() => [pick([1, 2, 3, 4, 5, 8, 9, 10]), ri(2, 10)], ([m, a]) => m < a * a && fr(m, a * a)[1] <= 100), E = `P(|X|${GE}${a})`;
      return { q: `$E(X^2)=${m2}$ : majorant de $${E}$, en appliquant l’inégalité de Markov à $X^2$`, a: eqs(`${E}=P(X^2${GE}${a * a})${LE}\\frac{E(X^2)}{${a * a}}`, fl(fr(m2, a * a))), h: `$|X|${GE}a$ équivaut à $X^2${GE}a^2$, et $X^2$ est positive`, chk: val(`ANS-c45_m2_ext(${m2},${a})`) };
    }
    if (t === 'kh') {
      const [m, v, a] = until(() => [ri(-4, 4), pick([1, 2, 3, 4, 5, 8]), ri(3, 10)], ([m, v, a]) => m !== 0 && v + m * m < a * a && fr(v + m * m, a * a)[1] <= 100), m2 = v + m * m, E = `P(|X|${GE}${a})`;
      return { q: `$E(X)=${m}$ et $V(X)=${v}$ : majorant de $${E}$, en appliquant l’inégalité de Markov à $X^2$`, a: `${eqs(`${E}${LE}\\frac{E(X^2)}{${a * a}}`, `\\frac{${m2}}{${a * a}}`, fl(fr(m2, a * a)))}, car $E(X^2)=V(X)+E(X)^2=${v}+${sg(m)}^2=${m2}$`, h: `$|X|${GE}a$ équivaut à $X^2${GE}a^2$ ; calculer d’abord $E(X^2)=V(X)+E(X)^2$`, chk: val(`ANS-c45_m2_ext(${v}+(${m})**2,${a})`) };
    }
    if (t === 'four') {
      const [m4, a] = pick([[3, 2], [3, 3], [16, 4], [1, 2], [2, 2], [5, 3], [48, 4], [9, 3], [10, 2], [27, 3], [8, 2], [32, 4]]), E = `P(|X|${GE}${a})`;
      return { q: `$E(X^4)=${m4}$ : majorant de $${E}$, en appliquant l’inégalité de Markov à $X^4$`, a: eqs(`${E}=P(X^4${GE}${a ** 4})${LE}\\frac{E(X^4)}{${a ** 4}}`, fl(fr(m4, a ** 4))), h: `$|X|${GE}a$ équivaut à $X^4${GE}a^4$, et $X^4$ est positive`, chk: val(`ANS-c45_m2_ext(${m4},${a},4)`) };
    }
    const [c, a, s] = until(() => [pick([2, 3, 4, 5, 10]), ri(2, 6), pick([1, 1, 2])], ([c, a, s]) => Math.exp(s * a) > 2 * c), sx = s === 1 ? 'X' : `${s}X`, E = `P(X${GE}${a})`;
    return { q: `$E(e^{${sx}})=${c}$ : majorant de $${E}$, en appliquant l’inégalité de Markov à $e^{${sx}}$`, a: eqs(`${E}=P(e^{${sx}}${GE}e^{${s * a}})${LE}\\frac{E(e^{${sx}})}{e^{${s * a}}}`, `${c}e^{-${s * a}}`), h: `la fonction $x\\mapsto e^{${s === 1 ? 'x' : `${s}x`}}$ est croissante : $X${GE}a$ équivaut à $e^{${sx}}${GE}e^{${s === 1 ? 'a' : `${s}a`}}$, et $e^{${sx}}$ est positive`, chk: val(`ANS-c45_markov_ext(${c},exp(${s * a}))`) };
  } },
  { id: '45.G9', c: 45, l: 1, t: 'Inégalité de Cauchy-Schwarz (MP)', k: 'Donner la borne fournie par l’inégalité de Cauchy-Schwarz.', make() {
    const t = pick(['xy', 'xy', 'abs', 'cov', 'cov', 'sum', 'low']);
    const pair = () => { const [a, b] = pick([[1, 4], [4, 9], [1, 9], [4, 4], [9, 16], [4, 25], [2, 8], [3, 12], [2, 18], [5, 20], [1, 16], [4, 16], [9, 9], [8, 18]]); return ri(0, 1) ? [a, b] : [b, a]; };
    if (t === 'xy') { const [a, b] = pair(), r = Math.round(Math.sqrt(a * b)); return { q: `$E(X^2)=${a}$ et $E(Y^2)=${b}$ : majorant de $|E(XY)|$`, a: eqs(`|E(XY)|${LE}\\sqrt{E(X^2)\\,E(Y^2)}`, `\\sqrt{${a * b}}`, r), h: `$E(XY)^2${LE}E(X^2)\\,E(Y^2)$`, chk: val(`ANS**2-${a}*${b}, ANS>0`) }; }
    if (t === 'abs') { const a = pick([1, 4, 9, 16, 25, 2, 3, 5]), r = Math.sqrt(a), rs = Number.isInteger(r) ? String(r) : `\\sqrt{${a}}`; return { q: `$E(X^2)=${a}$ : majorant de $E(|X|)$`, a: `${eqs(`E(|X|)${LE}\\sqrt{E(X^2)}`, rs)} (Cauchy-Schwarz avec $|X|$ et la variable constante $1$)`, h: `appliquer l’inégalité à $|X|$ et à la variable constante $1$ : $E(|X|)^2${LE}E(X^2)\\times 1$`, chk: val(`ANS**2-${a}, ANS>0`) }; }
    if (t === 'cov') { const [a, b] = pair(), r = Math.round(Math.sqrt(a * b)); return { q: `$V(X)=${a}$ et $V(Y)=${b}$ : majorant de $|\\Cov(X,Y)|$`, a: eqs(`|\\Cov(X,Y)|${LE}\\sqrt{V(X)\\,V(Y)}`, `\\sqrt{${a * b}}`, r), h: `appliquer l’inégalité aux variables centrées : $\\Cov(X,Y)^2${LE}V(X)\\,V(Y)$`, chk: val(`ANS**2-${a}*${b}, ANS>0`) }; }
    if (t === 'sum') {
      const [a, b] = pick([[1, 4], [4, 9], [1, 9], [4, 4], [9, 16], [4, 25], [1, 16], [4, 16], [9, 9], [1, 1]]), ra = Math.round(Math.sqrt(a)), rb = Math.round(Math.sqrt(b)), W = 'E\\left((X+Y)^2\\right)';
      return { q: `$E(X^2)=${a}$ et $E(Y^2)=${b}$ : majorant de $${W}$`, a: `${eqs(`${W}=E(X^2)+2E(XY)+E(Y^2)${LE}${a}+2\\times ${ra * rb}+${b}`, a + 2 * ra * rb + b)}, car $E(XY)${LE}\\sqrt{${a}\\times ${b}}=${ra * rb}$`, h: `développer, puis majorer $E(XY)$ par $\\sqrt{E(X^2)\\,E(Y^2)}$`, chk: val(`ANS-(sqrt(${a})+sqrt(${b}))**2`) };
    }
    const m = until(() => ri(-9, 9), m => Math.abs(m) > 1);
    return { q: `$E(X)=${m}$ : minorant de $E(X^2)$`, a: `${eqs(`E(X^2)${GE}E(X)^2`, `${sg(m)}^2`, m * m)} (Cauchy-Schwarz avec $X$ et la variable constante $1$, ou positivité de la variance)`, h: `$E(X\\times 1)^2${LE}E(X^2)\\,E(1^2)$`, chk: val(`ANS-(${m})**2`) };
  } },
  { id: '45.G10', c: 45, l: 2, t: 'Markov ou Bienaymé-Tchebychev : la meilleure borne', make() {
    const [m, v, a, mk, bt] = until(() => { const m = ri(1, 6), v = pick([1, 2, 3, 4, 5, 8, 9, 16]), a = m + ri(1, 8); return [m, v, a, fr(m, a), fr(v, (a - m) ** 2)]; }, ([, , , mk, bt]) => bt[0] < bt[1] && mk[0] * bt[1] !== bt[0] * mk[1] && mk[1] <= 20 && bt[1] <= 64);
    const btBest = bt[0] * mk[1] < mk[0] * bt[1], d = a - m, BT = eqs(`\\frac{V(X)}{(${a}-${m})^2}`, `\\frac{${v}}{${d * d}}`, fl(bt)), MK = eqs(`\\frac{E(X)}{${a}}`, `\\frac{${m}}{${a}}`, fl(mk));
    return { q: `$X$ est positive, $E(X)=${m}$ et $V(X)=${v}$ : meilleur majorant de $P(X${GE}${a})$ parmi ceux que donnent l’inégalité de Markov et celle de Bienaymé-Tchebychev`,
      a: btBest ? `${BT} (Bienaymé-Tchebychev, avec $P(X${GE}${a})${LE}P(|X-${m}|${GE}${d})$), meilleur que ${MK} (Markov)` : `${MK} (Markov), meilleur que ${BT} (Bienaymé-Tchebychev, avec $P(X${GE}${a})${LE}P(|X-${m}|${GE}${d})$)`,
      h: `Markov donne $\\frac{E(X)}{a}$ ; pour Bienaymé-Tchebychev, $X${GE}a$ entraîne $|X-E(X)|${GE}a-E(X)$ : comparer les deux bornes`, chk: val(`ANS-min(c45_markov_ext(${m},${a}),c45_bt_ext(${m},${v},${d}))`) };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
