// Chapter 41 — Lois discrètes usuelles (uniform, Bernoulli, binomial: MPSI and ECG1; geometric and Poisson: MP and
// ECG1): formulaire, probabilities of binomial, geometric, Poisson and uniform laws, recognising a law in a
// situation, recovering its parameters, stability, second moments, most probable value.
// The hypergeometric law is in no program and is never used. Laws are written with \suit (macro of the app).
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where the
// laws are written from their definition and summed (helpers c41_* of tools/chk/ch41.py).
import { ri, pick, until } from '../gen.js';
import { binom, rsub, rpow, rcmp, rpy, dec, ent, LAW, follows, fr, fl, radd, rmul, rdiv, sized } from './lib-proba.js';

const ONE = [1, 1], R = k => [k, 1];
// a chain of equal expressions ending with the value, consecutive duplicates removed
const eqs = (...parts) => `$${parts.map(String).filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
const FR = [[1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [1, 5], [2, 5], [3, 5], [4, 5], [1, 6], [5, 6]];
const par = p => (p[1] === 1 ? String(p[0]) : `\\left(${fl(p)}\\right)`);
const pwr = (s, k) => (k === 0 ? '' : k === 1 ? s : `${s.length > 1 && !s.startsWith('\\left') ? `\\left(${s}\\right)` : s}^{${k}}`);
const times = (...f) => f.filter(s => s !== '' && s !== '1').join('\\times ') || '1';
const val = expr => ({ k: 'val', f: `lambda ANS: [${expr}]` });
// a probability, written as a decimal (tenths) or as a fraction; S writes every result in the same style
function proba(decimal = ri(0, 2) === 0, pool = FR) {
  const p = decimal ? fr(pick([1, 2, 3, 4, 5, 6, 7, 8, 9]), 10) : fr(...pick(pool));
  const S = r => (decimal && dec(r) !== null ? dec(r) : fl(r));
  return { p, q: rsub(ONE, p), S, decimal };
}
// Python tuples of the laws
const PB = (n, p) => `('B',${n},${rpy(p)})`, PG = p => `('G',${rpy(p)})`, PP = l => `('P',${rpy(l)})`, PU = (a, b) => `('U',${a},${b})`, PBer = p => `('Ber',${rpy(p)})`;
// c·e^{-l} for a Poisson probability: "e^{-2}", "4e^{-2}", "\frac{9}{2}e^{-3}"
const expo = l => `e^{-${l[1] === 1 ? l[0] : `${l[0]}/${l[1]}`}}`;
const ce = (c, l) => (c[1] === 1 ? (c[0] === 1 ? '' : c[0]) : fl(c)) + expo(l);
const fact = k => (k < 2 ? 1 : k * fact(k - 1));
const LAMBDA = [[1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [1, 2], [3, 2]];
const ltex = l => fl(l);

// a usual law with numerical parameters: [LaTeX, Python, E (formula, working, value), V (formula, working, value), display]
function usual() {
  const t = pick(['U1', 'U1', 'Uab', 'Ber', 'B', 'B', 'B', 'G', 'G', 'P']), { p, q, S } = proba();
  if (t === 'U1') {
    const n = ri(2, 13);
    return [LAW.U(1, n), PU(1, n), ['\\frac{n+1}{2}', `\\frac{${n}+1}{2}`, fr(n + 1, 2)], ['\\frac{n^2-1}{12}', `\\frac{${n * n}-1}{12}`, fr(n * n - 1, 12)], fl];
  }
  if (t === 'Uab') {
    const a = until(() => ri(-4, 6), a => a !== 1), m = ri(3, 9), b = a + m - 1;
    return [LAW.U(a, b), PU(a, b), ['\\frac{a+b}{2}', `\\frac{${a}+${b < 0 ? `(${b})` : b}}{2}`, fr(a + b, 2)], [`\\frac{${m}^2-1}{12}`, `\\frac{${m * m}-1}{12}`, fr(m * m - 1, 12)], fl,
      ` ($${m}$ valeurs consécutives : même variance que sur $${ent(1, m)}$)`];
  }
  if (t === 'Ber') return [LAW.Ber(S(p)), PBer(p), ['p', S(p), p], ['p(1-p)', `${S(p)}\\times ${S(q)}`, rmul(p, q)], S];
  if (t === 'B') {
    const n = pick([3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 25, 30, 50, 100]);
    return [LAW.B(n, S(p)), PB(n, p), ['np', `${n}\\times ${S(p)}`, rmul(R(n), p)], ['np(1-p)', `${n}\\times ${S(p)}\\times ${S(q)}`, rmul(R(n), rmul(p, q))], S];
  }
  if (t === 'G') return [LAW.G(S(p)), PG(p), ['\\frac{1}{p}', `\\frac{1}{${S(p)}}`, rdiv(ONE, p)], ['\\frac{1-p}{p^2}', `\\frac{${S(q)}}{${pwr(S(p), 2)}}`, rdiv(q, rmul(p, p))], S];
  const l = pick([[1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [7, 1], [9, 1], [1, 2], [3, 2], [5, 2], [1, 4]]), d = ri(0, 1) && dec(l) !== null && l[1] > 1;
  return [LAW.P(d ? dec(l) : fl(l)), PP(l), ['\\lambda', '', l], ['\\lambda', '', l], d ? dec : fl];
}

// 41.G5: situations [statement, LaTeX of the law, reason, Python model of the experiment]
const RANK = 'rang du premier succès dans une suite d’épreuves indépendantes de même probabilité de succès', NB = (n, p) => `$X$ compte les succès de $${n}$ épreuves indépendantes, chacune réussie avec la probabilité $${p}$`;
const FACES = [['six', [1, 6], 'un six'], ['numéros pairs', [1, 2], 'un numéro pair'], ['multiples de $3$', [1, 3], 'un multiple de $3$'], ['numéros au moins égaux à $5$', [1, 3], 'un numéro au moins égal à $5$'], ['numéros au plus égaux à $4$', [2, 3], 'un numéro au plus égal à $4$']];
const SITUATIONS = [
  () => { const n = ri(2, 10), [many, pr] = pick(FACES), p = fr(...pr); return [`On lance $${n}$ fois un dé équilibré ; $X$ est le nombre de ${many} obtenus.`, LAW.B(n, fl(p)), NB(n, fl(p)), `c41_count(${n},${rpy(p)})`]; },
  () => { const [, pr, one] = pick(FACES), p = fr(...pr); return [`On lance un dé équilibré jusqu’à obtenir ${one} ; $X$ est le nombre de lancers effectués.`, LAW.G(fl(p)), RANK, `c41_rank(${rpy(p)})`]; },
  () => { const a = ri(1, 6), b = ri(1, 6), n = ri(2, 8), red = ri(0, 1), p = fr(red ? a : b, a + b);
    return [`Une urne contient $${a}$ boule${a > 1 ? 's' : ''} rouge${a > 1 ? 's' : ''} et $${b}$ verte${b > 1 ? 's' : ''} ; on tire $${n}$ boules, avec remise. $X$ est le nombre de boules ${red ? 'rouges' : 'vertes'} tirées.`, LAW.B(n, fl(p)), NB(n, fl(p)), `c41_count(${n},${rpy(p)})`]; },
  () => { const a = ri(1, 6), b = ri(1, 6), p = fr(a, a + b);
    return [`Une urne contient $${a}$ boule${a > 1 ? 's' : ''} rouge${a > 1 ? 's' : ''} et $${b}$ verte${b > 1 ? 's' : ''} ; on tire avec remise jusqu’à obtenir une boule rouge. $X$ est le nombre de tirages.`, LAW.G(fl(p)), RANK, `c41_rank(${rpy(p)})`]; },
  () => { const a = pick([1, 1, 0, 2, 5, 10]), b = a + ri(3, 14); return [`On choisit au hasard un entier entre $${a}$ et $${b}$ (inclus) ; $X$ est l’entier obtenu.`, LAW.U(a, b), `les $${b - a + 1}$ valeurs sont équiprobables`, `{k: Rational(1,${b - a + 1}) for k in range(${a},${b + 1})}`]; },
  () => { const n = pick([4, 8, 10, 12, 20]); return [`On lance un dé équilibré à $${n}$ faces, numérotées de $1$ à $${n}$ ; $X$ est le numéro obtenu.`, LAW.U(1, n), `les $${n}$ valeurs sont équiprobables`, `{k: Rational(1,${n}) for k in range(1,${n + 1})}`]; },
  () => { const a = ri(1, 7), b = ri(1, 7), p = fr(a, a + b);
    return [`D’une urne contenant $${a}$ boule${a > 1 ? 's' : ''} rouge${a > 1 ? 's' : ''} et $${b}$ verte${b > 1 ? 's' : ''}, on tire une boule ; $X$ vaut $1$ si elle est rouge, $0$ sinon.`, LAW.Ber(fl(p)), 'variable de Bernoulli : $X$ ne prend que les valeurs $0$ et $1$, et $P(X=1)$ est le paramètre', `{1: ${rpy(p)}, 0: 1-${rpy(p)}}`]; },
  () => { const n = ri(3, 10), k = ri(3, 5), p = fr(1, k); return [`Un QCM comporte $${n}$ questions, chacune avec $${k}$ réponses proposées dont une seule est exacte ; on répond au hasard à chaque question. $X$ est le nombre de bonnes réponses.`, LAW.B(n, fl(p)), NB(n, fl(p)), `c41_count(${n},${rpy(p)})`]; },
  () => { const n = ri(3, 10); return [`On lance $${n}$ fois une pièce équilibrée ; $X$ est le nombre de « pile » obtenus.`, LAW.B(n, '\\frac{1}{2}'), NB(n, '\\frac{1}{2}'), `c41_count(${n},Rational(1,2))`]; },
  () => [`On lance une pièce équilibrée jusqu’à obtenir « pile » ; $X$ est le nombre de lancers effectués.`, LAW.G('\\frac{1}{2}'), RANK, 'c41_rank(Rational(1,2))'],
  () => { const p = fr(pick([1, 2, 3, 4, 6, 7, 8, 9]), 10), n = ri(3, 10); return [`À chaque tir, un archer atteint la cible avec la probabilité $${dec(p)}$, indépendamment des autres tirs ; il tire $${n}$ fois. $X$ est le nombre de tirs réussis.`, LAW.B(n, dec(p)), NB(n, dec(p)), `c41_count(${n},${rpy(p)})`]; },
  () => { const p = fr(pick([1, 2, 3, 4, 6, 7, 8, 9]), 10); return [`À chaque tir, un archer atteint la cible avec la probabilité $${dec(p)}$, indépendamment des autres tirs ; il tire jusqu’à l’atteindre. $X$ est le nombre de tirs effectués.`, LAW.G(dec(p)), RANK, `c41_rank(${rpy(p)})`]; },
  () => [`On lance deux dés équilibrés ; $X$ vaut $1$ si les deux numéros sont égaux, $0$ sinon.`, LAW.Ber('\\frac{1}{6}'), 'variable de Bernoulli : $X$ ne prend que les valeurs $0$ et $1$, et $P(X=1)$ est le paramètre', '{1: Rational(1,6), 0: Rational(5,6)}'],
];

export const FAMILIES = [
  { id: '41.G1', c: 41, l: 1, t: 'Espérance et variance des lois usuelles', make() {
    const [tex, py, E, V, S, note = ''] = usual(), w = pick(['E', 'V', 'V']), [f, work, v] = w === 'E' ? E : V;
    return { q: `$${follows('X', tex)}$ : $${w}(X)$`, a: `${eqs(`${w}(X)`, f, work || f, S(v))}${w === 'V' ? note : ''}`,
      h: 'formulaire : uniforme sur $\\llbracket 1,n\\rrbracket$ : $\\frac{n+1}{2}$, $\\frac{n^2-1}{12}$ (sur $\\llbracket a,b\\rrbracket$ : milieu $\\frac{a+b}{2}$, variance de $\\llbracket 1,b-a+1\\rrbracket$) ; Bernoulli : $p$, $p(1-p)$ ; binomiale : $np$, $np(1-p)$ ; géométrique : $\\frac1p$, $\\frac{1-p}{p^2}$ ; Poisson : $\\lambda$, $\\lambda$',
      chk: val(`ANS-c41_${w}(${py})`) };
  } },

  { id: '41.G2', c: 41, l: 1, t: 'Loi binomiale : probabilités', make() {
    const p = fr(...pick([[1, 2], [1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [1, 5], [1, 6]])), q = rsub(ONE, p), n = ri(2, p[1] === 2 ? 6 : p[1] === 3 ? 4 : 3);
    const X = follows('X', LAW.B(n, fl(p))), t = pick([0, 0, 0, 0, 1, 1, 2, 3, 4]), pm = k => rmul(R(binom(n, k)), rmul(rpow(p, k), rpow(q, n - k)));
    const law = PB(n, p), hb = '$P(X=k)=\\binom{n}{k}p^k(1-p)^{n-k}$';
    if (t === 0) {
      const k = ri(0, n), b = binom(n, k);
      return { q: `$${X}$ : $P(X=${k})$`, a: eqs(`P(X=${k})`, times(b === 1 ? '' : k === 1 || k === n - 1 ? String(b) : `\\binom{${n}}{${k}}`, pwr(fl(p), k), pwr(fl(q), n - k)), fl(pm(k))), h: hb,
        chk: val(`ANS-c41_P(${law},lambda k: k==${k})`) };
    }
    if (t === 1) return { q: `$${X}$ : $P(X\\geqslant 1)$`, a: eqs('P(X\\geqslant 1)', `1-${pwr(fl(q), n)}`, fl(rsub(ONE, pm(0)))), h: 'passer au contraire : $1-P(X=0)=1-(1-p)^n$', chk: val(`ANS-c41_P(${law},lambda k: k>=1)`) };
    if (t === 2) return { q: `$${X}$ : $P(X\\leqslant 1)$`, a: eqs('P(X\\leqslant 1)', `${pwr(fl(q), n)}+${times(String(n), fl(p), pwr(fl(q), n - 1))}`, fl(radd(pm(0), pm(1)))), h: `$P(X=0)+P(X=1)$, avec ${hb}`,
      chk: val(`ANS-c41_P(${law},lambda k: k<=1)`) };
    if (t === 3) return { q: `$${X}$ : $P(X<${n})$`, a: eqs(`P(X<${n})`, `1-${pwr(fl(p), n)}`, fl(rsub(ONE, pm(n)))), h: 'passer au contraire : $1-P(X=n)=1-p^n$', chk: val(`ANS-c41_P(${law},lambda k: k<${n})`) };
    return { q: `$${X}$ : $P(X\\geqslant ${n - 1})$`, a: eqs(`P(X\\geqslant ${n - 1})`, `${times(String(n), pwr(fl(p), n - 1), fl(q))}+${pwr(fl(p), n)}`, fl(radd(pm(n - 1), pm(n)))), h: `$P(X=n-1)+P(X=n)$, avec ${hb}`,
      chk: val(`ANS-c41_P(${law},lambda k: k>=${n - 1})`) };
  } },

  { id: '41.G3', c: 41, l: 1, t: 'Loi géométrique : probabilités, absence de mémoire', make() {
    const { p, q, S } = proba(ri(0, 3) === 0, [[1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [1, 5], [1, 6], [2, 5]]), X = follows('X', LAW.G(S(p))), law = PG(p);
    const t = pick([0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5]), k = ri(t === 0 ? 2 : 1, p[1] > 4 ? 3 : 4), hq = '$P(X>k)=(1-p)^k$ : les $k$ premières épreuves sont des échecs';
    if (t === 0) return { q: `$${X}$ : $P(X=${k})$`, a: eqs(`P(X=${k})`, times(pwr(S(q), k - 1), S(p)), S(rmul(rpow(q, k - 1), p))), h: '$P(X=k)=(1-p)^{k-1}p$ : $k-1$ échecs puis un succès',
      chk: val(`ANS-c41_P(${law},lambda k: k==${k})`) };
    if (t === 1) return { q: `$${X}$ : $P(X>${k})$`, a: eqs(`P(X>${k})`, pwr(S(q), k), S(rpow(q, k))), h: hq, chk: val(`ANS-c41_P(${law},lambda k: k>${k})`) };
    if (t === 2) return { q: `$${X}$ : $P(X\\leqslant ${k})$`, a: eqs(`P(X\\leqslant ${k})`, `1-${pwr(S(q), k)}`, S(rsub(ONE, rpow(q, k)))), h: `passer au contraire ; ${hq}`, chk: val(`ANS-c41_P(${law},lambda k: k<=${k})`) };
    if (t === 3) { const j = k + 1; return { q: `$${X}$ : $P(X\\geqslant ${j})$`, a: eqs(`P(X\\geqslant ${j})`, `P(X>${k})`, pwr(S(q), k), S(rpow(q, k))), h: hq, chk: val(`ANS-c41_P(${law},lambda k: k>=${j})`) }; }
    const m = ri(2, 9);
    if (t === 4) return { q: `$${X}$ : $P_{(X>${m})}(X>${m + k})$`, a: `${eqs(`P(X>${k})`, pwr(S(q), k), S(rpow(q, k)))} (absence de mémoire)`,
      h: 'absence de mémoire : sachant $X>m$, tout recommence ; $P_{(X>m)}(X>m+k)=P(X>k)$', chk: val(`ANS-c41_P(${law},lambda k: k>${m + k})/c41_P(${law},lambda k: k>${m})`) };
    return { q: `$${X}$ : $P_{(X>${m})}(X=${m + k})$`, a: `${eqs(`P(X=${k})`, times(pwr(S(q), k - 1), S(p)), S(rmul(rpow(q, k - 1), p)))} (absence de mémoire)`,
      h: 'absence de mémoire : sachant $X>m$, tout recommence ; $P_{(X>m)}(X=m+k)=P(X=k)$', chk: val(`ANS-c41_P(${law},lambda k: k==${m + k})/c41_P(${law},lambda k: k>${m})`) };
  } },

  { id: '41.G4', c: 41, l: 1, t: 'Loi de Poisson : probabilités', make() {
    const l = fr(...pick(LAMBDA)), X = follows('X', LAW.P(ltex(l))), law = PP(l), t = pick([0, 0, 0, 0, 1, 2, 2, 3, 4, 5, 5]);
    const c = k => rdiv(rpow(l, k), R(fact(k))), hp = '$P(X=k)=e^{-\\lambda}\\,\\frac{\\lambda^k}{k!}$', e = expo(l);
    if (t === 0) {
      const k = ri(0, l[1] === 1 ? 4 : 3);
      return { q: `$${X}$ : $P(X=${k})$`, a: eqs(`P(X=${k})`, ...(k < 2 || l[1] > 1 ? [] : [`\\frac{${l[0]}^{${k}}}{${k}!}${e}`]), ce(c(k), l)), h: hp, chk: val(`ANS-c41_P(${law},lambda k: k==${k})`) };
    }
    if (t === 1) return { q: `$${X}$ : $P(X\\geqslant 1)$`, a: eqs('P(X\\geqslant 1)', '1-P(X=0)', `1-${e}`), h: `passer au contraire ; ${hp}`, chk: val(`ANS-c41_P(${law},lambda k: k>=1)`) };
    const s1 = radd(ONE, l), s2 = radd(s1, c(2));
    if (t === 2) return { q: `$${X}$ : $P(X\\leqslant 1)$`, a: eqs('P(X\\leqslant 1)', `\\left(1+${ltex(l)}\\right)${e}`, ce(s1, l)), h: `$P(X=0)+P(X=1)$, avec ${hp}`, chk: val(`ANS-c41_P(${law},lambda k: k<=1)`) };
    if (t === 3) return { q: `$${X}$ : $P(X\\geqslant 2)$`, a: eqs('P(X\\geqslant 2)', `1-\\left(1+${ltex(l)}\\right)${e}`, `1-${ce(s1, l)}`), h: `passer au contraire : $1-P(X=0)-P(X=1)$, avec ${hp}`, chk: val(`ANS-c41_P(${law},lambda k: k>=2)`) };
    if (t === 4) return { q: `$${X}$ : $P(X\\leqslant 2)$`, a: eqs('P(X\\leqslant 2)', ...(l[1] > 1 ? [] : [`\\left(1+${l[0]}+\\frac{${l[0]}^2}{2}\\right)${e}`]), ce(s2, l)), h: `$P(X=0)+P(X=1)+P(X=2)$, avec ${hp}`,
      chk: val(`ANS-c41_P(${law},lambda k: k<=2)`) };
    const k = ri(0, 4), L = fr(...pick([[1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [6, 1], [1, 2], [3, 2], [5, 2]]));
    return { q: `$${follows('X', LAW.P(ltex(L)))}$ : $\\frac{P(X=${k + 1})}{P(X=${k})}$`, a: eqs(`\\frac{\\lambda}{${k + 1}}`, fl(rdiv(L, R(k + 1)))), h: `simplifier le quotient de deux termes consécutifs : ${hp}`,
      chk: val(`ANS-c41_P(${PP(L)},lambda k: k==${k + 1})/c41_P(${PP(L)},lambda k: k==${k})`) };
  } },

  { id: '41.G5', c: 41, l: 1, t: 'Reconnaître une loi usuelle et ses paramètres', k: 'Donner la loi de $X$.', make() {
    const [q, tex, why, model] = pick(SITUATIONS)();
    return { q, a: `$${follows('X', tex)}$ : ${why}`, h: 'nombre de succès en $n$ épreuves indépendantes : binomiale ; rang du premier succès : géométrique ; valeurs équiprobables : uniforme ; valeurs $0$ et $1$ : Bernoulli',
      chk: { k: 'txt', f: `lambda ANS: c41_same(ANS, tex, ${model}, 'X')` } };
  } },

  { id: '41.G6', c: 41, l: 1, t: 'Retrouver les paramètres d’une loi usuelle', make() {
    const t = pick([0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 4]);
    if (t === 0) {
      // binomial: n and p from the expectation and the variance
      const [n, p] = until(() => [ri(2, 24), fr(...pick(FR))], ([n, p]) => (n * p[0]) % p[1] === 0 && n * p[0] / p[1] <= 12), q = rsub(ONE, p), e = n * p[0] / p[1], v = rmul(R(e), q);
      return { q: `$X$ suit une loi binomiale, $E(X)=${e}$ et $V(X)=${fl(v)}$ : ses paramètres $n$ et $p$`, a: `$n=${n}$ et $p=${fl(p)}$, car $1-p=\\frac{V(X)}{E(X)}=${fl(q)}$ puis $n=\\frac{E(X)}{p}$`,
        h: '$E(X)=np$ et $V(X)=np(1-p)$ : le quotient $\\frac{V(X)}{E(X)}$ donne $1-p$',
        chk: { k: 'vals', f: `lambda ANS: [c41_E(('B',int(ANS[0]),ANS[1]))-${e}, c41_V(('B',int(ANS[0]),ANS[1]))-${rpy(v)}, ANS[0]>0, ANS[1]>0, ANS[1]<1]` } };
    }
    if (t === 1) {
      // geometric: p from the expectation or from P(X > 1)
      if (ri(0, 1)) {
        const m = fr(...pick([[2, 1], [3, 1], [4, 1], [5, 1], [10, 1], [3, 2], [5, 2], [4, 3], [5, 4], [20, 1]])), p = rdiv(ONE, m);
        return { q: `$X$ suit une loi géométrique et $E(X)=${fl(m)}$ : son paramètre $p$`, a: `$p=${fl(p)}$, car $E(X)=\\frac{1}{p}$`, h: 'pour une loi géométrique, $E(X)=\\frac{1}{p}$', chk: val(`c41_E(('G',ANS))-${rpy(m)}, ANS>0, ANS<1`) };
      }
      const { p, q, S } = proba(), k = ri(1, 2), qk = rpow(q, k);
      return { q: `$X$ suit une loi géométrique et $P(X>${k})=${S(qk)}$ : son paramètre $p$`, a: `$p=${S(p)}$, car $P(X>${k})=${k === 1 ? '1-p' : `(1-p)^{${k}}`}$`, h: '$P(X>k)=(1-p)^k$', chk: val(`c41_P(('G',ANS),lambda k: k>${k})-${rpy(qk)}, ANS>0, ANS<1`) };
    }
    if (t === 2) {
      // Poisson: lambda from P(X = 0), or from two consecutive probabilities
      const u = ri(0, 2);
      if (u === 0) { const l = fr(...pick([[1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [1, 2], [3, 2], [5, 2]])); return { q: `$X$ suit une loi de Poisson et $P(X=0)=${expo(l)}$ : son paramètre $\\lambda$`, a: `$\\lambda=${fl(l)}$, car $P(X=0)=e^{-\\lambda}$`, h: '$P(X=0)=e^{-\\lambda}$',
        chk: val(`c41_P(('P',ANS),lambda k: k==0)-exp(-${rpy(l)}), ANS>0`) }; }
      const k = ri(0, 4), r = pick([1, 1, 2, 3, 1, 2]), d = r === 1 ? 1 : pick([1, 1, k + 1]), l = fr(r * (k + 1), d), rt = fr(r, d);
      return { q: `$X$ suit une loi de Poisson et $P(X=${k + 1})=${rt[1] === 1 ? (rt[0] === 1 ? '' : rt[0]) : fl(rt)}\\,P(X=${k})$`.replace('=\\,', '=') + ' : son paramètre $\\lambda$',
        a: `$\\lambda=${fl(l)}$, car $\\frac{P(X=${k + 1})}{P(X=${k})}=\\frac{\\lambda}{${k + 1}}$`, h: 'le quotient de deux probabilités consécutives vaut $\\frac{P(X=k+1)}{P(X=k)}=\\frac{\\lambda}{k+1}$',
        chk: val(`c41_P(('P',ANS),lambda k: k==${k + 1})-${rpy(rt)}*c41_P(('P',ANS),lambda k: k==${k}), ANS>0`) };
    }
    if (t === 3) {
      // uniform on [[1, n]]: n from the expectation or the variance
      if (ri(0, 1)) { const n = ri(3, 30), m = fr(n + 1, 2); return { q: `$${follows('X', LAW.U(1, 'n'))}$ et $E(X)=${fl(m)}$ : $n$`, a: `$n=${n}$, car $E(X)=\\frac{n+1}{2}$`, h: 'pour la loi uniforme sur $\\llbracket 1,n\\rrbracket$, $E(X)=\\frac{n+1}{2}$',
        chk: val(`c41_E(('U',1,int(ANS)))-${rpy(m)}`) }; }
      const n = pick([2, 3, 4, 5, 7, 9, 11, 13]), v = fr(n * n - 1, 12);
      return { q: `$${follows('X', LAW.U(1, 'n'))}$ et $V(X)=${fl(v)}$ : $n$`, a: `$n=${n}$, car $V(X)=\\frac{n^2-1}{12}$ donne $n^2=${n * n}$`, h: 'pour la loi uniforme sur $\\llbracket 1,n\\rrbracket$, $V(X)=\\frac{n^2-1}{12}$',
        chk: val(`c41_V(('U',1,int(ANS)))-${rpy(v)}`) };
    }
    // binomial with n known: p from P(X = 0)
    const [n, p] = pick([[2, [1, 2]], [2, [1, 3]], [2, [2, 3]], [2, [1, 4]], [2, [3, 4]], [3, [1, 2]], [3, [1, 3]], [3, [2, 3]], [4, [1, 2]], [4, [1, 3]], [2, [1, 5]], [2, [2, 5]], [3, [1, 4]]]), q = rsub(ONE, fr(...p));
    return { q: `$${follows('X', LAW.B(n, 'p'))}$ et $P(X=0)=${fl(rpow(q, n))}$ : $p$`, a: `$p=${fl(fr(...p))}$, car $P(X=0)=(1-p)^{${n}}$ donne $1-p=${fl(q)}$`, h: '$P(X=0)=(1-p)^n$',
      chk: val(`c41_P(('B',${n},ANS),lambda k: k==0)-${rpy(rpow(q, n))}, ANS>0, ANS<1`) };
  } },

  { id: '41.G7', c: 41, l: 1, t: 'Stabilité et transformations des lois usuelles', make() {
    const t = pick([0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 7]), { p, q, S } = proba(), same = (name, model) => ({ k: 'txt', f: `lambda ANS: c41_same(ANS, tex, ${model}, r'${name}')` });
    const ind = '$X$ et $Y$ indépendantes';
    if (t === 0) {
      const n = ri(2, 6), m = ri(2, 6);
      return { q: `${ind}, $${follows('X', LAW.B(n, S(p)))}$ et $${follows('Y', LAW.B(m, S(p)))}$ : loi de $X+Y$`, a: `$${follows('X+Y', LAW.B(n + m, S(p)))}$ : on compte les succès de $${n}+${m}$ épreuves indépendantes de même probabilité de succès`,
        h: 'même paramètre $p$ : les nombres d’épreuves s’ajoutent', chk: same('X+Y', `c41_conv(${PB(n, p)},${PB(m, p)})`) };
    }
    if (t === 1) {
      const l = fr(...pick(LAMBDA)), m = fr(...pick(LAMBDA));
      return { q: `${ind}, $${follows('X', LAW.P(fl(l)))}$ et $${follows('Y', LAW.P(fl(m)))}$ : loi de $X+Y$`, a: `$${follows('X+Y', LAW.P(fl(radd(l, m))))}$ : les paramètres s’ajoutent`,
        h: 'une somme de variables de Poisson indépendantes suit une loi de Poisson', chk: same('X+Y', `c41_conv(${PP(l)},${PP(m)})`) };
    }
    if (t === 2) {
      const n = ri(2, 9);
      return { q: `$${follows('X', LAW.B(n, S(p)))}$ : loi de $${n}-X$`, a: `$${follows(`${n}-X`, LAW.B(n, S(q)))}$ : $${n}-X$ compte les échecs, de probabilité $${S(q)}$`, h: 'si $X$ compte les succès, $n-X$ compte les échecs',
        chk: same(`${n}-X`, `c41_map(${PB(n, p)},lambda k: ${n}-k)`) };
    }
    if (t === 3) {
      const n = ri(3, 9);
      return { q: `$X_1,\\dots,X_{${n}}$ sont indépendantes, de même loi $\\mathcal{B}(${S(p)})$ : loi de $S=X_1+\\dots+X_{${n}}$`, a: `$${follows('S', LAW.B(n, S(p)))}$ : $S$ compte les succès de $${n}$ épreuves de Bernoulli indépendantes`,
        h: 'une somme de $n$ variables de Bernoulli indépendantes de même paramètre $p$ suit la loi $\\mathcal{B}(n,p)$', chk: same('S', `c41_conv(${Array(n).fill(PBer(p)).join(',')})`) };
    }
    if (t === 4) {
      const n = ri(3, 12), c = until(() => ri(-5, 9), c => c !== 0);
      if (ri(0, 1)) { const Y = `X${c > 0 ? '+' : '-'}${Math.abs(c)}`; return { q: `$${follows('X', LAW.U(1, n))}$ : loi de $${Y}$`, a: `$${follows(Y, LAW.U(1 + c, n + c))}$ : les valeurs sont translatées, elles restent équiprobables`, h: 'translater les valeurs extrêmes ; l’équiprobabilité est conservée',
        chk: same(Y, `c41_map(${PU(1, n)},lambda k: k+(${c}))`) }; }
      return { q: `$${follows('X', LAW.U(1, n))}$ : loi de $${n + 1}-X$`, a: `$${follows(`${n + 1}-X`, LAW.U(1, n))}$ : $k\\mapsto ${n + 1}-k$ échange les valeurs $1,\\dots,${n}$`, h: 'quelles valeurs prend la nouvelle variable ? Elles restent équiprobables',
        chk: same(`${n + 1}-X`, `c41_map(${PU(1, n)},lambda k: ${n + 1}-k)`) };
    }
    if (t === 5) {
      const n = ri(2, 5), m = ri(2, 5), k = ri(2, 5);
      return { q: `$X$, $Y$ et $Z$ sont indépendantes, de lois $\\mathcal{B}(${n},${S(p)})$, $\\mathcal{B}(${m},${S(p)})$ et $\\mathcal{B}(${k},${S(p)})$ : loi de $X+Y+Z$`, a: `$${follows('X+Y+Z', LAW.B(n + m + k, S(p)))}$ : même paramètre $p$, les nombres d’épreuves s’ajoutent`,
        h: 'même paramètre $p$ : les nombres d’épreuves s’ajoutent', chk: same('X+Y+Z', `c41_conv(${PB(n, p)},${PB(m, p)},${PB(k, p)})`) };
    }
    if (t === 6) return { q: `$${follows('X', LAW.Ber(S(p)))}$ : loi de $1-X$`, a: `$${follows('1-X', LAW.Ber(S(q)))}$ : $1-X$ vaut $1$ quand $X$ vaut $0$`, h: '$1-X$ ne prend que les valeurs $0$ et $1$ : c’est une variable de Bernoulli',
      chk: same('1-X', `c41_map(${PBer(p)},lambda k: 1-k)`) };
    const p1 = fr(...pick(FR)), p2 = fr(...pick(FR));
    return { q: `${ind}, $${follows('X', LAW.Ber(fl(p1)))}$ et $${follows('Y', LAW.Ber(fl(p2)))}$ : loi de $XY$`, a: `$${follows('XY', LAW.Ber(fl(rmul(p1, p2))))}$ : $XY$ vaut $1$ quand $X=1$ et $Y=1$, de probabilité $${fl(p1)}\\times ${fl(p2)}$`,
      h: '$XY$ ne prend que les valeurs $0$ et $1$ : c’est une variable de Bernoulli, de paramètre $P(X=1,\\,Y=1)$', chk: same('XY', `c41_conv(${PBer(p1)},${PBer(p2)},g=lambda x,y: x*y)`) };
  } },

  { id: '41.G8', c: 41, l: 1, t: 'Loi uniforme : probabilités', make() {
    const t = pick([0, 0, 1, 2, 2, 3, 3, 4, 5]), n = ri(5, 20), X = follows('X', LAW.U(1, n)), law = PU(1, n), hc = 'loi uniforme : nombre de valeurs favorables divisé par le nombre de valeurs';
    const cnt = (c, expr = `\\frac{${c}}{${n}}`) => [expr, fl(fr(c, n))];
    if (t === 0) { const k = ri(2, n - 2); return { q: `$${X}$ : $P(X\\leqslant ${k})$`, a: eqs(`P(X\\leqslant ${k})`, ...cnt(k)), h: hc, chk: val(`ANS-c41_P(${law},lambda k: k<=${k})`) }; }
    if (t === 1) { const k = ri(2, n - 2); return { q: `$${X}$ : $P(X>${k})$`, a: eqs(`P(X>${k})`, ...cnt(n - k)), h: hc, chk: val(`ANS-c41_P(${law},lambda k: k>${k})`) }; }
    if (t === 2) { const [a, b] = until(() => [ri(2, n - 1), ri(2, n - 1)], ([a, b]) => a < b); return { q: `$${X}$ : $P(${a}\\leqslant X\\leqslant ${b})$`, a: eqs(`P(${a}\\leqslant X\\leqslant ${b})`, ...cnt(b - a + 1)),
      h: `${hc} ; de $a$ à $b$ il y a $b-a+1$ entiers`, chk: val(`ANS-c41_P(${law},lambda k: ${a}<=k<=${b})`) }; }
    if (t === 3) { const d = pick([2, 2, 3, 3, 4, 5]), word = d === 2 ? 'pair' : `multiple de $${d}$`; return { q: `$${X}$ : probabilité que $X$ soit ${word}`, a: `${eqs(...cnt(Math.floor(n / d)))} : il y a $${Math.floor(n / d)}$ ${d === 2 ? 'entiers pairs' : `multiples de $${d}$`} entre $1$ et $${n}$`,
      h: hc, chk: val(`ANS-c41_P(${law},lambda k: k%${d}==0)`) }; }
    if (t === 4) { const c = pick([4, 9, 16, 10, 20, 30, 50].filter(c => c < n * n)), r = Math.floor(Math.sqrt(c)); return { q: `$${X}$ : $P(X^2\\leqslant ${c})$`, a: eqs(`P(X\\leqslant ${r})`, ...cnt(r)), h: `${hc} ; traduire la condition sur $X$`,
      chk: val(`ANS-c41_P(${law},lambda k: k*k<=${c})`) }; }
    const m = ri(3, 9), k = ri(1, m - 1), N = 2 * m + 1;
    return { q: `$${follows('X', LAW.U(-m, m))}$ : $P(|X|\\leqslant ${k})$`, a: eqs(`P(|X|\\leqslant ${k})`, `\\frac{${2 * k + 1}}{${N}}`, fl(fr(2 * k + 1, N))), h: `${hc} ; de $-m$ à $m$ il y a $2m+1$ entiers`,
      chk: val(`ANS-c41_P(${PU(-m, m)},lambda k: abs(k)<=${k})`) };
  } },

  { id: '41.G9', c: 41, l: 2, t: 'Moments d’ordre 2 : $E(X^2)$, $E(X(X-1))$', make() {
    const t = pick([0, 0, 1, 1, 1, 2, 2, 3, 4]), hk = '$E(X^2)=V(X)+E(X)^2$ (König-Huygens), avec le formulaire';
    if (t === 0) {
      const l = fr(...pick([[1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [6, 1], [1, 2], [3, 2]])), X = follows('X', LAW.P(fl(l))), l2 = rmul(l, l);
      return ri(0, 1)
        ? { q: `$${X}$ : $E(X^2)$`, a: eqs('E(X^2)', 'V(X)+E(X)^2', `${fl(l)}+${fl(l2)}`, fl(radd(l, l2))), h: hk, chk: val(`ANS-c41_E(${PP(l)},lambda k: k**2)`) }
        : { q: `$${X}$ : $E(X(X-1))$`, a: eqs('E(X(X-1))', 'E(X^2)-E(X)', '\\lambda^2', fl(l2)), h: '$E(X(X-1))=E(X^2)-E(X)$, avec $E(X^2)=V(X)+E(X)^2$', chk: val(`ANS-c41_E(${PP(l)},lambda k: k*(k-1))`) };
    }
    if (t === 1) {
      const [n, pr] = pick([[4, [1, 2]], [9, [1, 3]], [6, [1, 3]], [10, [1, 2]], [8, [1, 4]], [5, [1, 5]], [4, [1, 4]], [12, [1, 3]], [16, [1, 4]], [3, [1, 3]], [6, [1, 2]], [8, [1, 2]], [6, [2, 3]], [10, [1, 5]], [9, [2, 3]]]);
      const p = fr(...pr), q = rsub(ONE, p), e = rmul(R(n), p), v = rmul(e, q), X = follows('X', LAW.B(n, fl(p)));
      return ri(0, 2)
        ? { q: `$${X}$ : $E(X^2)$`, a: eqs('E(X^2)', 'V(X)+E(X)^2', `${fl(v)}+${par(e)}^2`, fl(radd(v, rmul(e, e)))), h: hk, chk: val(`ANS-c41_E(${PB(n, p)},lambda k: k**2)`) }
        : { q: `$${X}$ : $E(X(X-1))$`, a: eqs('E(X(X-1))', 'n(n-1)p^2', `${n}\\times ${n - 1}\\times ${pwr(fl(p), 2)}`, fl(rmul(R(n * (n - 1)), rmul(p, p)))), h: '$E(X(X-1))=E(X^2)-E(X)=V(X)+E(X)^2-E(X)$',
          chk: val(`ANS-c41_E(${PB(n, p)},lambda k: k*(k-1))`) };
    }
    if (t === 2) {
      const p = fr(...pick([[1, 2], [1, 3], [1, 4], [2, 3], [1, 5], [3, 4], [2, 5], [1, 10]])), q = rsub(ONE, p), v = rdiv(q, rmul(p, p)), e = rdiv(ONE, p);
      return { q: `$${follows('X', LAW.G(fl(p)))}$ : $E(X^2)$`, a: eqs('E(X^2)', 'V(X)+E(X)^2', `${fl(v)}+${fl(rmul(e, e))}`, fl(radd(v, rmul(e, e)))), h: `${hk} : $E(X)=\\frac1p$ et $V(X)=\\frac{1-p}{p^2}$`,
        chk: val(`ANS-c41_E(${PG(p)},lambda k: k**2)`) };
    }
    if (t === 3) {
      const n = ri(2, 9), e = fr(n + 1, 2), v = fr(n * n - 1, 12);
      return { q: `$${follows('X', LAW.U(1, n))}$ : $E(X^2)$`, a: `${eqs('E(X^2)', 'V(X)+E(X)^2', `${fl(v)}+${fl(rmul(e, e))}`, fl(radd(v, rmul(e, e))))} (ou $\\frac{(n+1)(2n+1)}{6}$)`, h: `${hk}, ou somme des carrés : $1^2+\\dots+n^2=\\frac{n(n+1)(2n+1)}{6}$`,
        chk: val(`ANS-c41_E(${PU(1, n)},lambda k: k**2)`) };
    }
    const { p, q, S } = proba(), k = ri(2, 5);
    return { q: `$${follows('X', LAW.Ber(S(p)))}$ : $E(X^{${k}})$`, a: `$E(X^{${k}})=${S(p)}$ : $X$ ne prend que les valeurs $0$ et $1$, donc $X^{${k}}=X$`, h: 'pour une variable de Bernoulli, $X^k=X$', chk: val(`ANS-c41_E(${PBer(p)},lambda k: k**${k})`) };
  } },

  { id: '41.G10', c: 41, l: 2, t: 'Valeur la plus probable d’une loi binomiale ou de Poisson', k: 'Donner la ou les valeurs de $k$ pour lesquelles $P(X=k)$ est maximale.', make() {
    const mode = (x, top) => (x[1] === 1 ? (x[0] > top ? [top] : x[0] === 0 ? [0] : [x[0] - 1, x[0]]) : [Math.floor(x[0] / x[1])]);
    const show = m => m.map(k => `$k=${k}$`).join(' et ');
    if (ri(0, 2)) {
      const p = fr(...pick(FR)), n = ri(3, 14), x = rmul(R(n + 1), p), m = mode(x, n);
      return { q: `$${follows('X', LAW.B(n, fl(p)))}$`, a: `${show(m)} : $(n+1)p=${fl(x)}$${x[1] === 1 ? ' est entier, il y a deux valeurs' : `, de partie entière $${m[0]}$`}`,
        h: 'comparer $\\frac{P(X=k+1)}{P(X=k)}=\\frac{(n-k)\\,p}{(k+1)(1-p)}$ à $1$ : les probabilités croissent tant que $k+1\\leqslant(n+1)p$',
        chk: { k: 'txt', f: `lambda ANS: c41_mode(ANS, ${PB(n, p)})` } };
    }
    const l = fr(...pick([[1, 2], [3, 2], [5, 2], [7, 2], [9, 2], [2, 1], [3, 1], [4, 1], [5, 1], [1, 1], [7, 3], [10, 3], [1, 3], [13, 4]])), m = mode(l, 99), d = dec(l), lt = l[1] === 2 ? d : fl(l);
    return { q: `$${follows('X', LAW.P(lt))}$`, a: `${show(m)} : $\\lambda=${lt}$${l[1] === 1 ? ' est entier, il y a deux valeurs' : `, de partie entière $${m[0]}$`}`,
      h: 'comparer $\\frac{P(X=k+1)}{P(X=k)}=\\frac{\\lambda}{k+1}$ à $1$ : les probabilités croissent tant que $k+1\\leqslant\\lambda$',
      chk: { k: 'txt', f: `lambda ANS: c41_mode(ANS, ${PP(l)})` } };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
