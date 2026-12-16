// Chapter 42 — Couples et sommes de variables discrètes (pairs, marginal and conditional laws, independence, law
// of a sum, maximum and minimum: both tracks; generating functions and E(X) = sum of P(X >= n): MP only).
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where
// everything is computed by listing the couples of values or by summing the laws (helpers c42_* of
// tools/chk/ch42.py, which reuse the definitions of the usual laws of tools/chk/ch41.py).
import { ri, pick, until, shuffled } from '../gen.js';
import { binom, rsub, rpow, rsum, rcmp, rpy, dec, ent, LAW, follows, fr, fl, radd, rmul, rdiv, sized } from './lib-proba.js';

const ONE = [1, 1], ZERO = [0, 1], R = k => [k, 1];
// a chain of equal expressions ending with the value, consecutive duplicates removed
const eqs = (...parts) => `$${parts.map(String).filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
const range = (lo, hi) => Array.from({ length: hi - lo + 1 }, (_, i) => lo + i);
const val = expr => ({ k: 'val', f: `lambda ANS: [${expr}]` });
const pw = (s, k) => (k === 1 ? s : `${/^\d+$/.test(s) ? s : `\\left(${s}\\right)`}^{${k}}`);
const FR = [[1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [1, 5], [2, 5]];
const NAMES = { 2: ['X', 'Y'], 3: ['X', 'Y', 'Z'] };

// ---------- joint laws given by a table ----------
// weights W[i][j] over d on xs × ys, shown as decimals or as irreducible fractions
function mk(xs, ys, W, d, decimal) {
  const S = r => (decimal ? dec(r) : fl(r)), B = r => (r[0] < 0 ? `(${S(r)})` : S(r));
  const p = W.map(r => r.map(v => fr(v, d))), row = W.map(r => fr(r.reduce((s, v) => s + v, 0), d)), col = ys.map((_, j) => fr(W.reduce((s, r) => s + r[j], 0), d));
  const tex = `\\begin{array}{c|${'c'.repeat(ys.length)}}&${ys.map(y => `Y=${y}`).join('&')}\\\\\\hline ${xs.map((x, i) => `X=${x}&${p[i].map(S).join('&')}`).join('\\\\')}\\end{array}`;
  const py = `[${xs.map((x, i) => ys.map((y, j) => `((${x},${y}),Rational(${W[i][j]},${d}))`).join(',')).join(',')}]`;
  const E = g => rsum(xs.flatMap((x, i) => ys.map((y, j) => rmul(R(g(x, y)), p[i][j]))));
  return { xs, ys, W, d, p, row, col, S, B, tex, py, E, decimal };
}
// positive weights of sum d, drawn at random
function joint(xs, ys, decimal = ri(0, 1) === 1) {
  const n = xs.length * ys.length, d = decimal ? (n > 4 ? pick([10, 20]) : 10) : pick(n > 4 ? [12, 16] : [6, 8, 12]);
  const cuts = shuffled(range(1, d - 1)).slice(0, n - 1).sort((a, b) => a - b), w = [...cuts, d].map((v, i) => v - (i ? cuts[i - 1] : 0));
  return mk(xs, ys, xs.map((_, i) => ys.map((_, j) => w[i * ys.length + j])), d, decimal);
}
// the table of two independent variables: products of the weights of two marginal laws
function product(xs, ys, decimal = ri(0, 1) === 1) {
  const split = (k, d) => { const c = shuffled(range(1, d - 1)).slice(0, k - 1).sort((a, b) => a - b); return [...c, d].map((v, i) => v - (i ? c[i - 1] : 0)); };
  const da = pick(decimal ? [2, 5, 10] : [2, 3, 4]), db = pick((decimal ? [2, 5, 10] : [2, 3, 4]).filter(v => v >= ys.length));
  const a = split(xs.length, da), b = split(ys.length, db);
  return mk(xs, ys, a.map(u => b.map(v => u * v)), da * db, decimal);
}
const independent = J => J.W.every((r, i) => r.every((v, j) => rcmp(J.p[i][j], rmul(J.row[i], J.col[j])) === 0));
const XS = () => pick([[0, 1], [0, 1], [1, 2], [-1, 1]]), YS = () => pick([[0, 1], [0, 1, 2], [1, 2, 3], [0, 1, 2]]);

// ---------- usual finite laws, for sums, maxima and minima ----------
// [LaTeX, Python tuple, values, k -> probability]
const UNI = (a, b) => [LAW.U(a, b), `('U',${a},${b})`, range(a, b), () => fr(1, b - a + 1)];
const BER = p => [LAW.Ber(fl(p)), `('Ber',${rpy(p)})`, [0, 1], k => (k ? p : rsub(ONE, p))];
const BIN = (n, p) => [LAW.B(n, fl(p)), `('B',${n},${rpy(p)})`, range(0, n), k => rmul(R(binom(n, k)), rmul(rpow(p, k), rpow(rsub(ONE, p), n - k)))];
const small = () => pick([() => UNI(1, ri(3, 5)), () => UNI(1, ri(3, 5)), () => UNI(0, ri(2, 3)), () => BER(fr(...pick([[1, 2], [1, 3], [1, 4], [2, 3]]))), () => BIN(2, fr(...pick([[1, 2], [1, 3]]))), () => BIN(3, [1, 2])])();
const PG = p => `('G',${rpy(p)})`;

// ---------- generating functions (MP) ----------
// q + p t with rational coefficients: "\frac{2}{3}+\frac{1}{3}t"
const affine = p => `${fl(rsub(ONE, p))}+${fl(p)}t`;
const gExp = l => (l === 1 ? 'e^{t-1}' : `e^{${l}(t-1)}`);
const gGeo = ([a, b]) => `\\frac{${a === 1 ? '' : a}t}{${b}-${b - a === 1 ? '' : b - a}t}`;       // p t / (1 - (1-p) t), with p = a/b
const gUni = n => `\\frac{${range(1, n).map(k => (k === 1 ? 't' : `t^{${k}}`)).join('+')}}{${n}}`;
const Q = p => `Rational(${p[0]},${p[1]})`;

export const FAMILIES = [
  { id: '42.G1', c: 42, l: 1, t: 'Loi marginale à partir de la loi conjointe', make() {
    const J = joint(XS(), YS()), onX = ri(0, 1), i = ri(0, (onX ? J.xs : J.ys).length - 1);
    const cells = onX ? J.p[i] : J.p.map(r => r[i]), v = onX ? J.row[i] : J.col[i], name = onX ? `P(X=${J.xs[i]})` : `P(Y=${J.ys[i]})`;
    return { q: `$${J.tex}$ : $${name}$`, a: eqs(name, cells.map(J.S).join('+'), J.S(v)), h: `additionner les probabilités de la ${onX ? 'ligne' : 'colonne'} correspondante`,
      chk: val(`ANS-c42_P(${J.py},lambda x,y: ${onX ? `x==${J.xs[i]}` : `y==${J.ys[i]}`})`) };
  } },

  { id: '42.G2', c: 42, l: 1, t: 'Loi conditionnelle à partir de la loi conjointe', make() {
    const J = joint(XS(), YS()), i = ri(0, J.xs.length - 1), j = ri(0, J.ys.length - 1), x = J.xs[i], y = J.ys[j], givenX = ri(0, 1);
    const m = givenX ? J.row[i] : J.col[j], name = givenX ? `P_{(X=${x})}(Y=${y})` : `P_{(Y=${y})}(X=${x})`;
    return { q: `$${J.tex}$ : $${name}$`, a: eqs(name, `\\frac{${J.S(J.p[i][j])}}{${J.S(m)}}`, fl(rdiv(J.p[i][j], m))),
      h: `diviser la probabilité de la case par celle de la ${givenX ? 'ligne $X' : 'colonne $Y'}=${givenX ? x : y}$, qui porte la condition`,
      chk: val(`ANS-c42_P(${J.py},lambda x,y: x==${x} and y==${y})/c42_P(${J.py},lambda x,y: ${givenX ? `x==${x}` : `y==${y}`})`) };
  } },

  { id: '42.G3', c: 42, l: 1, t: 'Indépendance à partir de la loi conjointe', k: 'Les variables $X$ et $Y$ sont-elles indépendantes ?', make() {
    const t = pick(['ind', 'ind', 'ind', 'no', 'no', 'near', 'zero']), xs = pick([[0, 1], [0, 1], [1, 2]]), ys = pick([[0, 1], [0, 1], [0, 1, 2]]);
    const J = until(() => {
      if (t === 'ind') return product(xs, ys);
      if (t === 'no') return joint(xs, ys);
      const P = product(xs, ys), W = P.W.map(r => r.slice());
      if (t === 'near') { const i = ri(0, 1), [a, b] = shuffled(range(0, ys.length - 1)); W[i][a]++; W[i][b]--; }      // one unit moved inside a row
      else { const i = ri(0, 1), j = ri(0, ys.length - 1); W[1 - i][j] += W[i][j]; W[i][j] = 0; }                      // a cell emptied into the other row
      return mk(xs, ys, W, P.d, P.decimal);
    }, J => (t === 'ind') === independent(J) && J.W.flat().every(v => v >= 0) && J.W.flat().filter(v => !v).length === (t === 'zero' ? 1 : 0) && J.row.every(r => r[0]) && J.col.every(c => c[0]));
    const { S, xs: X, ys: Y } = J, h = 'comparer chaque case au produit des probabilités marginales de sa ligne et de sa colonne ; une seule case qui diffère suffit pour répondre non';
    const cell = (i, j) => `P(X=${X[i]},Y=${Y[j]})`, marg = (i, j) => `P(X=${X[i]})\\,P(Y=${Y[j]})=${S(J.row[i])}\\times ${S(J.col[j])}=${S(rmul(J.row[i], J.col[j]))}`;
    const chk = { k: 'txt', f: `lambda ANS: c42_indep(ANS, ${J.py})` };
    if (t === 'ind') { const i = ri(0, 1), j = ri(0, Y.length - 1); return { q: `$${J.tex}$`, a: `oui : chaque case est le produit des probabilités marginales, par exemple $${marg(i, j)}=${cell(i, j)}$`, h, chk }; }
    const bad = X.flatMap((_, i) => Y.map((_, j) => [i, j])).filter(([i, j]) => rcmp(J.p[i][j], rmul(J.row[i], J.col[j])) !== 0), [i, j] = bad.find(([i, j]) => !J.W[i][j]) || bad[0];
    return { q: `$${J.tex}$`, a: J.W[i][j] ? `non : $${cell(i, j)}=${S(J.p[i][j])}$, alors que $${marg(i, j)}$` : `non : $${cell(i, j)}=0$, alors que $P(X=${X[i]})$ et $P(Y=${Y[j]})$ ne sont pas nuls`, h, chk };
  } },

  { id: '42.G4', c: 42, l: 1, t: 'Couple de variables indépendantes : probabilité conjointe', make() {
    const t = pick([0, 0, 1, 1, 1, 2]), ind = '$X$ et $Y$ sont indépendantes', hp = 'indépendantes : $P(X=a,Y=b)=P(X=a)\\,P(Y=b)$';
    if (t === 0) {
      const a = ri(1, 9), b = ri(1, 9), [i, j] = pick([[1, 0], [0, 1], [0, 0], [1, 1], [0, 0], [1, 0]]), D = k => dec(fr(k, 10)), pa = i ? a : 10 - a, pb = j ? b : 10 - b;
      return { q: `${ind}, à valeurs dans $\\{0,1\\}$, $P(X=1)=${D(a)}$ et $P(Y=1)=${D(b)}$ : $P(X=${i},Y=${j})$`, a: eqs(`P(X=${i},Y=${j})`, `${D(pa)}\\times ${D(pb)}`, dec(fr(pa * pb, 100))), h: `${hp} ; passer au contraire pour la valeur $0$`,
        chk: val(`ANS-c42_Pn(c42_ind(('Ber',Rational(${a},10)),('Ber',Rational(${b},10))),lambda x,y: x==${i} and y==${j})`) };
    }
    if (t === 1) {
      const geo = () => { const p = fr(...pick([[1, 2], [1, 3], [2, 3], [1, 4]])); return [LAW.G(fl(p)), PG(p), [1, 2, 3], k => rmul(rpow(rsub(ONE, p), k - 1), p)]; };
      const [A, B] = until(() => [pick([small, small, geo])(), pick([small, small, geo])()], ([A, B]) => A[0] !== B[0]), a = pick(A[2]), b = pick(B[2]), pa = A[3](a), pb = B[3](b);
      return { q: `${ind}, $${follows('X', A[0])}$ et $${follows('Y', B[0])}$ : $P(X=${a},Y=${b})$`, a: eqs(`P(X=${a},Y=${b})`, `${fl(pa)}\\times ${fl(pb)}`, fl(rmul(pa, pb))), h: hp,
        chk: val(`ANS-c42_Pn(c42_ind(${A[1]},${B[1]},cut=6),lambda x,y: x==${a} and y==${b})`) };
    }
    const [a, b] = until(() => [ri(1, 9), ri(1, 9)], ([a, b]) => a !== b), D = k => dec(fr(k, 100));
    return { q: `${ind}, $P(X=0)=${dec(fr(a, 10))}$ et $P(X=0,Y=0)=${D(a * b)}$ : $P(Y=0)$`, a: eqs('P(Y=0)', `\\frac{${D(a * b)}}{${dec(fr(a, 10))}}`, dec(fr(b, 10))), h: 'indépendantes : $P(X=0,Y=0)=P(X=0)\\,P(Y=0)$',
      chk: val(`Rational(${a},10)*ANS-Rational(${a * b},100)`) };
  } },

  { id: '42.G5', c: 42, l: 2, t: 'Loi conjointe : $E(XY)$ et covariance', make() {
    const [xs, ys] = pick([[[0, 1], [0, 1]], [[0, 1], [0, 1]], [[-1, 1], [-1, 1]], [[0, 1], [1, 2]], [[1, 2], [0, 1]], [[0, 1], [0, 1, 2]], [[0, 1], [-1, 0, 1]]]);
    const J = joint(xs, ys), { S, B } = J, exy = J.E((x, y) => x * y), ex = J.E(x => x), ey = J.E((x, y) => y), cov = rsub(exy, rmul(ex, ey));
    const hx = xs[0] === 0 && ys[0] === 0 ? '$XY$ est non nul seulement quand $X\\neq0$ et $Y\\neq0$' : '$E(XY)=\\sum xy\\,P(X=x,Y=y)$ (les cases où $xy=0$ ne comptent pas)';
    if (ri(0, 2) === 0) return { q: `$${J.tex}$ : $E(XY)$`, a: `$E(XY)=${S(exy)}$`, h: hx, chk: val(`ANS-c42_E(${J.py},lambda x,y: x*y)`) };
    return { q: `$${J.tex}$ : $\\Cov(X,Y)$`, a: eqs('\\Cov(X,Y)', 'E(XY)-E(X)\\,E(Y)', `${S(exy)}-${B(ex)}\\times ${B(ey)}`, S(cov)), h: `$\\Cov(X,Y)=E(XY)-E(X)\\,E(Y)$ ; ${hx}`,
      chk: val(`ANS-c42_cov(${J.py})`) };
  } },

  { id: '42.G6', c: 42, l: 1, t: 'Loi d’une somme de deux variables indépendantes', make() {
    const ind = '$X$ et $Y$ sont indépendantes';
    const [A, B, s, terms] = until(() => {
      const A = small(), B = small(), s = ri(A[2][0] + B[2][0], A[2][A[2].length - 1] + B[2][B[2].length - 1]);
      return [A, B, s, A[2].filter(i => B[2].includes(s - i)).map(i => [A[3](i), B[3](s - i)])];
    }, ([A, B, , terms]) => terms.length >= 2 && !(A[2].length === 2 && B[2].length === 2));
    const v = rsum(terms.map(([p, q]) => rmul(p, q))), J = `c42_ind(${A[1]},${B[1]})`, both0 = A[2][0] === 0 && B[2][0] === 0;
    if (both0 && ri(0, 2) === 0) {
      const a0 = A[3](0), b0 = B[3](0), r = rsub(ONE, rmul(rsub(ONE, a0), rsub(ONE, b0)));
      return { q: `${ind}, $${follows('X', A[0])}$ et $${follows('Y', B[0])}$ : $P(XY=0)$`, a: eqs('P(XY=0)', '1-P(X\\neq0)\\,P(Y\\neq0)', `1-${fl(rsub(ONE, a0))}\\times ${fl(rsub(ONE, b0))}`, fl(r)),
        h: 'passer au contraire : $XY\\neq0$ signifie $X\\neq0$ et $Y\\neq0$', chk: val(`ANS-c42_Pn(${J},lambda x,y: x*y==0)`) };
    }
    const same = terms.every(([p, q]) => rcmp(rmul(p, q), rmul(...terms[0])) === 0);
    const work = same ? `${terms.length}\\times ${fl(terms[0][0])}\\times ${fl(terms[0][1])}` : terms.length <= 3 ? terms.map(([p, q]) => `${fl(p)}\\times ${fl(q)}`).join('+') : '';
    return { q: `${ind}, $${follows('X', A[0])}$ et $${follows('Y', B[0])}$ : $P(X+Y=${s})$`, a: eqs(`P(X+Y=${s})`, ...(work ? [work] : []), fl(v)),
      h: `décomposer selon la valeur de $X$ : $P(X+Y=s)=\\sum_i P(X=i)\\,P(Y=s-i)$`, chk: val(`ANS-c42_Pn(${J},lambda x,y: x+y==${s})`) };
  } },

  { id: '42.G7', c: 42, l: 2, t: 'Maximum et minimum de variables indépendantes', make() {
    const t = pick([0, 0, 1, 1, 2, 2, 3, 4, 5, 6]);
    if (t <= 3) {
      const n = pick([3, 4, 5, 8, 10]), m = t <= 1 ? pick([2, 2, 3]) : 2, N = NAMES[m], k = ri(2, n - 1), U = UNI(1, n), J = `c42_ind(${Array(m).fill(U[1]).join(',')})`;
      const intro = `$${N.slice(0, -1).join('$, $')}$ et $${N[m - 1]}$ sont indépendantes, de même loi $${U[0]}$`, mx = `M=\\max(${N.join(',')})`, mn = `m=\\min(${N.join(',')})`;
      if (t === 0) return { q: `${intro}, et $${mx}$ : $P(M\\leqslant ${k})$`, a: eqs(`P(M\\leqslant ${k})`, pw(`\\frac{${k}}{${n}}`, m), fl(rpow(fr(k, n), m))), h: 'le maximum est inférieur ou égal à $k$ quand toutes les variables le sont',
        chk: val(`ANS-c42_Pn(${J},lambda *u: max(u)<=${k})`) };
      if (t === 1) return { q: `${intro}, et $${mn}$ : $P(m>${k})$`, a: eqs(`P(m>${k})`, pw(`\\frac{${n - k}}{${n}}`, m), fl(rpow(fr(n - k, n), m))), h: 'le minimum est strictement supérieur à $k$ quand toutes les variables le sont',
        chk: val(`ANS-c42_Pn(${J},lambda *u: min(u)>${k})`) };
      if (t === 2) return { q: `${intro}, et $${mx}$ : $P(M=${k})$`, a: eqs(`P(M=${k})`, `P(M\\leqslant ${k})-P(M\\leqslant ${k - 1})`, `\\frac{${k * k}-${(k - 1) * (k - 1)}}{${n * n}}`, fl(fr(2 * k - 1, n * n))),
        h: '$P(M=k)=P(M\\leqslant k)-P(M\\leqslant k-1)$, et $M\\leqslant k$ quand les deux variables sont inférieures ou égales à $k$', chk: val(`ANS-c42_Pn(${J},lambda *u: max(u)==${k})`) };
      return { q: `${intro}, et $${mn}$ : $P(m=${k})$`, a: eqs(`P(m=${k})`, `P(m\\geqslant ${k})-P(m\\geqslant ${k + 1})`, `\\frac{${(n - k + 1) ** 2}-${(n - k) ** 2}}{${n * n}}`, fl(fr(2 * (n - k) + 1, n * n))),
        h: '$P(m=k)=P(m\\geqslant k)-P(m\\geqslant k+1)$, et $m\\geqslant k$ quand les deux variables sont supérieures ou égales à $k$', chk: val(`ANS-c42_Pn(${J},lambda *u: min(u)==${k})`) };
    }
    const p = fr(...pick([[1, 2], [1, 3], [2, 3], [1, 4], [1, 5], [3, 4]])), q = rsub(ONE, p), G = LAW.G(fl(p)), law = PG(p), intro = `$X$ et $Y$ sont indépendantes, de même loi $${G}$`;
    if (t === 4) { const k = ri(1, 2); return { q: `${intro}, et $m=\\min(X,Y)$ : $P(m>${k})$`, a: eqs(`P(m>${k})`, `P(X>${k})^2`, pw(fl(q), 2 * k), fl(rpow(q, 2 * k))), h: '$m>k$ quand $X>k$ et $Y>k$ ; pour une loi géométrique, $P(X>k)=(1-p)^k$',
      chk: val(`ANS-(1-c42_cdf(${law},${k}))**2`) }; }
    if (t === 5) { const r = rsub(ONE, rmul(q, q)); return { q: `${intro} : loi de $m=\\min(X,Y)$`, a: `$${follows('m', LAW.G(fl(r)))}$, car $P(m>k)=${pw(fl(rmul(q, q)), 'k')}$ pour tout $k\\in\\N$`,
      h: '$P(m>k)=P(X>k)\\,P(Y>k)$ ; et $Z\\suit\\mathcal{G}(r)$ si et seulement si $P(Z>k)=(1-r)^k$ pour tout $k\\in\\N$',
      chk: { k: 'txt', f: `lambda ANS: [(1-c42_cdf(c42_read(ANS, tex, 'm'),j))-(1-c42_cdf(${law},j))**2 for j in (1,2,3,4)]` } }; }
    const k = ri(1, 2), c = rsub(ONE, rpow(q, k));
    return { q: `${intro}, et $M=\\max(X,Y)$ : $P(M\\leqslant ${k})$`, a: eqs(`P(M\\leqslant ${k})`, `P(X\\leqslant ${k})^2`, pw(k === 1 ? fl(c) : `1-${pw(fl(q), k)}`, 2), fl(rmul(c, c))),
      h: '$M\\leqslant k$ quand $X\\leqslant k$ et $Y\\leqslant k$ ; pour une loi géométrique, $P(X\\leqslant k)=1-(1-p)^k$', chk: val(`ANS-c42_cdf(${law},${k})**2`) };
  } },

  { id: '42.G8', c: 42, l: 2, t: '$P(X=Y)$ et $P(X<Y)$ pour deux variables indépendantes', make() {
    const t = pick([0, 0, 0, 1, 1, 1, 2, 3]), hs = 'par symétrie $P(X<Y)=P(X>Y)$, donc $P(X<Y)=\\frac{1-P(X=Y)}{2}$';
    const ask = pick(['=', '=', '<', '<', '\\leqslant ']), name = `P(X${ask}Y)`, same = 'indépendantes, de même loi';
    const from = e => (ask === '=' ? e : ask === '<' ? rdiv(rsub(ONE, e), R(2)) : rdiv(radd(ONE, e), R(2)));
    const chain = (eqWork, e) => (ask === '=' ? eqs(name, eqWork, fl(e)) : eqs(name, ask === '<' ? '\\frac{1-P(X=Y)}{2}' : '\\frac{1+P(X=Y)}{2}', `\\frac{1${ask === '<' ? '-' : '+'}${fl(e)}}{2}`, fl(from(e))));
    const h = e => (ask === '=' ? e : `${hs}${ask === '<' ? '' : ' et $P(X\\leqslant Y)=P(X<Y)+P(X=Y)$'} ; ${e}`);
    if (t === 0) {
      const n = ri(2, 10), U = UNI(1, n), e = fr(1, n);
      return { q: `$X$ et $Y$ sont ${same} $${U[0]}$ : $${name}$`, a: chain(`${n}\\times\\frac{1}{${n * n}}`, e), h: h('$P(X=Y)=\\sum_k P(X=k)\\,P(Y=k)$'),
        chk: val(`ANS-c42_Pn(c42_ind(${U[1]},${U[1]}),lambda x,y: x${ask === '=' ? '==' : ask === '<' ? '<' : '<='}y)`) };
    }
    if (t === 1) {
      const p = fr(...pick([[1, 2], [1, 3], [2, 3], [1, 4], [1, 5], [3, 4], [2, 5]])), e = rdiv(p, rsub(R(2), p)), law = PG(p);
      return { q: `$X$ et $Y$ sont ${same} $${LAW.G(fl(p))}$ : $${name}$`, a: chain('\\frac{p^2}{1-(1-p)^2}=\\frac{p}{2-p}', e), h: h('$P(X=Y)=\\sum_{k\\geqslant1}p^2(1-p)^{2(k-1)}$ : somme d’une série géométrique de raison $(1-p)^2$'),
        chk: val(ask === '=' ? `ANS-c42_eq(${law})` : ask === '<' ? `ANS-c42_lt(${law})` : `ANS-c42_lt(${law})-c42_eq(${law})`) };
    }
    if (t === 2) {
      const B = BIN(pick([2, 2, 3]), [1, 2]), e = rsum(B[2].map(k => rmul(B[3](k), B[3](k))));
      return { q: `$X$ et $Y$ sont ${same} $${B[0]}$ : $${name}$`, a: chain(B[2].map(k => pw(fl(B[3](k)), 2)).join('+'), e), h: h('$P(X=Y)=\\sum_k P(X=k)^2$'),
        chk: val(`ANS-c42_Pn(c42_ind(${B[1]},${B[1]}),lambda x,y: x${ask === '=' ? '==' : ask === '<' ? '<' : '<='}y)`) };
    }
    const [p1, p2] = until(() => [fr(...pick(FR)), fr(...pick(FR))], ([a, b]) => rcmp(a, b) !== 0), q1 = rsub(ONE, p1), q2 = rsub(ONE, p2), e = radd(rmul(p1, p2), rmul(q1, q2));
    return { q: `$X$ et $Y$ sont indépendantes, $${follows('X', LAW.Ber(fl(p1)))}$ et $${follows('Y', LAW.Ber(fl(p2)))}$ : $P(X=Y)$`, a: eqs('P(X=Y)', `${fl(p1)}\\times ${fl(p2)}+${fl(q1)}\\times ${fl(q2)}`, fl(e)),
      h: 'deux cas incompatibles : $X=Y=1$ ou $X=Y=0$', chk: val(`ANS-c42_Pn(c42_ind(('Ber',${rpy(p1)}),('Ber',${rpy(p2)})),lambda x,y: x==y)`) };
  } },

  { id: '42.G9', c: 42, l: 1, t: 'Fonction génératrice d’une loi usuelle (MP)', make() {
    const t = pick([0, 1, 1, 2, 2, 3, 3, 4, 5, 6]), p = fr(...pick(FR)), n = ri(2, 6), l = ri(1, 5), hd = '$G_X(t)=E(t^X)=\\sum_k P(X=k)\\,t^k$';
    const gf = (law, shift = 0) => ({ k: 'val', f: `lambda ANS: c42_gfeq(ANS, t, ${law}${shift ? `, ${shift}` : ''})` });
    if (t === 0) return { q: `$${follows('X', LAW.Ber(fl(p)))}$ : $G_X(t)$`, a: eqs('G_X(t)', affine(p)), h: hd, chk: gf(`('Ber',${rpy(p)})`) };
    if (t === 1) return { q: `$${follows('X', LAW.B(n, fl(p)))}$ : $G_X(t)$`, a: eqs('G_X(t)', `\\left(${affine(p)}\\right)^{${n}}`), h: `${hd} ; formule du binôme, ou produit de $n$ fonctions génératrices de Bernoulli`, chk: gf(`('B',${n},${rpy(p)})`) };
    if (t === 2) return { q: `$${follows('X', LAW.G(fl(p)))}$ : $G_X(t)$`, a: eqs('G_X(t)', '\\frac{pt}{1-(1-p)t}', gGeo(p)), h: `${hd} : série géométrique de raison $(1-p)t$`, chk: gf(PG(p)) };
    if (t === 3) return { q: `$${follows('X', LAW.P(l))}$ : $G_X(t)$`, a: eqs('G_X(t)', gExp(l)), h: `${hd} : on reconnaît la série de $e^{\\lambda t}$`, chk: gf(`('P',${l})`) };
    if (t === 4) { const m = ri(2, 4); return { q: `$${follows('X', LAW.U(1, m))}$ : $G_X(t)$`, a: eqs('G_X(t)', gUni(m)), h: hd, chk: gf(`('U',1,${m})`) }; }
    if (t === 5) {
      const c = ri(1, 3), tc = c === 1 ? 't' : `t^{${c}}`, [tex, g, law] = pick([[LAW.B(n, fl(p)), `\\left(${affine(p)}\\right)^{${n}}`, `('B',${n},${rpy(p)})`], [LAW.P(l), gExp(l), `('P',${l})`], [LAW.Ber(fl(p)), `\\left(${affine(p)}\\right)`, `('Ber',${rpy(p)})`]]);
      return { q: `$${follows('X', tex)}$ : fonction génératrice de $X+${c}$`, a: eqs(`G_{X+${c}}(t)`, `${tc}\\,G_X(t)`, `${tc}${g}`), h: '$t^{X+c}=t^c\\,t^X$, donc $G_{X+c}(t)=t^c\\,G_X(t)$', chk: gf(law, c) };
    }
    const [A, B] = pick([() => { const m = ri(1, 5); return [[LAW.P(l), `('P',${l})`], [LAW.P(m), `('P',${m})`, gExp(l + m)]]; },
      () => { const p2 = until(() => fr(...pick(FR)), r => rcmp(r, p) !== 0); return [[LAW.Ber(fl(p)), `('Ber',${rpy(p)})`], [LAW.Ber(fl(p2)), `('Ber',${rpy(p2)})`, `\\left(${affine(p)}\\right)\\left(${affine(p2)}\\right)`]]; },
      () => { const m = ri(2, 5); return [[LAW.B(n, fl(p)), `('B',${n},${rpy(p)})`], [LAW.B(m, fl(p)), `('B',${m},${rpy(p)})`, `\\left(${affine(p)}\\right)^{${n + m}}`]]; }])();
    return { q: `$X$ et $Y$ sont indépendantes, $${follows('X', A[0])}$ et $${follows('Y', B[0])}$ : $G_{X+Y}(t)$`, a: eqs('G_{X+Y}(t)', 'G_X(t)\\,G_Y(t)', B[2]), h: 'indépendantes : $G_{X+Y}=G_X\\,G_Y$',
      chk: { k: 'val', f: `lambda ANS: c42_gfprod(ANS, t, [${A[1]},${B[1]}])` } };
  } },

  { id: '42.G10', c: 42, l: 1, t: 'Lire une fonction génératrice (MP)', make() {
    const t = pick([0, 0, 1, 1, 2, 2, 2, 3]);
    if (t <= 1) {
      // a polynomial generating function: three values among 0..4, probabilities in d-ths
      const d = pick([4, 5, 6, 8]), ks = shuffled(range(0, 4)).slice(0, 3).sort((a, b) => a - b), c = shuffled(range(1, d - 1)).slice(0, 2).sort((a, b) => a - b), w = [c[0], c[1] - c[0], d - c[1]];
      const G = ks.map((k, i) => `${fl(fr(w[i], d))}${k === 0 ? '' : k === 1 ? 't' : `t^{${k}}`}`).join('+'), law = `{${ks.map((k, i) => `${k}: Rational(${w[i]},${d})`).join(', ')}}`;
      if (t === 0) { const k = ri(0, 4), i = ks.indexOf(k); return { q: `$G_X(t)=${G}$ : $P(X=${k})$`, a: `$${i < 0 ? 0 : fl(fr(w[i], d))}$ : c’est ${k === 0 ? 'le terme constant' : `le coefficient de $${k === 1 ? 't' : `t^{${k}}`}$`}${i < 0 ? ', absent ici' : ''}`, h: '$G_X(t)=\\sum_k P(X=k)\\,t^k$ : lire le coefficient de $t^k$',
        chk: val(`ANS-${law}.get(${k},0)`) }; }
      const e = fr(ks.reduce((s, k, i) => s + k * w[i], 0), d);
      return { q: `$G_X(t)=${G}$ : $E(X)$`, a: eqs('E(X)', 'G_X\'(1)', ks.map((k, i) => [k, fr(w[i], d)]).filter(([k]) => k).map(([k, p]) => (k === 1 ? fl(p) : `${k}\\times ${fl(p)}`)).join('+'), fl(e)), h: '$E(X)=G_X\'(1)$ : dériver, puis faire $t=1$',
        chk: val(`ANS-sum(k*p for k,p in ${law}.items())`) };
    }
    if (t === 2) {
      const p = fr(...pick(FR)), n = ri(2, 6), l = ri(1, 6), m = ri(2, 4);
      const [G, tex, py, why] = pick([
        [gExp(l), LAW.P(l), `exp(${l}*(t-1))`, '$e^{\\lambda(t-1)}$ est la fonction génératrice de $\\mathcal{P}(\\lambda)$'],
        [`\\left(${affine(p)}\\right)^{${n}}`, LAW.B(n, fl(p)), `(1-${Q(p)}+${Q(p)}*t)**${n}`, '$(1-p+pt)^n$ est la fonction génératrice de $\\mathcal{B}(n,p)$'],
        [gGeo(p), LAW.G(fl(p)), `${Q(p)}*t/(1-(1-${Q(p)})*t)`, `en divisant haut et bas par $${p[1]}$, on reconnaît $\\frac{pt}{1-(1-p)t}$`],
        [affine(p), LAW.Ber(fl(p)), `1-${Q(p)}+${Q(p)}*t`, '$1-p+pt$ est la fonction génératrice de $\\mathcal{B}(p)$'],
        [gUni(m), LAW.U(1, m), `sum(t**k for k in range(1,${m + 1}))/Rational(${m})`, 'tous les coefficients sont égaux'],
      ]);
      return { q: `$G_X(t)=${G}$ : loi de $X$`, a: `$${follows('X', tex)}$ : ${why}`, h: 'la fonction génératrice caractérise la loi : reconnaître celle d’une loi usuelle',
        chk: { k: 'txt', f: `lambda ANS: c42_gflaw(ANS, tex, lambda t: ${py})` } };
    }
    // the constant that makes G a generating function: G(1) = 1
    const [G, c, py] = pick([() => { const a = ri(1, 3), n = ri(2, 4); return [`c\\,(${a}+t)^{${n}}`, `\\frac{1}{${(a + 1) ** n}}`, `(${a}+1)**${n}`]; },
      () => { const l = ri(1, 5); return [`c\\,e^{${l === 1 ? '' : l}t}`, `e^{-${l}}`, `exp(${l})`]; },
      () => { const a = ri(1, 4), b = ri(1, 4), k = ri(2, 3); return [`c\\,(${a}+${b === 1 ? '' : b}t^{${k}})`, `\\frac{1}{${a + b}}`, `(${a}+${b})`]; },
      () => { const a = ri(2, 5); return [`\\frac{c\\,t}{${a}-t}`, String(a - 1), `Rational(1,${a - 1})`]; }])();
    return { q: `$G_X(t)=${G}$ est la fonction génératrice d’une variable aléatoire $X$ : constante $c$`, a: `$c=${c}$, car $G_X(1)=1$`, h: '$G_X(1)=\\sum_k P(X=k)=1$', chk: val(`ANS*${py}-1`) };
  } },

  { id: '42.G11', c: 42, l: 2, t: '$E(X)=\\sum_{n\\geqslant 1}P(X\\geqslant n)$ (MP)', make() {
    const t = pick([0, 0, 0, 1, 2, 2, 3, 4]), hf = 'pour $X$ à valeurs dans $\\N$ : $E(X)=\\sum_{n\\geqslant1}P(X\\geqslant n)$';
    if (t === 0) {
      const lo = ri(0, 1), k = ri(2, 3), d = pick([4, 5, 6, 8, 10]), T = shuffled(range(1, d - 1)).slice(0, k).sort((a, b) => b - a), tails = T.map(v => fr(v, d));
      const terms = lo ? [ONE, ...tails] : tails, list = tails.map((p, i) => `$P(X\\geqslant ${lo + i + 1})=${fl(p)}$`).join(', ');
      return { q: `$X$ est à valeurs dans $${ent(lo, lo + k)}$, ${list} : $E(X)$`, a: eqs('E(X)', terms.map(fl).join('+'), fl(rsum(terms))), h: `${hf}${lo ? ' ; ne pas oublier $P(X\\geqslant1)=1$' : ''}`,
        chk: val(`ANS-c42_tails([${tails.map(rpy).join(',')}],${lo})`) };
    }
    if (t === 1) {
      const q = fr(...pick([[1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [2, 5], [3, 5]])), p = rsub(ONE, q);
      return { q: `$X$ est à valeurs dans $\\N^*$ et $P(X>n)=${pw(fl(q), 'n')}$ pour tout $n\\in\\N$ : $E(X)$`, a: eqs('E(X)', `\\sum_{n\\geqslant0}${pw(fl(q), 'n')}`, `\\frac{1}{1-${fl(q)}}`, fl(rdiv(ONE, p))),
        h: `${hf}, c’est-à-dire $\\sum_{n\\geqslant0}P(X>n)$ : somme d’une série géométrique`, chk: val(`ANS-c42_Emin(${PG(p)},1)`) };
    }
    if (t === 2 || t === 3) {
      const n = ri(2, 5), U = UNI(1, n), isMin = t === 2, sq = range(1, n).map(j => j * j), v = isMin ? fr(sq.reduce((s, x) => s + x, 0), n * n) : rsub(R(n), fr(sq.slice(0, -1).reduce((s, x) => s + x, 0), n * n));
      return isMin
        ? { q: `$X$ et $Y$ sont indépendantes, de même loi $${U[0]}$, et $m=\\min(X,Y)$ : $E(m)$`, a: eqs('E(m)', `\\sum_{k=1}^{${n}}P(X\\geqslant k)^2`, `\\frac{${sq.slice().reverse().join('+')}}{${n * n}}`, fl(v)),
          h: `${hf} ; $m\\geqslant k$ quand $X\\geqslant k$ et $Y\\geqslant k$, et $P(X\\geqslant k)=\\frac{n-k+1}{n}$`, chk: val(`ANS-c42_Emin(${U[1]},2,1)`) }
        : { q: `$X$ et $Y$ sont indépendantes, de même loi $${U[0]}$, et $M=\\max(X,Y)$ : $E(M)$`, a: eqs('E(M)', `\\sum_{k=1}^{${n}}\\left(1-P(X\\leqslant k-1)^2\\right)`, `${n}-\\frac{${sq.slice(0, -1).join('+')}}{${n * n}}`, fl(v)),
          h: `${hf} ; $P(M\\geqslant k)=1-P(M\\leqslant k-1)=1-\\left(\\frac{k-1}{n}\\right)^2$`, chk: val(`ANS-c42_Emin(${U[1]},2,-1)`) };
    }
    const p = fr(...pick([[1, 2], [1, 3], [2, 3], [1, 4], [1, 5], [3, 4]])), q = rsub(ONE, p), q2 = rmul(q, q);
    return { q: `$X$ et $Y$ sont indépendantes, de même loi $${LAW.G(fl(p))}$, et $m=\\min(X,Y)$ : $E(m)$`, a: eqs('E(m)', `\\sum_{n\\geqslant1}${pw(fl(q2), 'n-1')}`, `\\frac{1}{1-${fl(q2)}}`, fl(rdiv(ONE, rsub(ONE, q2)))),
      h: `${hf} ; $P(m\\geqslant n)=P(X\\geqslant n)^2=(1-p)^{2(n-1)}$`, chk: val(`ANS-c42_Emin(${PG(p)},2,1)`) };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
