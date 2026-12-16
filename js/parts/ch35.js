// Chapter 35 — Espaces euclidiens et matrices symétriques (both tracks unless a title carries a flag):
// coordinates in an orthonormal basis, orthogonal of a subspace, orthogonal projection on a plane and distance,
// identities on norms, Cauchy-Schwarz, orthonormal basis of eigenvectors of a symmetric matrix, the function
// q(h) = tH A H; flagged: Gram-Schmidt (MPSI/MP), orthogonal matrices (MP), rotations and reflections of the plane (MP).
// Chapter 29 already has the bilinearity drills, the projection on a line, the distance formulas, the cross product
// and the matrices of projections: none of that here.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read by tools/verify_gen.py only
// (its helpers c35_* are in tools/chk/ch35.py).
import { ri, pick, nz, gcd, until, shuffled, mat, fr, fl, fsum, sum, py } from '../gen.js';
import { transpose, ident, dot, cross, prim, vec, col } from './lib-lin.js';

const J = JSON.stringify;
const n2 = u => dot(u, u);
const comb = (k, u, l, v) => u.map((c, i) => k * c + l * v[i]);          // ku + lv
const maxAbs = u => Math.max(...u.flat().map(Math.abs));
const asc = a => [...new Set(a)].sort((x, y) => x - y);
// "a, b et c"
const enumer = a => (a.length < 2 ? a.join('') : `${a.slice(0, -1).join(', ')} et ${a[a.length - 1]}`);
// "2u", "-u", "u"
const co = (c, body) => (c === 1 ? '' : c === -1 ? '-' : c) + body;
// a chain of equalities without consecutive repetitions
const eqs = parts => parts.filter((p, i, a) => p !== a[i - 1]).join('=');
// n = s²·m with m squarefree
function sq(n) { let s = 1; for (let k = 2; k * k <= n; k++) while (n % (k * k) === 0) { s *= k; n /= k * k; } return [s, n]; }
// \sqrt{n} simplified: "3", "2\sqrt{3}", "\sqrt{6}"
const root = n => { const [s, m] = sq(n); return m === 1 ? String(s) : (s === 1 ? '' : s) + `\\sqrt{${m}}`; };
// m/\sqrt{N}: a fraction when N is a square, "2\sqrt{5}" when N divides m, "\frac{3}{\sqrt{5}}" otherwise
function over(m, N) {
  const [s, r] = sq(N);
  if (r === 1) return fl(fr(m, s));
  if (m % N === 0) return m ? co(m / N, `\\sqrt{${N}}`) : '0';
  return `${m < 0 ? '-' : ''}\\frac{${Math.abs(m)}}{\\sqrt{${N}}}`;
}
// the unit vector w/|w|: "\frac{1}{\sqrt{2}}(1,1)", "\frac{1}{3}(1,2,2)", "(0,0,1)"
const unit = w => (n2(w) === 1 ? '' : `\\frac{1}{${root(n2(w))}}`) + vec(w);
// an integer vector divided by the gcd of its entries (orientation kept)
const reduce = w => { const g = w.reduce((g, x) => gcd(g, x), 0) || 1; return [w.map(x => x / g), g]; };
const VARS = ['x', 'y', 'z', 't'];
const linear = a => sum(a.map((c, i) => [c, VARS[i]]));                    // "2x-y+3z"
const squares = n => VARS.slice(0, n).map(v => `${v}^2`).join('+');
const tuple = n => `(${VARS.slice(0, n).join(',')})`;

// ---------- 35.G1: orthonormal bases with integer directions ----------
const ONB = [
  [[1, 1], [1, -1]], [[3, 4], [-4, 3]], [[1, 2], [-2, 1]], [[1, 3], [3, -1]], [[2, 1], [1, -2]], [[4, 3], [3, -4]],
  [[1, 2, 2], [2, 1, -2], [2, -2, 1]], [[1, 1, 0], [1, -1, 0], [0, 0, 1]], [[1, 1, 1], [1, -1, 0], [1, 1, -2]],
  [[2, 3, 6], [3, -6, 2], [6, 2, -3]], [[1, 0, 1], [0, 1, 0], [1, 0, -1]], [[2, 2, 1], [1, -2, 2], [2, -1, -2]],
];
const family = n => `(${Array.from({ length: n }, (_, i) => `e_${i + 1}`).join(',')})`;
const onE = c => sum(c.map((v, i) => [v, `e_${i + 1}`]));                  // "2e_1-e_2+2e_3"

// ---------- 35.G3: two orthogonal vectors spanning a plane ----------
const PAIRS = [
  [[1, 0, 1], [0, 1, 0]], [[1, 1, 0], [0, 0, 1]], [[1, 1, 1], [1, -1, 0]], [[1, 1, 1], [1, 1, -2]], [[1, 2, 2], [2, 1, -2]],
  [[1, -1, 0], [1, 1, -2]], [[1, 0, -1], [1, 2, 1]], [[2, 1, 0], [1, -2, 1]], [[1, 2, 0], [0, 0, 1]], [[2, -1, 2], [1, 2, 0]],
  [[1, 1, 0, 0], [0, 0, 1, 1]], [[1, 1, 1, 1], [1, -1, 1, -1]], [[1, 1, 1, 1], [1, 1, -1, -1]], [[1, 0, 1, 0], [0, 1, 0, -1]],
  [[1, 1, 1, 1], [1, -1, 0, 0]], [[1, 0, 0, 1], [0, 1, 1, 0]],
];
const NORMALS = [[1, 1, 1], [1, -1, 1], [1, 2, 2], [2, -1, 2], [1, 0, 1], [1, 1, 0], [1, -2, 1], [1, 1, -1], [2, 1, 1], [0, 1, -1], [1, 2, -1]];

// ---------- 35.G6 and 35.G7: symmetric matrices with known eigenvectors: [A, [[vector, eigenvalue], ...]] ----------
const DIRS = [[1, 2], [2, 1], [1, 3], [3, 1], [1, -2], [2, -1], [1, -3], [3, -1], [2, 3], [3, 2], [2, -3], [3, -2]];
function symCase(t) {
  if (t === 'ab') {
    const a = ri(-3, 5), b = nz(-4, 4);
    return [[[a, b], [b, a]], [[[1, 1], a + b], [[1, -1], a - b]]];
  }
  if (t === 'r1') {     // l·I + k·w·tw: eigenvalue l + k|w|² on w, l on the orthogonal of w
    return until(() => {
      const w = pick(DIRS), k = pick([1, 1, 1, -1, 2]), l = ri(-4, 4), [p, q] = w;
      return [[[l + k * p * p, k * p * q], [k * p * q, l + k * q * q]], [[w, l + k * n2(w)], [q > 0 ? [q, -p] : [-q, p], l]]];
    }, ([A]) => maxAbs(A) <= 12);
  }
  if (t === 'blk') {    // a block (a b; b a) and an isolated axis
    const [a, b, c] = until(() => [ri(-3, 5), nz(-4, 4), ri(-4, 6)], ([a, b, c]) => c !== a + b && c !== a - b);
    const p = ri(0, 2), [i, j] = [0, 1, 2].filter(v => v !== p);
    const A = ident(3).map(r => r.map(() => 0)), e = (...ks) => [0, 1, 2].map(v => (v === ks[0] ? 1 : v === ks[1] ? ks[2] : 0));
    A[i][i] = A[j][j] = a; A[i][j] = A[j][i] = b; A[p][p] = c;
    return [A, [[e(i, j, 1), a + b], [e(i, j, -1), a - b], [e(p), c]]];
  }
  // l·I + k·J with J full of ones
  const k = pick([1, 1, -1, 2, -2]), l = ri(-3, 4);
  return [ident(3).map(r => r.map(v => k + l * v)), [[[1, 1, 1], l + 3 * k], [[1, -1, 0], l], [[1, 1, -2], l]]];
}
const sorted = E => E.map((e, i) => [e, i]).sort((x, y) => x[0][1] - y[0][1] || x[1] - y[1]).map(x => x[0]);

// ---------- 35.G9: integer matrices M with M·tM = N·I ----------
const ORTH = [
  [[[1, -1], [1, 1]], 2], [[[3, -4], [4, 3]], 25], [[[1, -2], [2, 1]], 5], [[[4, 3], [3, -4]], 25], [[[2, 1], [1, -2]], 5], [[[1, -3], [3, 1]], 10],
  [[[1, 2, 2], [2, 1, -2], [2, -2, 1]], 9], [[[2, 2, 1], [1, -2, 2], [2, -1, -2]], 9], [[[2, 3, 6], [3, -6, 2], [6, 2, -3]], 49],
  [[[2, -1, 2], [2, 2, -1], [-1, 2, 2]], 9], [[[0, 1, 0], [0, 0, 1], [1, 0, 0]], 1], [[[0, -1], [1, 0]], 1], [[[0, 0, 1], [1, 0, 0], [0, -1, 0]], 1],
];
// the same up to signs of rows, order of rows and transposition
function vary([M, N]) {
  let V = shuffled(M).map(r => { const s = pick([1, 1, -1]); return r.map(v => s * v + 0); });
  if (ri(0, 1)) V = transpose(V);
  return [V, N];
}
const scaleTex = N => (N === 1 ? '' : `\\frac{1}{${root(N)}}`);
const gram = (M, i, j) => dot(M.map(r => r[i]), M.map(r => r[j]));        // <C_i, C_j> of an integer matrix

// ---------- 35.G10: exact cosines and sines ----------
const HALF = [[0, '0', '0'], [1, '1', '1'], [Math.SQRT2, '\\sqrt{2}', 'sqrt(2)'], [Math.sqrt(3), '\\sqrt{3}', 'sqrt(3)'], [2, '2', '2']];
// 2v = ±HALF[i] for v a cosine or a sine of a multiple of π/6 or π/4: [sign, i]
const exact = v => [Math.abs(v) < 1e-9 ? 0 : Math.sign(v), HALF.findIndex(([h]) => Math.abs(Math.abs(2 * v) - h) < 1e-9)];
const sg = (s, body) => (s < 0 ? '-' : '') + body;
const trigTex = v => { const [s, i] = exact(v); return i === 0 ? '0' : i === 4 ? String(s) : sg(s, `\\frac{${HALF[i][1]}}{2}`); };
// a 2×2 matrix of such numbers: LaTeX with its factor in front, and Python
function trigMat(F) {
  const E = F.map(r => r.map(exact)), idx = E.flat().map(e => e[1]);
  if (idx.every(i => i === 0 || i === 4)) { const M = E.map(r => r.map(([s]) => s + 0)); return { tex: mat(M), py: py(M) }; }
  if (idx.every(i => i === 2)) { const M = E.map(r => r.map(([s]) => s)); return { tex: `\\frac{1}{\\sqrt{2}}${mat(M)}`, py: `${py(M)}/sqrt(2)` }; }
  return { tex: `\\frac{1}{2}${mat(E.map(r => r.map(([s, i]) => sg(s, HALF[i][1]))))}`, py: `Matrix([${E.map(r => `[${r.map(([s, i]) => sg(s, HALF[i][2])).join(',')}]`).join(',')}])/2` };
}
const ROT = [[1, 6], [-1, 6], [5, 6], [-5, 6], [1, 4], [-1, 4], [3, 4], [-3, 4], [1, 3], [-1, 3], [2, 3], [-2, 3], [1, 2], [-1, 2], [1, 1]];
// reflections: the matrix (cos t, sin t; sin t, -cos t) with t = pπ/q, and a vector of its axis as [LaTeX, Python] entries
const REF = [
  [[0, 1], [['1', '1'], ['0', '0']]], [[1, 3], [['\\sqrt{3}', 'sqrt(3)'], ['1', '1']]], [[-1, 3], [['\\sqrt{3}', 'sqrt(3)'], ['-1', '-1']]],
  [[1, 2], [['1', '1'], ['1', '1']]], [[-1, 2], [['1', '1'], ['-1', '-1']]], [[2, 3], [['1', '1'], ['\\sqrt{3}', 'sqrt(3)']]],
  [[-2, 3], [['1', '1'], ['-\\sqrt{3}', '-sqrt(3)']]], [[1, 1], [['0', '0'], ['1', '1']]],
];
const angle = ([p, q]) => (q === 1 ? co(p, '\\pi') : `${p < 0 ? '-' : ''}\\frac{${co(Math.abs(p), '\\pi')}}{${q}}`);
const rotation = ([p, q]) => { const t = p * Math.PI / q; return [[Math.cos(t), -Math.sin(t)], [Math.sin(t), Math.cos(t)]]; };
const reflection = ([p, q]) => { const t = p * Math.PI / q; return [[Math.cos(t), Math.sin(t)], [Math.sin(t), -Math.cos(t)]]; };

export const FAMILIES = [
  { id: '35.G1', c: 35, l: 1, t: 'Coordonnées dans une base orthonormée', make() {
    const t = pick(['co', 'co', 'co', 'one', 'one', 'abs', 'abs', 'abs', 'pars']);
    if (t === 'co' || t === 'one') {
      const B = pick(ONB.filter(b => (t === 'co' ? n2(b[0]) < 49 : b.length === 3))), n = B.length, ns = B.map(n2), i = ri(0, n - 1);
      const x = until(() => B[0].map(() => ri(-3, 5)), v => v.filter(Boolean).length >= n - 1 && B.filter(w => !dot(v, w)).length <= (t === 'co' ? 1 : 0));
      const ctx = `dans la base orthonormée $${family(n)}$ de $\\R^${n}$, où ${enumer(B.map((w, k) => `$e_${k + 1}=${unit(w)}$`))}`;
      const ref = `c35_coord(${J(x)}, ${J(B)}, ${J(ns)})`;
      if (t === 'co') return { q: `Coordonnées de $x=${vec(x)}$ ${ctx}`,
        a: `$\\left(${B.map((w, k) => over(dot(x, w), ns[k])).join(',')}\\right)$ : la coordonnée de $x$ selon $e_i$ est $\\langle x,e_i\\rangle$`,
        h: 'dans une base orthonormée, $x=\\sum\\langle x,e_i\\rangle e_i$ : chaque coordonnée est un produit scalaire',
        chk: { k: 'tuples', f: `lambda ANS: Matrix(ANS[0]) - ${ref}` } };
      return { q: `Coordonnée de $x=${vec(x)}$ selon $e_${i + 1}$ ${ctx}`,
        a: `$\\langle x,e_${i + 1}\\rangle=${over(dot(x, B[i]), ns[i])}$`,
        h: 'dans une base orthonormée, la coordonnée de $x$ selon $e_i$ est $\\langle x,e_i\\rangle$ : inutile de résoudre un système',
        chk: { k: 'val', f: `lambda ANS: ANS - ${ref}[${i}]` } };
    }
    if (t === 'pars') {
      const a = nz(-4, 4), b = nz(-4, 4), c2 = ri(1, 20), r2 = a * a + b * b + c2;
      return { q: `$(e_1,e_2,e_3)$ est une base orthonormée de $\\R^3$ et $x$ vérifie $\\|x\\|=${root(r2)}$, $\\langle x,e_1\\rangle=${a}$ et $\\langle x,e_2\\rangle=${b}$ : calculer $|\\langle x,e_3\\rangle|$`,
        a: `$|\\langle x,e_3\\rangle|=${eqs([`\\sqrt{${r2}-${a * a}-${b * b}}`, `\\sqrt{${c2}}`, root(c2)])}$`,
        h: 'dans une base orthonormée, $\\|x\\|^2=\\sum\\langle x,e_i\\rangle^2$',
        chk: { k: 'val', f: `lambda ANS: [c35_abs([${a},${b},ANS]).norm()**2 - ${r2}, ANS > 0]` } };
    }
    const n = pick([2, 3, 3]), c = Array.from({ length: n }, () => nz(-3, 4)), intro = `$${family(n)}$ est une famille orthonormale`;
    const d = until(() => c.map(() => ri(-3, 4)), v => v.filter(Boolean).length >= 2 && v.some((w, i) => w !== c[i]));
    const u = pick(['norm', 'dot', 'dist']);
    if (u === 'norm') return { q: `${intro} et $x=${onE(c)}$ : calculer $\\|x\\|$`,
      a: `$\\|x\\|=${eqs([`\\sqrt{${c.map(v => v * v).join('+')}}`, `\\sqrt{${n2(c)}}`, root(n2(c))])}$`,
      h: 'dans une base orthonormée, $\\|x\\|^2$ est la somme des carrés des coordonnées',
      chk: { k: 'val', f: `lambda ANS: ANS - c35_abs(${J(c)}).norm()` } };
    if (u === 'dot') return { q: `${intro}, $x=${onE(c)}$ et $y=${onE(d)}$ : calculer $\\langle x,y\\rangle$`,
      a: `$\\langle x,y\\rangle=${eqs([sum(c.map((v, i) => [v * d[i], ''])), String(dot(c, d))])}$`,
      h: 'dans une base orthonormée, $\\langle x,y\\rangle=\\sum x_iy_i$ : les produits $\\langle e_i,e_j\\rangle$ avec $i\\neq j$ sont nuls',
      chk: { k: 'val', f: `lambda ANS: ANS - c35_abs(${J(c)}).dot(c35_abs(${J(d)}))` } };
    const e = comb(1, c, -1, d);
    return { q: `${intro}, $x=${onE(c)}$ et $y=${onE(d)}$ : calculer $\\|x-y\\|$`,
      a: `$\\|x-y\\|=${eqs([`\\|${onE(e)}\\|`, `\\sqrt{${n2(e)}}`, root(n2(e))])}$`,
      h: 'calculer d’abord les coordonnées de $x-y$ ; dans une base orthonormée, la norme au carré est la somme de leurs carrés',
      chk: { k: 'val', f: `lambda ANS: ANS - (c35_abs(${J(c)}) - c35_abs(${J(d)})).norm()` } };
  } },

  { id: '35.G2', c: 35, l: 1, t: 'Orthogonal d’un sous-espace', make() {
    const t = pick(['dimfam', 'dimeq', 'expl', 'expl', 'normal', 'normal', 'eqn', 'eqn', 'both', 'both', 'both']);
    if (t === 'dimfam') {
      const n = ri(4, 9), k = ri(1, n - 1);
      return { q: `Dans $\\R^{${n}}$, $F$ est engendré par ${k === 1 ? 'un vecteur non nul' : `une famille libre de $${k}$ vecteurs`} : dimension de $F^\\perp$`,
        a: `$\\dim F^\\perp=${n}-${k}=${n - k}$`, h: '$\\dim F+\\dim F^\\perp=n$',
        chk: { k: 'val', f: `lambda ANS: ANS - len(c35_perp(eye(${n})[:${k},:].tolist()))` } };
    }
    if (t === 'dimeq') {
      const n = ri(4, 8), k = ri(1, 3);
      return { q: `Dans $\\R^{${n}}$, $F$ est l’ensemble des solutions d’un système linéaire homogène de rang $${k}$ : dimension de $F^\\perp$`,
        a: `$\\dim F^\\perp=${k}$ : $\\dim F=${n}-${k}=${n - k}$, puis $\\dim F^\\perp=${n}-${n - k}$ ; $F^\\perp$ est engendré par les vecteurs des coefficients des équations`,
        h: 'théorème du rang pour $\\dim F$, puis $\\dim F+\\dim F^\\perp=n$',
        chk: { k: 'val', f: `lambda ANS: ANS - len(c35_perp([list(v) for v in c35_perp(eye(${n})[:${k},:].tolist())]))` } };
    }
    if (t === 'expl') {
      const row = () => until(() => [0, 0, 0, 0].map(() => pick([0, 0, 1, 1, -1, 2, -2, 3])), r => r.filter(Boolean).length >= 2 && r.filter(Boolean).length <= 3 && r.find(Boolean) > 0 && reduce(r)[1] === 1);
      const [r1, r2] = until(() => [row(), row()], ([a, b]) => a.some((v, i) => a.some((w, j) => v * b[j] !== w * b[i])));
      return { q: `$F=\\{(x,y,z,t)\\in\\R^4 : ${linear(r1)}=0\\ \\text{et}\\ ${linear(r2)}=0\\}$ : donner une base de $F^\\perp$`,
        a: `$\\big(${vec(r1)},${vec(r2)}\\big)$ : chaque équation dit qu’un vecteur de $F$ est orthogonal au vecteur de ses coefficients, et $\\dim F^\\perp=4-\\dim F=2$`,
        h: 'lire $x+2y-t=0$ comme $\\langle(x,y,z,t),(1,2,0,-1)\\rangle=0$',
        chk: { k: 'tuples', f: `lambda ANS: c35_inperp(ANS[:2], ${J([r1, r2])})` } };
    }
    if (t === 'normal') {
      const n = pick([3, 3, 2]), a = until(() => Array.from({ length: n }, () => ri(-3, 4)), v => v.filter(Boolean).length >= 2 && v.find(Boolean) > 0 && reduce(v)[1] === 1);
      return { q: `$F=\\{${tuple(n)}\\in\\R^${n} : ${linear(a)}=0\\}$ : donner $F^\\perp$`,
        a: `$F^\\perp=\\Vect\\big(${vec(a)}\\big)$ : l’équation dit que $${tuple(n)}$ est orthogonal à ce vecteur`,
        h: `l’équation s’écrit $\\langle${tuple(n)},a\\rangle=0$, où $a$ est le vecteur des coefficients`,
        chk: { k: 'tuples', f: `lambda ANS: c35_inperp(ANS[:1], ${J([a])})` } };
    }
    if (t === 'eqn') {
      const n = pick([3, 3, 2]), u = until(() => Array.from({ length: n }, () => ri(-3, 4)), v => v.filter(Boolean).length >= 2 && v.find(Boolean) > 0 && reduce(v)[1] === 1);
      return { q: `$F=\\Vect\\big(${vec(u)}\\big)$ dans $\\R^${n}$ : donner une équation de $F^\\perp$`,
        a: `$${linear(u)}=0$ : $F^\\perp$ est l’ensemble des vecteurs orthogonaux à $${vec(u)}$`,
        h: `$${tuple(n)}\\in F^\\perp$ si et seulement si son produit scalaire avec le vecteur qui engendre $F$ est nul`,
        chk: { k: 'txt', f: `lambda ANS: c35_eqn(ANS, tex, ${J(u)})` } };
    }
    const [u, v, w] = until(() => { const u = [0, 0, 0].map(() => ri(-2, 3)), v = [0, 0, 0].map(() => ri(-2, 3)); return [u, v, cross(u, v)]; },
      ([u, v, w]) => u.filter(Boolean).length === 2 && v.filter(Boolean).length >= 2 && w.some(Boolean) && u.find(Boolean) > 0 && v.find(Boolean) > 0 && maxAbs(prim(w)) <= 6);
    return { q: `$F=\\Vect\\big(${vec(u)},${vec(v)}\\big)$ dans $\\R^3$ : donner $F^\\perp$`,
      a: `$F^\\perp=\\Vect\\big(${vec(prim(w))}\\big)$ : c’est une droite, car $\\dim F^\\perp=3-2$, et ce vecteur est orthogonal aux deux vecteurs qui engendrent $F$`,
      h: 'chercher $w$ tel que $\\langle w,u\\rangle=0$ et $\\langle w,v\\rangle=0$, où $u$ et $v$ engendrent $F$ : deux équations, une droite de solutions',
      chk: { k: 'tuples', f: `lambda ANS: [Matrix(ANS[0]).dot(Matrix(${J(u)})), Matrix(ANS[0]).dot(Matrix(${J(v)})), any(c != 0 for c in ANS[0])]` } };
  } },

  { id: '35.G3', c: 35, l: 2, t: 'Projeté orthogonal sur un plan et distance', make() {
    const t = pick(['proj', 'proj', 'dist', 'dist', 'normal']);
    if (t === 'normal') {
      const n = pick(NORMALS), N = n2(n);
      const [x, k] = until(() => { const x = [0, 0, 0].map(() => ri(-4, 6)); return [x, dot(x, n) / N]; }, ([x, k]) => k && Number.isInteger(k) && Math.abs(k) <= 3 && x.filter(Boolean).length >= 2 && comb(1, x, -k, n).some(Boolean));
      const p = comb(1, x, -k, n);
      return { q: `$F$ est le plan de $\\R^3$ d’équation $${linear(n)}=0$ : projeté orthogonal de $v=${vec(x)}$ sur $F$`,
        a: `$p_F(v)=${vec(p)}$ : $F^\\perp$ est la droite engendrée par $n=${vec(n)}$, et $p_F(v)=v-\\frac{\\langle v,n\\rangle}{\\|n\\|^2}n=v${k > 0 ? '-' : '+'}${co(Math.abs(k), 'n')}$`,
        h: 'projeter d’abord sur la droite $F^\\perp$, dirigée par le vecteur des coefficients de l’équation, puis retrancher : $p_F(v)=v-p_{F^\\perp}(v)$',
        chk: { k: 'tuples', f: `lambda ANS: Matrix(ANS[1]) - c35_proj(${J(x)}, c35_perp([${J(n)}]))` } };
    }
    const [u1, u2] = pick(PAIRS), n = u1.length;
    const [x, p, w] = until(() => {
      const k1 = ri(-2, 3), k2 = ri(-2, 3), p = comb(k1, u1, k2, u2), m = pick([1, -1, 2, -2]);
      const w = n === 3 ? prim(cross(u1, u2)).map(v => v * m) : until(() => u1.map(() => ri(-2, 2)), v => v.some(Boolean) && !dot(v, u1) && !dot(v, u2));
      return [comb(1, p, 1, w), p, w, k1, k2];
    }, ([x, p, , k1, k2]) => (k1 || k2) && p.some(Boolean) && maxAbs(x) <= 8 && x.filter(Boolean).length >= 2);
    const k = u => fl(fr(dot(x, u), n2(u)));
    const intro = `$F=\\Vect(u_1,u_2)$ avec $u_1=${vec(u1)}$ et $u_2=${vec(u2)}$, qui sont orthogonaux`;
    const h = '$p_F(x)=\\frac{\\langle x,u_1\\rangle}{\\|u_1\\|^2}u_1+\\frac{\\langle x,u_2\\rangle}{\\|u_2\\|^2}u_2$ : c’est $\\langle x,e_1\\rangle e_1+\\langle x,e_2\\rangle e_2$ avec $e_i=\\frac{u_i}{\\|u_i\\|}$';
    const ref = `c35_proj(${J(x)}, ${J([u1, u2])})`;
    if (t === 'proj') return { q: `${intro} : projeté orthogonal de $x=${vec(x)}$ sur $F$`,
      a: `$p_F(x)=${vec(p)}$, car $\\frac{\\langle x,u_1\\rangle}{\\|u_1\\|^2}=${k(u1)}$ et $\\frac{\\langle x,u_2\\rangle}{\\|u_2\\|^2}=${k(u2)}$`, h,
      chk: { k: 'tuples', f: `lambda ANS: Matrix(ANS[1]) - ${ref}` } };
    return { q: `${intro} : distance de $x=${vec(x)}$ à $F$`,
      a: `$d(x,F)=${eqs([`\\sqrt{${n2(x)}-${n2(p)}}`, `\\sqrt{${n2(w)}}`, root(n2(w))])}$ : $p_F(x)=${vec(p)}$ et, par le théorème de Pythagore, $d(x,F)^2=\\|x\\|^2-\\|p_F(x)\\|^2$`,
      h: `${h} ; puis $d(x,F)=\\|x-p_F(x)\\|$, ou $d(x,F)^2=\\|x\\|^2-\\|p_F(x)\\|^2$`,
      chk: { k: 'val', f: `lambda ANS: ANS - (Matrix(${J(x)}) - ${ref}).norm()` } };
  } },

  { id: '35.G4', c: 35, l: 1, t: 'Polarisation, parallélogramme, Pythagore', make() {
    const t = pick(['polar', 'polar', 'dot3', 'dot3', 'para', 'para', 'pyth', 'pyth']);
    if (t === 'polar') {
      const pool = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 20, 25, 36, 49];
      const [s2, d2] = until(() => [pick(pool), pick(pool)], ([s, d]) => (s - d) % 2 === 0 && s !== d && Math.abs(s - d) <= 40);
      return { q: `$\\|u+v\\|=${root(s2)}$ et $\\|u-v\\|=${root(d2)}$ : calculer $\\langle u,v\\rangle$`,
        a: `$\\langle u,v\\rangle=\\frac{\\|u+v\\|^2-\\|u-v\\|^2}{4}=\\frac{${s2}-${d2}}{4}=${fl(fr(s2 - d2, 4))}$`,
        h: 'développer $\\|u+v\\|^2$ et $\\|u-v\\|^2$, puis soustraire : il reste $4\\langle u,v\\rangle$',
        chk: { k: 'val', f: `lambda ANS: c35_polar(ANS, ${s2}, ${d2})` } };
    }
    if (t === 'pyth') {
      const a = ri(1, 4), b = ri(1, 4), al = nz(-3, 3), be = nz(-3, 3), tot = al * al * a * a + be * be * b * b;
      return { q: `$u$ et $v$ sont orthogonaux, $\\|u\\|=${a}$ et $\\|v\\|=${b}$ : calculer $\\|${sum([[al, 'u'], [be, 'v']])}\\|$`,
        a: `$\\|${sum([[al, 'u'], [be, 'v']])}\\|=${eqs([`\\sqrt{${al * al * a * a}+${be * be * b * b}}`, `\\sqrt{${tot}}`, root(tot)])}$ : par le théorème de Pythagore, $\\|\\alpha u+\\beta v\\|^2=\\alpha^2\\|u\\|^2+\\beta^2\\|v\\|^2$`,
        h: '$\\alpha u$ et $\\beta v$ sont orthogonaux : théorème de Pythagore',
        chk: { k: 'val', f: `lambda ANS: ANS - c35_abs([${al * a}, ${be * b}]).norm()` } };
    }
    // |u| = a, |v| = b, |u ± v|² = c2 strictly between (a-b)² and (a+b)²
    const sign = pick([1, -1]), pm = sign === 1 ? '+' : '-', mp = sign === 1 ? '-' : '+';
    const [a, b, c2] = until(() => { const a = ri(1, 5), b = ri(1, 5); return [a, b, ri((a - b) ** 2 + 1, (a + b) ** 2 - 1)]; },
      ([a, b, c]) => (t === 'para' ? 2 * a * a + 2 * b * b !== 2 * c : (c - a * a - b * b) % 2 === 0));
    const given = `$\\|u\\|=${a}$, $\\|v\\|=${b}$ et $\\|u${pm}v\\|=${root(c2)}$`;
    if (t === 'dot3') return { q: `${given} : calculer $\\langle u,v\\rangle$`,
      a: sign === 1 ? `$\\langle u,v\\rangle=\\frac{\\|u+v\\|^2-\\|u\\|^2-\\|v\\|^2}{2}=\\frac{${c2}-${a * a}-${b * b}}{2}=${(c2 - a * a - b * b) / 2}$`
        : `$\\langle u,v\\rangle=\\frac{\\|u\\|^2+\\|v\\|^2-\\|u-v\\|^2}{2}=\\frac{${a * a}+${b * b}-${c2}}{2}=${(a * a + b * b - c2) / 2}$`,
      h: `développer : $\\|u${pm}v\\|^2=\\|u\\|^2${pm}2\\langle u,v\\rangle+\\|v\\|^2$`,
      chk: { k: 'val', f: `lambda ANS: c35_ids(ANS, 'dot', ${a * a}, ${b * b}, ${c2}, ${sign})` } };
    const o2 = 2 * a * a + 2 * b * b - c2;
    return { q: `${given} : calculer $\\|u${mp}v\\|$`,
      a: `$\\|u${mp}v\\|=${eqs([`\\sqrt{2\\cdot${a * a}+2\\cdot${b * b}-${c2}}`, `\\sqrt{${o2}}`, root(o2)])}$ : identité du parallélogramme`,
      h: 'identité du parallélogramme : $\\|u+v\\|^2+\\|u-v\\|^2=2\\|u\\|^2+2\\|v\\|^2$',
      chk: { k: 'val', f: `lambda ANS: c35_ids(ANS, 'other', ${a * a}, ${b * b}, ${c2}, ${sign})` } };
  } },

  { id: '35.G5', c: 35, l: 1, t: 'Inégalité de Cauchy-Schwarz', make() {
    const t = pick(['maxlin', 'maxlin', 'maxlin', 'minsq', 'minsq', 'ext', 'ext', 'eq']);
    const vector = n => until(() => Array.from({ length: n }, () => ri(-3, 3)), v => v.filter(Boolean).length >= 2 && v.find(Boolean) > 0);
    if (t === 'maxlin') {
      const n = pick([2, 3, 3]), a = vector(n), r2 = pick([1, 1, 2, 3, 4, 4, 5, 9]), sense = pick([1, 1, -1]), N = n2(a);
      return { q: `Plus ${sense === 1 ? 'grande' : 'petite'} valeur de $${linear(a)}$ lorsque $${squares(n)}=${r2}$`,
        a: `$${sense === 1 ? '' : '-'}${root(r2 * N)}$ : par l’inégalité de Cauchy-Schwarz, $|${linear(a)}|\\leqslant${root(N)}\\,\\sqrt{${squares(n)}}=${eqs([r2 === 1 ? root(N) : `${root(N)}\\cdot${root(r2)}`, root(r2 * N)])}$, avec égalité lorsque $${tuple(n)}$ est colinéaire à $${vec(a)}$`,
        h: `lire $${linear(a)}$ comme le produit scalaire de $${tuple(n)}$ et de $${vec(a)}$`,
        chk: { k: 'val', f: `lambda ANS: c35_maxlin(ANS, ${J(a)}, ${r2}, ${sense})` } };
    }
    if (t === 'minsq') {
      const n = pick([2, 3, 3]), a = vector(n), d = nz(-6, 9), N = n2(a);
      return { q: `Plus petite valeur de $${squares(n)}$ lorsque $${linear(a)}=${d}$`,
        a: `$${fl(fr(d * d, N))}$ : par l’inégalité de Cauchy-Schwarz, $${d * d}=(${linear(a)})^2\\leqslant${N}(${squares(n)})$, avec égalité lorsque $${tuple(n)}$ est colinéaire à $${vec(a)}$`,
        h: `lire $${linear(a)}$ comme le produit scalaire de $${tuple(n)}$ et de $${vec(a)}$, puis majorer son carré`,
        chk: { k: 'val', f: `lambda ANS: c35_minsq(ANS, ${J(a)}, ${d})` } };
    }
    if (t === 'ext') {
      const [a, b] = until(() => [ri(1, 7), ri(1, 7)], ([a, b]) => a !== b), [what, sense] = pick([['dot', 1], ['dot', -1], ['sum', 1], ['sum', -1], ['diff', 1], ['diff', -1]]);
      const name = { dot: '\\langle u,v\\rangle', sum: '\\|u+v\\|', diff: '\\|u-v\\|' }[what];
      const value = what === 'dot' ? sense * a * b : sense === 1 ? a + b : Math.abs(a - b);
      const why = what === 'dot' ? `$|\\langle u,v\\rangle|\\leqslant\\|u\\|\\,\\|v\\|=${a * b}$` : `$\\big|\\|u\\|-\\|v\\|\\big|\\leqslant${name}\\leqslant\\|u\\|+\\|v\\|$`;
      const reached = (what === 'diff') !== (sense === 1) ? 'de même sens' : 'de sens contraires';
      return { q: `$\\|u\\|=${a}$ et $\\|v\\|=${b}$ : plus ${sense === 1 ? 'grande' : 'petite'} valeur possible de $${name}$`,
        a: `$${value}$ : ${why}, et cette valeur est atteinte lorsque $u$ et $v$ sont colinéaires et ${reached}`,
        h: what === 'dot' ? 'inégalité de Cauchy-Schwarz : $|\\langle u,v\\rangle|\\leqslant\\|u\\|\\,\\|v\\|$' : 'inégalité triangulaire, dans ses deux sens',
        chk: { k: 'val', f: `lambda ANS: c35_ext(ANS, ${a}, ${b}, '${what}', ${sense})` } };
    }
    const n = pick([2, 3, 3]), u = until(() => Array.from({ length: n }, () => nz(-3, 3)), v => v[0] > 0), k = pick([-3, -2, -1, 2, 3]), v = u.map(c => k * c), j = ri(0, n - 1);
    return { q: `$u=${vec(u)}$ et $v=${vec(v.map((c, i) => (i === j ? 't' : c)))}$ : pour quelle valeur de $t$ a-t-on $|\\langle u,v\\rangle|=\\|u\\|\\,\\|v\\|$ ?`,
      a: `$t=${v[j]}$ : il y a égalité dans l’inégalité de Cauchy-Schwarz si et seulement si $u$ et $v$ sont colinéaires, ici $v=${co(k, 'u')}$`,
      h: 'cas d’égalité de l’inégalité de Cauchy-Schwarz : les deux vecteurs sont colinéaires',
      chk: { k: 'val', f: `lambda ANS: Matrix([${J(u)}, [${v.map((c, i) => (i === j ? 'ANS' : c)).join(',')}]]).rank() - 1` } };
  } },

  { id: '35.G6', c: 35, l: 2, t: 'Matrice symétrique : base orthonormée de vecteurs propres', k: 'Donner les valeurs propres de la matrice symétrique $A$ et une base orthonormée de vecteurs propres.', make() {
    const t = pick(['ab', 'ab', 'r1', 'r1', 'r1', 'blk', 'blk', 'J3']), [A, E0] = symCase(t), E = sorted(E0);
    const h = { ab: '$(1,1)$ et $(1,-1)$ sont vecteurs propres de toute matrice $\\begin{pmatrix}a&b\\\\b&a\\end{pmatrix}$ : il reste à les normer',
      r1: '$\\lambda$ est valeur propre si et seulement si $(a-\\lambda)(d-\\lambda)-b^2=0$ ; deux vecteurs propres d’une matrice symétrique associés à des valeurs propres distinctes sont orthogonaux : le second se déduit du premier',
      blk: 'la matrice est diagonale par blocs : un bloc $\\begin{pmatrix}a&b\\\\b&a\\end{pmatrix}$, de vecteurs propres $(1,1)$ et $(1,-1)$, et un vecteur de la base canonique',
      J3: 'écrire $A=\\alpha I_3+\\beta J$, où $J$ n’a que des $1$ : $J$ vaut $3$ sur $(1,1,1)$ et $0$ sur le plan d’équation $x+y+z=0$, dont il faut une base orthonormée' }[t];
    return { q: `$A=${mat(A)}$`,
      a: `$\\Sp(A)=\\{${asc(E.map(e => e[1])).join(',')}\\}$ ; ${E.map(([w, l], i) => `$e_${i + 1}=${unit(w)}$ (valeur propre $${l}$)`).join(', ')}`, h,
      chk: [{ k: 'set', f: `lambda S: [sameset(S, list(${py(A)}.eigenvals()))]` }, { k: 'txt', f: `lambda ANS: c35_onb(ANS, tex, ${py(A)})` }] };
  } },

  { id: '35.G7', c: 35, l: 1, t: 'Fonction $q(h)=\\tp{H}AH$ : matrice et signe', make() {
    const t = pick(['mat2', 'mat2', 'mat3', 'dev', 'sign2', 'sign2', 'sign2', 'sign2', 'signD', 'signD', 'ext', 'ext']);
    const H = n => `H=\\begin{pmatrix}${VARS.slice(0, n).join('\\\\')}\\end{pmatrix}`, half = v => fl(fr(v, 2));
    if (t === 'mat2') {
      const a = nz(-4, 5), b = nz(-6, 6), c = ri(-4, 5);
      return { q: `Matrice symétrique $A$ telle que $${sum([[a, 'x^2'], [b, 'xy'], [c, 'y^2']])}=\\tp{H}AH$, où $${H(2)}$`,
        a: `$${mat([[a, half(b)], [half(b), c]])}$ : les coefficients de $x^2$ et de $y^2$ sur la diagonale, la moitié de celui de $xy$ de part et d’autre`,
        h: '$\\tp{H}AH=ax^2+2bxy+dy^2$ pour $A=\\begin{pmatrix}a&b\\\\b&d\\end{pmatrix}$',
        chk: { k: 'mat', f: `lambda ANS: [ANS - ANS.T, expand((Matrix([[x,y]])*ANS*Matrix([x,y]))[0] - (${a}*x**2+(${b})*x*y+(${c})*y**2))]` } };
    }
    if (t === 'mat3') {
      const d = [nz(-3, 4), ri(-3, 4), nz(-3, 4)], [e, f, g] = until(() => [0, 0, 0].map(() => pick([0, 2, -2, 4, -4, 6, 1, -1, 3])), v => v.filter(Boolean).length === 2);
      return { q: `Matrice symétrique $A$ telle que $${sum([[d[0], 'x^2'], [d[1], 'y^2'], [d[2], 'z^2'], [e, 'xy'], [f, 'xz'], [g, 'yz']])}=\\tp{H}AH$, où $${H(3)}$`,
        a: `$${mat([[d[0], half(e), half(f)], [half(e), d[1], half(g)], [half(f), half(g), d[2]]])}$ : les coefficients des carrés sur la diagonale, la moitié de chaque coefficient rectangle de part et d’autre`,
        h: 'le coefficient de $xy$ se partage entre les places $(1,2)$ et $(2,1)$, celui de $xz$ entre $(1,3)$ et $(3,1)$, celui de $yz$ entre $(2,3)$ et $(3,2)$',
        chk: { k: 'mat', f: `lambda ANS: [ANS - ANS.T, expand((Matrix([[x,y,z]])*ANS*Matrix([x,y,z]))[0] - (${d[0]}*x**2+(${d[1]})*y**2+(${d[2]})*z**2+(${e})*x*y+(${f})*x*z+(${g})*y*z))]` } };
    }
    if (t === 'dev') {
      const a = nz(-4, 5), b = nz(-4, 4), c = nz(-4, 5), A = [[a, b], [b, c]];
      return { q: `$A=${mat(A)}$ et $${H(2)}$ : développer $q(h)=\\tp{H}AH$`,
        a: `$q(h)=${sum([[a, 'x^2'], [2 * b, 'xy'], [c, 'y^2']])}$`,
        h: 'les coefficients diagonaux donnent ceux de $x^2$ et de $y^2$ ; le coefficient de $xy$ est le double du coefficient hors diagonale',
        chk: { k: 'val', f: `lambda ANS: expand(ANS - (Matrix([[x,y]])*${py(A)}*Matrix([x,y]))[0])` } };
    }
    if (t === 'sign2') {
      const want = pick(['pos', 'pos', 'pos', 'neg', 'neg', 'ind', 'ind', 'ind', 'zero', 'zero']);
      const A = until(() => { const b = nz(-4, 4); return [[ri(-6, 7), b], [b, ri(-6, 7)]]; }, ([[a, b], [, d]]) => {
        const det = a * d - b * b, tr = a + d;
        return want === 'pos' ? det > 0 && tr > 0 : want === 'neg' ? det > 0 && tr < 0 : want === 'ind' ? det < 0 : det === 0;
      });
      const det = A[0][0] * A[1][1] - A[0][1] ** 2, tr = A[0][0] + A[1][1];
      const a = det > 0 ? `$q(h)${tr > 0 ? '>' : '<'}0$ pour tout $h\\neq0$ : les valeurs propres de $A$ ont pour produit $ad-b^2=${det}>0$ et pour somme $${tr}${tr > 0 ? '>' : '<'}0$, elles sont strictement ${tr > 0 ? 'positives' : 'négatives'}`
        : det < 0 ? `$q$ change de signe : les valeurs propres de $A$ ont pour produit $ad-b^2=${det}<0$, elles sont de signes contraires`
          : `$q(h)${tr > 0 ? '\\geqslant' : '\\leqslant'}0$ pour tout $h$, et $q$ s’annule en des vecteurs non nuls : $ad-b^2=0$, donc $0$ est valeur propre de $A$, et l’autre valeur propre est la somme $${tr}${tr > 0 ? '>' : '<'}0$`;
      return { q: `Signe de $q(h)=\\tp{H}AH$ pour $h\\in\\R^2$, où $A=${mat(A)}$`, a,
        h: 'dans une base orthonormée de vecteurs propres, $q(h)=\\lambda_1h_1^2+\\lambda_2h_2^2$ : seul compte le signe des valeurs propres, que donnent leur produit $ad-b^2$ et leur somme $a+d$',
        chk: { k: 'txt', f: `lambda ANS: c35_sign(ANS, ${py(A)})` } };
    }
    const [A, E] = symCase(t === 'signD' ? pick(['blk', 'blk', 'J3']) : pick(['ab', 'r1', 'blk', 'J3'])), ev = E.map(e => e[1]), lo = Math.min(...ev), hi = Math.max(...ev);
    if (t === 'signD') {
      const verdict = lo > 0 ? '$q(h)>0$ pour tout $h\\neq0$' : hi < 0 ? '$q(h)<0$ pour tout $h\\neq0$' : lo === 0 ? '$q(h)\\geqslant0$ pour tout $h$, et $q$ s’annule en des vecteurs non nuls'
        : hi === 0 ? '$q(h)\\leqslant0$ pour tout $h$, et $q$ s’annule en des vecteurs non nuls' : '$q$ change de signe';
      return { q: `Signe de $q(h)=\\tp{H}AH$ pour $h\\in\\R^3$, où $A=${mat(A)}$`,
        a: `${verdict} : les valeurs propres de $A$ sont ${enumer(sorted(E).map(e => `$${e[1]}$`))}`,
        h: 'dans une base orthonormée de vecteurs propres, $q(h)=\\sum\\lambda_ih_i^2$ : chercher les valeurs propres (bloc $2\\times2$ de vecteurs propres $(1,1)$ et $(1,-1)$, ou matrice $\\alpha I_3+\\beta J$) et regarder leurs signes',
        chk: { k: 'txt', f: `lambda ANS: c35_sign(ANS, ${py(A)})` } };
    }
    return { q: `Plus petite et plus grande valeurs de $q(h)=\\tp{H}AH$ lorsque $\\|h\\|=1$, où $A=${mat(A)}$`,
      a: `$${lo}$ et $${hi}$ : ce sont la plus petite et la plus grande valeur propre de $A$, atteintes en des vecteurs propres de norme $1$`,
      h: 'dans une base orthonormée de vecteurs propres, $q(h)=\\sum\\lambda_ih_i^2$ avec $\\sum h_i^2=1$ : c’est une moyenne pondérée des valeurs propres',
      chk: { k: 'vals', f: `lambda ANS: c35_rayleigh(ANS[0], ANS[1], ${py(A)})` } };
  } },

  { id: '35.G8', c: 35, l: 2, t: 'Orthonormalisation de Gram-Schmidt (MPSI/MP)', k: 'Orthonormaliser la famille $(u_1,u_2)$ par le procédé de Gram-Schmidt : donner $e_1$ et $e_2$.', make() {
    const n = pick([3, 3, 3, 3, 2, 4]), lim = n === 4 ? [-1, 1] : [-2, 3];
    const [u1, u2, w, g] = until(() => {
      const u1 = Array.from({ length: n }, () => (n === 4 ? ri(-1, 1) : ri(-2, 2))), u2 = Array.from({ length: n }, () => ri(...lim));
      return [u1, u2, ...reduce(comb(n2(u1), u2, -dot(u1, u2), u1))];
    }, ([u1, u2, w]) => [1, 2, 3, 4, 5, 6, 9].includes(n2(u1)) && u1.find(Boolean) > 0 && dot(u1, u2) && w.some(Boolean) && maxAbs(w) <= 5 && n2(w) <= 30 && u2.filter(Boolean).length >= 2);
    const N = n2(u1), f = fl(fr(g, N));
    return { q: `$u_1=${vec(u1)}$ et $u_2=${vec(u2)}$`,
      a: `$e_1=${unit(u1)}$ et $e_2=${unit(w)}$ : $u_2-\\langle u_2,e_1\\rangle e_1=${fsum([[[1, 1], 'u_2'], [fr(-dot(u1, u2), N), 'u_1']])}=${f === '1' ? '' : f}${vec(w)}$, qu’il reste à normer`,
      h: '$e_1=\\frac{u_1}{\\|u_1\\|}$, puis on retire à $u_2$ sa composante selon $e_1$ : $u_2-\\langle u_2,e_1\\rangle e_1=u_2-\\frac{\\langle u_2,u_1\\rangle}{\\|u_1\\|^2}u_1$, et on norme le résultat',
      chk: { k: 'txt', f: `lambda ANS: (lambda G: [c35_vec(ANS, tex, 0) - G[0], c35_vec(ANS, tex, 1) - G[1]])(GramSchmidt([Matrix(${J(u1)}), Matrix(${J(u2)})], True))` } };
  } },

  { id: '35.G9', c: 35, l: 1, t: 'Matrices orthogonales (MP)', make() {
    const t = pick(['is', 'is', 'is', 'entry', 'entry', 'inv', 'inv', 'iso', 'iso']);
    if (t === 'iso') {
      const n = pick([2, 3, 3]), X = until(() => Array.from({ length: n }, () => ri(-3, 4)), v => v.filter(Boolean).length >= 2), Y = until(() => Array.from({ length: n }, () => ri(-3, 4)), v => v.filter(Boolean).length >= 2 && dot(v, X));
      const Q = n === 2 ? 'Matrix([[3,-4],[4,3]])/5' : 'Matrix([[1,2,2],[2,1,-2],[2,-2,1]])/3';
      if (ri(0, 1)) return { q: `$A\\in\\mathcal{O}_${n}(\\R)$ et $X=${col(X)}$ : calculer $\\|AX\\|$`,
        a: `$\\|AX\\|=\\|X\\|=${eqs([`\\sqrt{${n2(X)}}`, root(n2(X))])}$ : une matrice orthogonale conserve la norme`,
        h: '$\\|AX\\|^2=\\tp{X}\\tp{A}AX=\\tp{X}X$',
        chk: { k: 'val', f: `lambda ANS: ANS - (${Q}*Matrix(${J(X)})).norm()` } };
      return { q: `$A\\in\\mathcal{O}_${n}(\\R)$, $X=${col(X)}$ et $Y=${col(Y)}$ : calculer $\\langle AX,AY\\rangle$`,
        a: `$\\langle AX,AY\\rangle=\\langle X,Y\\rangle=${dot(X, Y)}$ : une matrice orthogonale conserve le produit scalaire`,
        h: '$\\langle AX,AY\\rangle=\\tp{X}\\tp{A}AY=\\tp{X}Y$',
        chk: { k: 'val', f: `lambda ANS: ANS - (${Q}*Matrix(${J(X)})).dot(${Q}*Matrix(${J(Y)}))` } };
    }
    if (t === 'is') {
      const u = pick(['yes', 'yes', 'yes', 'scale', 'scale', 'sign', 'sign']);
      if (u === 'yes') {
        const [M, N] = vary(pick(ORTH));
        return { q: `La matrice $A=${scaleTex(N)}${mat(M)}$ est-elle orthogonale ?`,
          a: 'Oui : ses colonnes sont orthogonales deux à deux et de norme $1$',
          h: '$A$ est orthogonale si et seulement si ses colonnes forment une famille orthonormale, soit $\\tp{A}A=I_n$',
          chk: { k: 'txt', f: `lambda ANS: c35_orth(ANS, tex, ${py(M)}/sqrt(${N}))` } };
      }
      if (u === 'scale') {
        const [M, N] = vary(pick(ORTH.filter(o => o[1] > 1))), K = pick([1, 1, { 2: 4, 5: 25, 10: 100, 9: 3, 25: 5, 49: 7 }[N]]);
        return { q: `La matrice $A=${scaleTex(K)}${mat(M)}$ est-elle orthogonale ?`,
          a: `Non : ses colonnes sont orthogonales, mais $\\|C_1\\|^2=${fl(fr(N, K))}\\neq1$`,
          h: 'les colonnes doivent être orthogonales deux à deux, mais aussi de norme $1$',
          chk: { k: 'txt', f: `lambda ANS: c35_orth(ANS, tex, ${py(M)}/sqrt(${K}))` } };
      }
      const [M, N, i, j] = until(() => {
        const [M, N] = vary(pick(ORTH.filter(o => o[1] > 1))), r = ri(0, M.length - 1), c = ri(0, M.length - 1);
        M[r][c] = -M[r][c];
        const bad = M.flatMap((_, i) => M.map((_, j) => [i, j])).find(([i, j]) => i < j && gram(M, i, j));
        return [M, N, ...(bad || [-1, -1])];
      }, v => v[2] >= 0);
      return { q: `La matrice $A=${scaleTex(N)}${mat(M)}$ est-elle orthogonale ?`,
        a: `Non : $\\langle C_${i + 1},C_${j + 1}\\rangle=${fl(fr(gram(M, i, j), N))}\\neq0$`,
        h: 'les colonnes doivent être de norme $1$, mais aussi orthogonales deux à deux',
        chk: { k: 'txt', f: `lambda ANS: c35_orth(ANS, tex, ${py(M)}/sqrt(${N}))` } };
    }
    const [M, N] = until(() => vary(pick(ORTH.filter(o => o[1] > 1))), ([M]) => J(M) !== J(transpose(M))), n = M.length;
    if (t === 'inv') return { q: `Inverse de la matrice orthogonale $A=${scaleTex(N)}${mat(M)}$`,
      a: `$${scaleTex(N)}${mat(transpose(M))}$ : $A^{-1}=\\tp{A}$`,
      h: 'une matrice orthogonale vérifie $\\tp{A}A=I_n$ : son inverse est sa transposée',
      chk: { k: 'mat', f: `lambda ANS: ANS*${py(M)}/sqrt(${N}) - eye(${n})` } };
    const r = ri(0, n - 1), c = ri(0, n - 1), o = (c + 1) % n, [c1, c2] = [c + 1, o + 1].sort(), shown = M.map((row, i) => row.map((v, j) => (i === r && j === c ? 'a' : v)));
    return { q: `Pour quelle valeur de $a$ la matrice $${scaleTex(N)}${mat(shown)}$ est-elle orthogonale ?`,
      a: `$a=${M[r][c]}$ : c’est la seule valeur pour laquelle les colonnes $${c1}$ et $${c2}$ sont orthogonales, et les colonnes sont alors orthogonales deux à deux et de norme $1$`,
      h: `écrire que les colonnes $${c1}$ et $${c2}$ sont orthogonales`,
      chk: { k: 'val', f: `lambda ANS: (lambda M: M.T*M - eye(${n}))(Matrix([${shown.map(row => `[${row.join(',')}]`).join(',')}]).subs(a, ANS)/sqrt(${N}))` } };
  } },

  { id: '35.G10', c: 35, l: 1, t: 'Rotation ou réflexion du plan (MP)', make() {
    const t = pick(['rot', 'rot', 'rot', 'ref', 'ref', 'ref', 'rotmat', 'refmat', 'ord']);
    if (t === 'ord') {
      const isRot = ri(0, 2) > 0, th = isRot ? pick(ROT) : pick(REF)[0], M = trigMat((isRot ? rotation : reflection)(th)), [p, q] = th, k = 2 * q / gcd(p, 2 * q);
      return { q: `$A=${M.tex}$ : plus petit entier $n\\geqslant1$ tel que $A^n=I_2$`,
        a: isRot ? `$n=${k}$ : $A$ est la matrice de la rotation d’angle $${angle(th)}$, donc $A^n$ est celle de la rotation d’angle $n\\cdot${p < 0 ? `\\left(${angle(th)}\\right)` : angle(th)}$, qui doit être un multiple de $2\\pi$`
          : '$n=2$ : $\\det A=-1$, donc $A$ est la matrice d’une réflexion : $A\\neq I_2$ et $A^2=I_2$',
        h: 'reconnaître une rotation ($\\det A=1$, lire son angle sur la première colonne) ou une réflexion ($\\det A=-1$)',
        chk: { k: 'val', f: `lambda ANS: c35_order(ANS, ${M.py})` } };
    }
    if (t === 'rot' || t === 'rotmat') {
      const th = pick(ROT), F = rotation(th), M = trigMat(F);
      if (t === 'rot') return { q: `Reconnaître la matrice orthogonale $A=${M.tex}$ : rotation (donner son angle dans $]-\\pi,\\pi]$) ou réflexion (donner son axe)`,
        a: `Rotation d’angle $${angle(th)}$ : $\\det A=1$, et la première colonne donne $\\cos\\theta=${trigTex(F[0][0])}$ et $\\sin\\theta=${trigTex(F[1][0])}$`,
        h: '$\\det A=1$ : rotation, de matrice $\\begin{pmatrix}\\cos\\theta&-\\sin\\theta\\\\\\sin\\theta&\\cos\\theta\\end{pmatrix}$ ; $\\det A=-1$ : réflexion, d’axe $\\Ker(A-I_2)$',
        chk: { k: 'txt', f: `lambda ANS: c35_plane(ANS, tex, ${M.py})` } };
      return { q: `Matrice, dans la base canonique de $\\R^2$, de la rotation d’angle $${angle(th)}$`,
        a: `$${M.tex}$`,
        h: 'la rotation d’angle $\\theta$ a pour matrice $\\begin{pmatrix}\\cos\\theta&-\\sin\\theta\\\\\\sin\\theta&\\cos\\theta\\end{pmatrix}$',
        chk: { k: 'mat', f: `lambda ANS: ANS - (lambda v: Matrix([[cos(v), -sin(v)], [sin(v), cos(v)]]))(${th[0]}*pi/${th[1]})` } };
    }
    const [th, d] = pick(REF), F = reflection(th), M = trigMat(F), axis = `\\Vect\\big((${d[0][0]},${d[1][0]})\\big)`;
    if (t === 'ref') return { q: `Reconnaître la matrice orthogonale $A=${M.tex}$ : rotation (donner son angle dans $]-\\pi,\\pi]$) ou réflexion (donner son axe)`,
      a: `Réflexion d’axe $${axis}$ : $\\det A=-1$, et l’axe est la droite des vecteurs invariants, $\\Ker(A-I_2)$`,
      h: '$\\det A=1$ : rotation, de matrice $\\begin{pmatrix}\\cos\\theta&-\\sin\\theta\\\\\\sin\\theta&\\cos\\theta\\end{pmatrix}$ ; $\\det A=-1$ : réflexion, d’axe $\\Ker(A-I_2)$',
      chk: { k: 'txt', f: `lambda ANS: c35_plane(ANS, tex, ${M.py})` } };
    return { q: `Matrice, dans la base canonique de $\\R^2$, de la réflexion d’axe $${axis}$`,
      a: `$${M.tex}$`,
      h: 'si l’axe fait l’angle $\\alpha$ avec $(1,0)$, la matrice est $\\begin{pmatrix}\\cos2\\alpha&\\sin2\\alpha\\\\\\sin2\\alpha&-\\cos2\\alpha\\end{pmatrix}$ ; contrôle : elle fixe l’axe et change en son opposé tout vecteur qui lui est orthogonal',
      chk: { k: 'mat', f: `lambda ANS: [ANS*Matrix([${d[0][1]},${d[1][1]}]) - Matrix([${d[0][1]},${d[1][1]}]), ANS*Matrix([-(${d[1][1]}),${d[0][1]}]) + Matrix([-(${d[1][1]}),${d[0][1]}])]` } };
  } },
];
