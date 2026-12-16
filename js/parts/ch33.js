// Chapter 33 — Valeurs propres (second year of both tracks: MP and ECG maths approfondies): eigenvalue of a
// given eigenvector, eigenvector of a given eigenvalue, triangular matrices, the trace, Q(A), dimension of an
// eigenspace, annihilating polynomials, obvious eigenvalues; one family (MP) on the characteristic polynomial.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read by tools/verify_gen.py only
// (its helpers c33_* are in tools/chk/ch33.py).
import { ri, pick, nz, until, shuffled, mat, fr, fl, sum, pw, poly, cplx, lin, factors, py, ppy } from '../gen.js';
import { mul, madd, ident, diagm, trace, det2, transpose, cross, rank, prim, vec } from './lib-lin.js';

const J = JSON.stringify;
const maxAbs = M => Math.max(...M.flat().map(Math.abs));
const zeros = M => M.flat().filter(v => !v).length;
const shift = (N, l) => madd(N, ident(N.length), l);                      // N + l·I
const apply = (A, v) => A.map(r => r.reduce((s, x, j) => s + x * v[j], 0));   // A·v
const asc = a => [...new Set(a)].sort((x, y) => x - y);
const triangular = A => A.every((r, i) => r.every((v, j) => j <= i || !v)) || A.every((r, i) => r.every((v, j) => j >= i || !v));
// "A-2I_3", "A+I_3", "A" for the matrix A - l·I_n
const shiftTex = (l, n) => (l === 0 ? 'A' : `A${l > 0 ? '-' : '+'}${Math.abs(l) === 1 ? '' : Math.abs(l)}I_${n}`);
// a number in a product or after a sign: brackets when negative
const br = v => (v < 0 ? `(${v})` : String(v));
// integer 2×2 matrix of determinant ±1 with at most one zero, and its inverse
const unimod2 = () => until(() => [[ri(-2, 3), ri(-2, 3)], [ri(-2, 3), ri(-2, 3)]], M => Math.abs(det2(M)) === 1 && zeros(M) <= 1);
const inv2 = M => { const d = det2(M); return [[M[1][1] / d, -M[0][1] / d], [-M[1][0] / d, M[0][0] / d]].map(r => r.map(v => v + 0)); };
// P·diag(d)·P^{-1} for a random integer P of determinant 1 (a product of three transvections)
function conj3(d) {
  let P = ident(3), Q = ident(3);
  for (let s = 0; s < 3; s++) {
    const [i, j] = pick([[0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]]), k = pick([1, 1, -1, -1, 2, -2]);
    const T = ident(3), U = ident(3);
    T[i][j] = k; U[i][j] = -k;
    P = mul(P, T); Q = mul(U, Q);
  }
  return mul(mul(P, diagm(d)), Q);
}
// a primitive vector of Z^3 with small entries, at least two of them non-zero, first non-zero entry positive
const dir3 = () => until(() => prim([ri(-2, 2), ri(-2, 2), ri(-2, 2)]), u => u.filter(Boolean).length >= 2);
// a non-zero vector of the kernel of a 3×3 matrix of rank 2 (primitive)
const ker3 = N => prim([[0, 1], [0, 2], [1, 2]].map(([i, j]) => cross(N[i], N[j])).find(w => w.some(Boolean)));

// ---------- 33.G5: polynomials (and inverse) of A ----------
// [LaTeX in A, value at an eigenvalue x as a rational, sympy in M and I, needs brackets before X, needs A invertible]
function someQ(simple) {
  const k = nz(-3, 3), m = nz(-4, 4), a = nz(-3, 3), b = nz(-3, 3), c = pick([2, 3, -1, -2]);
  const all = [
    ['A^2', x => fr(x * x), 'M**2'],
    ['A^3', x => fr(x ** 3), 'M**3'],
    ['A^{-1}', x => fr(1, x), 'M.inv()', false, true],
    [sum([[c, 'A'], [m, 'I_n']]), x => fr(c * x + m), `(${c})*M+(${m})*I`, true],
    [sum([[1, 'A^2'], [m, 'I_n']]), x => fr(x * x + m), `M**2+(${m})*I`, true],
    [sum([[1, 'A^2'], [a, 'A']]), x => fr(x * x + a * x), `M**2+(${a})*M`, true],
    [`(${sum([[1, 'A'], [-k, 'I_n']])})^2`, x => fr((x - k) ** 2), `(M-(${k})*I)**2`],
  ];
  const more = [
    [sum([[1, 'A^2'], [a, 'A'], [b, 'I_n']]), x => fr(x * x + a * x + b), `M**2+(${a})*M+(${b})*I`, true],
    [sum([[1, 'A^2'], [a, 'A'], [b, 'I_n']]), x => fr(x * x + a * x + b), `M**2+(${a})*M+(${b})*I`, true],
    [sum([[1, 'A^3'], [a, 'A']]), x => fr(x ** 3 + a * x), `M**3+(${a})*M`, true],
    ['A+A^{-1}', x => fr(x * x + 1, x), 'M+M.inv()', true, true],
    [`${c === -1 ? '-' : c}A^{-1}`, x => fr(c, x), `(${c})*M.inv()`, false, true],
  ];
  return pick(simple ? all : [...all, ...more]);
}

// ---------- 33.G7: annihilating polynomials ----------
// c: coefficients (c[k] on X^k, leading coefficient 1), roots: the real roots, f: a factorisation (optional), moved: write "A^d = ..."
function annul() {
  const t = pick(['quad', 'quad', 'quad', 'quad', 'quad', 'dbl', 'none', 'none', 'proj', 'sym', 'ka', 'kI', 'cube', 'cube', 'cubeI', 'high', 'fact0', 'fact0']);
  const two = (lo, hi) => until(() => [ri(lo, hi), ri(lo, hi)], ([x, y]) => x < y);
  if (t === 'quad') { const [r, s] = two(-4, 5); return { c: [r * s, -(r + s), 1], roots: [r, s], f: factors([r, s]), moved: ri(0, 2) === 0 }; }
  if (t === 'dbl') { const r = nz(-3, 4); return { c: [r * r, -2 * r, 1], roots: [r], f: factors([r, r]), moved: ri(0, 2) === 0 }; }
  if (t === 'none') return { c: pick([[1, 0, 1], [1, 0, 1], [4, 0, 1], [2, 0, 1], [9, 0, 1], [1, 1, 1], [1, -1, 1], [2, 2, 1], [2, -2, 1], [5, -4, 1], [5, 4, 1], [3, 2, 1]]), roots: [], moved: ri(0, 1) === 0 };
  if (t === 'proj') return { c: [0, -1, 1], roots: [0, 1], f: 'X(X-1)', moved: true };
  if (t === 'sym') return { c: [-1, 0, 1], roots: [-1, 1], f: '(X-1)(X+1)', moved: true };
  if (t === 'ka') { const k = pick([2, 3, 4, 5, -1, -2, -3]); return { c: [0, -k, 1], roots: asc([0, k]), f: factors([0, k]), moved: true }; }
  if (t === 'kI') { const k = pick([2, 3, 4, 5]); return { c: [-k * k, 0, 1], roots: [-k, k], f: factors([k, -k]), moved: true }; }
  if (t === 'cube') {
    const k = pick([1, 1, 2, 3]);
    if (ri(0, 2)) return { c: [0, -k * k, 0, 1], roots: [-k, 0, k], f: factors([0, k, -k]), moved: true };
    return { c: [0, k * k, 0, 1], roots: [0], f: `X(X^2+${k * k})`, moved: true };
  }
  if (t === 'cubeI') { const k = pick([1, -1, 2, -2]); return { c: [-(k ** 3), 0, 0, 1], roots: [k], f: `(${lin(k)})(${poly([k * k, k, 1], 'X')})`, moved: true }; }
  if (t === 'high') return { ...pick([
    { c: [-1, 0, 0, 0, 1], roots: [-1, 1], f: '(X-1)(X+1)(X^2+1)' },
    { c: [0, 0, -1, 0, 1], roots: [-1, 0, 1], f: 'X^2(X-1)(X+1)' },
    { c: [-16, 0, 0, 0, 1], roots: [-2, 2], f: '(X-2)(X+2)(X^2+4)' },
    { c: [0, -1, 0, 0, 1], roots: [0, 1], f: 'X(X-1)(X^2+X+1)' },
    { c: [0, 0, -1, 1], roots: [0, 1], f: 'X^2(X-1)' },
    { c: [0, 0, 1, 1], roots: [-1, 0], f: 'X^2(X+1)' },
  ]), moved: true };
  const [r, s] = until(() => two(-3, 4), ([x, y]) => x && y);
  return { c: [0, r * s, -(r + s), 1], roots: asc([0, r, s]), f: factors([0, r, s]), moved: ri(0, 3) === 0 };
}

// ---------- 33.G8: matrices whose spectrum is read without computation ----------
// returns [A, eigenvalues, explanation]
function evident() {
  const t = pick(['r1', 'sc', 'sc', 'sr', 'se', 'se', 'ce', 'two', 'two']);
  const C = j => `C_${j + 1}`, last = (T, v, w = 'la troisième') => `la trace, $${T}$, donne ${w} : $${v}$`;
  if (t === 'r1') {
    const u = [0, 1, 2].map(() => pick([1, 1, -1, 2, -2, 3])), r = [nz(-3, 3), nz(-3, 3), nz(-3, 3)], A = u.map(x => r.map(y => x * y)), T = trace(A);
    return [A, [0, T], `$A$ est de rang $1$ : $0$ est valeur propre, et $\\dim\\Ker A=2$ ; ${last(T, T, 'la dernière valeur propre')}`, new Set(u).size > 1 && T !== 0];
  }
  if (t === 'two') {
    const s = ri(-3, 7), a = nz(-4, 5), c = ri(0, 3) ? nz(-4, 5) : s - a, A = [[a, s - a], [c, s - c]], T = trace(A);
    return [A, [s, T - s], `chaque ligne a pour somme $${s}$ ; ${last(T, T - s, 'l’autre valeur propre')}`, a !== c && s !== a && s !== c && T - s !== s];
  }
  const s = nz(-3, 6), [i, j, m] = shuffled([0, 1, 2]), k = pick([1, 1, 1, -1, 2]), x = [0, 1, 2].map(() => ri(-3, 4)), A = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
  const rowsum = `chaque ligne a pour somme $${s}$`, colrel = `$${C(j)}=${k === 1 ? '' : k === -1 ? '-' : k}${C(i)}$, donc $0$ est valeur propre`;
  if (t === 'sc') {
    // constant row sums and two proportional columns
    x.forEach((v, r) => { A[r][i] = v; A[r][j] = k * v; A[r][m] = s - (1 + k) * v; });
    const T = trace(A);
    return [A, [0, s, T - s], `${rowsum} ; ${colrel} ; ${last(T, T - s)}`, new Set(x).size > 1];
  }
  if (t === 'sr') {
    // constant row sums and two equal rows
    const R = () => { const a = ri(-3, 4), b = ri(-3, 4); return [a, b, s - a - b]; }, p = R(), q = R();
    [p, p, q].forEach((v, r) => { A[[i, j, m][r]] = v; });
    const T = trace(A);
    return [A, [0, s, T - s], `${rowsum} ; deux lignes sont égales, donc $A$ n’est pas inversible et $0$ est valeur propre ; ${last(T, T - s)}`, String(p) !== String(q)];
  }
  const d = nz(-3, 5);
  if (t === 'se') {
    // constant row sums and a column reduced to its diagonal entry
    [i, j].forEach(r => { A[r][i] = x[r]; A[r][j] = s - x[r]; });
    A[m][m] = d; A[m][i] = x[m]; A[m][j] = s - d - x[m];
    const T = trace(A);
    return [A, [s, d, T - s - d], `${rowsum} ; la colonne $${C(m)}$ montre que $${d}$ est valeur propre ; ${last(T, T - s - d)}`, true];
  }
  // two proportional columns and a column reduced to its diagonal entry
  x.forEach((v, r) => { A[r][i] = v; A[r][j] = k * v; });
  A[m][m] = d;
  const T = trace(A);
  return [A, [0, d, T - d], `${colrel} ; la colonne $${C(m)}$ montre que $${d}$ est valeur propre ; ${last(T, T - d)}`, new Set([x[i], x[j]]).size > 1 || x[m] !== x[i]];
}

export const FAMILIES = [
  { id: '33.G1', c: 33, l: 1, t: 'Valeur propre associée à un vecteur propre donné', k: 'Le vecteur $u$ est un vecteur propre de $A$ : donner la valeur propre associée.', make() {
    const l = pick([-3, -2, -1, -1, 0, 1, 2, 2, 3, 3, 4, 5]);
    let A, u;
    if (ri(0, 4) < 2) {
      // 2×2: A = l·I + N where both rows of N are orthogonal to u
      [A, u] = until(() => {
        const [p, q] = prim([nz(-3, 3), nz(-3, 3)]), k = nz(-2, 2), j = nz(-2, 2);
        return [shift([[-k * q, k * p], [-j * q, j * p]], l), [p, q]];
      }, ([M]) => maxAbs(M) <= 6);
    } else {
      // 3×3: A = l·I + N where the three rows of N are orthogonal to u (one draw out of five: u = (1,1,1))
      u = ri(0, 4) ? dir3() : [1, 1, 1];
      const orth = [];
      for (let a = -3; a <= 3; a++) for (let b = -3; b <= 3; b++) for (let c = -3; c <= 3; c++) if ((a || b || c) && a * u[0] + b * u[1] + c * u[2] === 0) orth.push([a, b, c]);
      A = until(() => shift([pick(orth), pick(orth), pick(orth)], l), M => maxAbs(M) <= 5 && zeros(M) <= 2 && !triangular(M));
    }
    const Au = apply(A, u), n = u.length;
    return { q: `$A=${mat(A)}$ et $u=${vec(u)}$`, a: `$\\lambda=${l}$, car $Au=${vec(Au)}${l === 0 ? '' : `=${l === 1 ? '' : l === -1 ? '-' : l}u`}$`,
      h: 'une seule coordonnée de $Au$ suffit : la comparer à la coordonnée correspondante de $u$ (en choisir une non nulle)',
      chk: [{ k: 'val', f: `lambda ANS: list(${py(A)}*Matrix(${J(u)})-ANS*Matrix(${J(u)}))` },
        { k: 'tuples', f: `lambda T: [len(T)-1, len(T[0])-${n}]+list(Matrix(T[0])-${py(A)}*Matrix(${J(u)}))` }] };
  } },

  { id: '33.G2', c: 33, l: 1, t: 'Vecteur propre associé à une valeur propre (2×2)', k: 'Donner un vecteur propre de $A$ associé à la valeur propre $\\lambda$ indiquée.', make() {
    const l = pick([-3, -2, -1, -1, 0, 1, 1, 2, 2, 3, 4, 5]);
    // A - l·I = N of rank 1, whose rows are orthogonal to v
    const [A, v, N] = until(() => {
      const [p, q] = prim([nz(-3, 3), nz(-3, 3)]), k = ri(-2, 3), j = ri(-2, 3), N = [[-k * q, k * p], [-j * q, j * p]];
      return [shift(N, l), [p, q], N];
    }, ([M, , N]) => maxAbs(N) > 0 && maxAbs(M) <= 6 && (M[0][1] || M[1][0]) && (zeros(M) === 0 || ri(0, 3) === 0));
    const why = l === 0 ? 'c’est un vecteur non nul du noyau de $A$, dont les lignes sont proportionnelles' : `car $${shiftTex(l, 2)}=${mat(N)}$`;
    return { q: `$A=${mat(A)}$, $\\lambda=${l}$`, a: `$${vec(v)}$, ou tout vecteur non nul colinéaire, ${why}`,
      h: 'les lignes de $A-\\lambda I_2$ sont proportionnelles : il reste une seule équation $ax+by=0$, dont $(b,-a)$ est solution',
      chk: [{ k: 'tuples', f: `lambda T: (lambda N: [len(T)-1, len(T[0])-2, any(c != 0 for c in T[0]), len(N.nullspace())-1]+list(N*Matrix(T[0])))(${py(A)}-(${l})*eye(2))` },
        { k: 'txt', f: `lambda ANS: (lambda L: [len(L)-${l === 0 ? 0 : 1}]+[v for M in L for v in M-(${py(A)}-(${l})*eye(2))])(c33_mats(ANS))` }] };
  } },

  { id: '33.G3', c: 33, l: 1, t: 'Spectre d’une matrice triangulaire, inversibilité', k: 'Donner le spectre de $A$. La matrice $A$ est-elle inversible ?', make() {
    const withZero = ri(0, 9) < 4;
    const d = until(() => {
      const [a, b, c] = shuffled([-3, -2, -1, 0, 1, 2, 3, 4, 5]);
      return pick([[a, b, c], [a, b, c], [a, b, c], [a, a, b], [a, b, a], [b, a, a], [a, a, a]]);
    }, v => v.includes(0) === withZero);
    const o = until(() => [ri(-4, 5), ri(-4, 5), ri(-4, 5)], v => v.filter(Boolean).length >= 2);
    const U = [[d[0], o[0], o[1]], [0, d[1], o[2]], [0, 0, d[2]]], A = ri(0, 1) ? U : transpose(U);
    return { q: `$A=${mat(A)}$`, a: `$\\Sp(A)=\\{${asc(d)}\\}$ ; ${withZero ? '$A$ n’est pas inversible, car $0$ est valeur propre' : '$A$ est inversible, car $0$ n’est pas valeur propre'}`,
      h: 'les valeurs propres d’une matrice triangulaire sont ses coefficients diagonaux ; $A$ est inversible si et seulement si $0$ n’est pas valeur propre',
      chk: [{ k: 'set', f: `lambda S: [sameset(S, list(${py(A)}.eigenvals()))]` },
        { k: 'txt', f: `lambda ANS: [('$A$ n’est pas inversible' in ANS) == (${py(A)}.rank() < 3), ('$A$ est inversible' in ANS) == (${py(A)}.rank() == 3)]` }] };
  } },

  { id: '33.G4', c: 33, l: 1, t: 'Trace et valeurs propres', make() {
    const t = pick(['two', 'two', 'three', 'three', 'three', 'double', 'double', 'dim', 'dim']);
    const h = 'pour une matrice diagonalisable, la trace est la somme des valeurs propres, chacune comptée autant de fois que la dimension de son sous-espace propre';
    if (t === 'two') {
      // the eigenvalues are drawn again at each try: when they are far apart, no conjugate has small entries
      const [[l1, l2], A] = until(() => { const d = [ri(-4, 6), ri(-4, 6)], P = unimod2(); return [d, mul(mul(P, diagm(d)), inv2(P))]; },
        ([[x, y], M]) => x !== y && maxAbs(M) <= 9 && M[0][1] && M[1][0]);
      return { q: `$A=${mat(A)}$ admet deux valeurs propres distinctes, dont $${l1}$ : l’autre valeur propre`, a: `$${l2}$, car la somme des deux valeurs propres est $\\tr A=${l1 + l2}$`, h,
        chk: { k: 'val', f: `lambda ANS: [sameset([${l1}, ANS], list(${py(A)}.eigenvals())), len(${py(A)}.eigenvals())-2]` } };
    }
    if (t === 'three') {
      // the eigenvalues are drawn again at each try: for some triples no conjugate passes the filter
      const [[l1, l2, l3], A] = until(() => { const d = shuffled([-3, -2, -1, 0, 1, 2, 3, 4, 5]).slice(0, 3); return [d, conj3(d)]; },
        ([, M]) => maxAbs(M) <= 6 && zeros(M) <= 2 && !triangular(M));
      return { q: `$A=${mat(A)}$ admet trois valeurs propres distinctes, dont $${l1}$ et $${l2}$ : la troisième`, a: `$${l3}$, car la somme des trois valeurs propres est $\\tr A=${l1 + l2 + l3}$`, h,
        chk: { k: 'val', f: `lambda ANS: [sameset([${l1}, ${l2}, ANS], list(${py(A)}.eigenvals())), len(${py(A)}.eigenvals())-3]` } };
    }
    if (t === 'double') {
      const [[m, l], A] = until(() => { const [m, l] = shuffled([-3, -2, -1, 1, 2, 3, 4, 5]); return [[m, l], conj3([m, m, l])]; },
        ([, M]) => maxAbs(M) <= 6 && zeros(M) <= 2 && !triangular(M));
      return { q: `$A=${mat(A)}$ est diagonalisable, $\\Sp(A)=\\{${m},\\lambda\\}$ et $\\dim E_{${m}}(A)=2$ : $\\lambda$`, a: `$\\lambda=${l}$, car $\\tr A=${2 * m + l}=2\\times${br(m)}+\\lambda$`, h,
        chk: { k: 'val', f: `lambda ANS: [${py(A)}.eigenvals() == {${m}: 2, ANS: 1}, len((${py(A)}-(${m})*eye(3)).nullspace())-2, ${py(A)}.is_diagonalizable()]` } };
    }
    const n = pick([3, 3, 4]), [x, y] = shuffled([-3, -2, -1, 1, 2, 3, 4, 5]), k = ri(1, n - 1), T = k * x + (n - k) * y;
    return { q: `$A\\in\\mathcal{M}_${n}(\\R)$ est diagonalisable, $\\Sp(A)=\\{${asc([x, y])}\\}$ et $\\tr A=${T}$ : $\\dim E_{${x}}(A)$`, a: `$${k}$, car $${T}=${k}\\times${br(x)}+${n - k}\\times${br(y)}$`, h,
      chk: { k: 'val', f: `lambda ANS: [[k for k in range(1, ${n}) if diag(*([${x}]*k+[${y}]*(${n}-k))).trace() == ${T}] == [ANS]]` } };
  } },

  { id: '33.G5', c: 33, l: 1, t: 'Valeurs propres de $Q(A)$', make() {
    const h = 'si $AX=\\lambda X$, alors $A^kX=\\lambda^kX$, donc $Q(A)X=Q(\\lambda)X$ ; si $A$ est inversible, $A^{-1}X=\\frac{1}{\\lambda}X$';
    if (ri(0, 1)) {
      // on an eigenvector
      const l = pick([-3, -2, -1, 0, 1, 2, 2, 3, 3, 4]);
      const [tex, f, Q, wrap, needInv] = until(() => someQ(false), ([tex, f, , , inv]) => !(inv && (l === 0 || Math.abs(l) === 1)) && !(tex === 'A^3' && Math.abs(l) > 3) && Math.abs(f(l)[0]) <= 40);
      const [n, d] = f(l), QA = wrap ? `(${tex})` : tex;
      const res = n === 0 ? '0' : (d === 1 ? (n === 1 ? '' : n === -1 ? '-' : n) : fl([n, d])) + 'X';
      return { q: `$A\\in\\mathcal{M}_n(\\R)$${needInv ? ' inversible' : ''} et $X$ non nul tel que $AX=${l === 0 ? '0' : (l === 1 ? '' : l === -1 ? '-' : l) + 'X'}$ : exprimer $${QA}X$ en fonction de $X$`, a: `$${QA}X=${res}$`, h,
        chk: { k: 'val', f: `lambda ANS: (lambda M, I, v: list((${Q})*v-ANS.subs(X, 1)*v))(Matrix([[${l}, 1], [0, 7]]), eye(2), Matrix([1, 0]))` } };
    }
    // on the spectrum of a diagonalisable matrix
    const sp = asc(until(() => { const s = shuffled([-3, -2, -1, 0, 1, 2, 3, 4]).slice(0, ri(2, 3)); return ri(0, 2) ? s : [...s.slice(1), -s[1]]; }, s => new Set(s).size === s.length));
    const [tex, f, Q] = until(() => someQ(sp.length === 3), ([tex, f, , , inv]) => !(inv && sp.includes(0)) && !(tex === 'A^3' && maxAbs([sp]) > 3) && sp.every(x => Math.abs(f(x)[0]) <= 40));
    const img = [];
    for (const v of sp.map(f).sort((p, q) => p[0] * q[1] - q[0] * p[1])) if (!img.length || String(img[img.length - 1]) !== String(v)) img.push(v);
    return { q: `$A\\in\\mathcal{M}_n(\\R)$ diagonalisable, $\\Sp(A)=\\{${sp}\\}$ : $\\Sp(${tex})$`, a: `$\\Sp(${tex})=\\{${img.map(fl)}\\}$`, h: h + ' ; $A$ étant diagonalisable, $Q(A)$ n’a pas d’autre valeur propre que les $Q(\\lambda)$',
      chk: { k: 'set', f: `lambda S: (lambda M, I: [sameset(S, list((${Q}).eigenvals()))])(c33_conj(${J(sp)}), eye(${sp.length}))` } };
  } },

  { id: '33.G6', c: 33, l: 1, t: 'Dimension d’un sous-espace propre', k: 'Donner la dimension du sous-espace propre $E_\\lambda(A)=\\Ker(A-\\lambda I_3)$.', make() {
    const type = pick(['tri', 'tri', 'tri', 'r1', 'r1', 'r2', 'r2']), want = type === 'r1' ? 2 : type === 'r2' ? 1 : pick([1, 2, 2]);
    const [A, l] = until(() => {
      if (type === 'tri') {
        // triangular with a repeated diagonal entry
        const [a, b] = shuffled([-3, -2, -1, 0, 1, 2, 3, 4]), d = pick([[a, a, b], [a, b, a], [b, a, a], [a, a, a]]), o = [ri(-3, 4), ri(-3, 4), ri(-3, 4)];
        const U = [[d[0], o[0], o[1]], [0, d[1], o[2]], [0, 0, d[2]]];
        return [ri(0, 1) ? U : transpose(U), d.includes(b) && want === 1 && ri(0, 3) === 0 ? b : a, o.filter(Boolean).length >= 2];
      }
      const l = pick([-3, -2, -1, 0, 1, 1, 2, 2, 3, 4]), r = dir3();
      let N;
      if (type === 'r1') N = [0, 1, 2].map(() => pick([1, 1, -1, 2, -2, 3, 0])).map(k => r.map(v => k * v));
      else { const k = pick([1, -1, 2, -2, 0]); N = shuffled([r, r.map(v => k * v), [ri(-3, 3), ri(-3, 3), ri(-3, 3)]]); if (ri(0, 1)) N = transpose(N); }
      return [shift(N, l), l, N.filter(row => row.some(Boolean)).length >= 2];
    }, ([M, l, ok]) => ok && maxAbs(M) <= 6 && 3 - rank(shift(M, -l)) === want && (type === 'tri' || zeros(M) <= 3));
    const N = shift(A, -l), r = rank(N);
    return { q: `$A=${mat(A)}$ : $\\dim E_{${l}}(A)$`, a: `$${3 - r}$, car ${l === 0 ? '$A$' : `$${shiftTex(l, 3)}=${mat(N)}$`} est de rang $${r}$`,
      h: '$\\dim E_\\lambda(A)=3-\\rg(A-\\lambda I_3)$ : retrancher $\\lambda$ sur la diagonale, puis lire le rang (lignes ou colonnes nulles, proportionnelles ?)',
      chk: [{ k: 'val', f: `lambda ANS: [ANS-len((${py(A)}-(${l})*eye(3)).nullspace())]` },
        { k: 'txt', f: `lambda ANS: (lambda N, L: [len(L)-${l === 0 ? 0 : 1}, int(re.search(r'de rang \\$(\\d)\\$', ANS).group(1))-N.rank()]+[v for M in L for v in M-N])(${py(A)}-(${l})*eye(3), c33_mats(ANS))` }] };
  } },

  { id: '33.G7', c: 33, l: 1, t: 'Polynôme annulateur : valeurs propres possibles', k: 'Quelles sont les valeurs propres réelles possibles de $A$ ?', make() {
    const { c, roots, f, moved } = annul(), d = c.length - 1, inA = (co, k) => [co, k === 0 ? 'I_n' : pw('A', k)];
    const rel = moved ? `${pw('A', d)}=${sum(c.slice(0, d).map((co, k) => inA(-co, k)).reverse())}` : `${sum(c.map(inA).reverse())}=0`;
    const P = poly(c, 'X'), q = `$A\\in\\mathcal{M}_n(\\R)$ vérifie $${rel}$`, h = 'toute valeur propre de $A$ est racine de tout polynôme annulateur de $A$ : écrire un tel polynôme et chercher ses racines réelles';
    if (!roots.length) return { q, a: `aucune : $${P}$ est annulateur de $A$ et n’a pas de racine réelle`, h,
      chk: { k: 'txt', f: `lambda ANS: [ANS.startswith('aucune : $'), len(real_roots(Poly(${ppy(c, 'X')}, X))) == 0, expand(tex(re.search(r'\\$(.*?)\\$', ANS).group(1))-(${ppy(c, 'X')}))]` } };
    return { q, a: `$\\{${roots}\\}$ : les racines réelles du polynôme annulateur $${P}=${f}$`, h,
      chk: [{ k: 'set', f: `lambda S: [sameset(S, real_roots(Poly(${ppy(c, 'X')}, X))), len(S)-len(set(real_roots(Poly(${ppy(c, 'X')}, X))))]` },
        { k: 'txt', f: `lambda ANS: [expand(tex(s)-(${ppy(c, 'X')})) for s in re.findall(r'\\$(.*?)\\$', ANS)[1].split('=')]` }] };
  } },

  { id: '33.G8', c: 33, l: 2, t: 'Valeurs propres évidentes et trace', k: 'On admet que $A$ est diagonalisable. Donner son spectre.', make() {
    const [A, ev, why] = until(evident, ([M, ev, , ok]) => ok && new Set(ev).size === ev.length && maxAbs(M) <= 6 && zeros(M) <= (M.length === 2 ? 0 : 4) && maxAbs([ev]) <= 12);
    return { q: `$A=${mat(A)}$`, a: `$\\Sp(A)=\\{${asc(ev)}\\}$ : ${why}`,
      h: 'chercher les valeurs propres évidentes (somme constante sur les lignes, colonnes proportionnelles ou lignes égales, colonne réduite à son coefficient diagonal, rang $1$), puis utiliser la trace',
      chk: [{ k: 'set', f: `lambda S: [sameset(S, list(${py(A)}.eigenvals())), ${py(A)}.is_diagonalizable()]` },
        { k: 'txt', f: `lambda ANS: c33_claims(ANS, ${py(A)})` }] };
  } },

  { id: '33.G9', c: 33, l: 2, t: 'Vecteur propre associé à une valeur propre (3×3)', k: 'Donner un vecteur propre de $A$ associé à la valeur propre $\\lambda$ indiquée.', make() {
    const byCols = ri(0, 4) < 3;
    const [A, l, v] = until(() => {
      if (byCols) {
        // A - l·I has a visible relation between its columns
        const l = pick([-3, -2, -1, 0, 1, 1, 2, 2, 3, 4]), c1 = [ri(-3, 3), ri(-3, 3), ri(-3, 3)], c2 = [ri(-3, 3), ri(-3, 3), ri(-3, 3)];
        const [al, be] = pick([[1, 1], [1, 1], [1, -1], [1, -1], [-1, -1], [1, 0], [-1, 0], [2, 0], [-2, 0]]), s = shuffled([0, 1, 2]);
        const cols = [c1, c2, c1.map((x, i) => al * x + be * c2[i])], rel = [al, be, -1], N = transpose(s.map(j => cols[j]));
        return [shift(N, l), l, prim(s.map(j => rel[j])), N];
      }
      // triangular with three distinct diagonal entries, the eigenvalue not being the one with an obvious eigenvector
      const d = shuffled([-3, -2, -1, 0, 1, 2, 3, 4, 5]).slice(0, 3), o = [nz(-3, 3), ri(-3, 3), nz(-3, 3)], up = ri(0, 1) === 1;
      const U = [[d[0], o[0], o[1]], [0, d[1], o[2]], [0, 0, d[2]]], M = up ? U : transpose(U), l = up ? d[ri(1, 2)] : d[ri(0, 1)], N = shift(M, -l);
      return [M, l, ker3(N), N];
    }, ([M, , v, N]) => rank(N) === 2 && maxAbs(M) <= 6 && maxAbs([v]) <= 4 && v.filter(Boolean).length >= 2 && N.every(r => r.some(Boolean) || !byCols) && zeros(M) <= (byCols ? 2 : 4) && (!byCols || !triangular(M)));
    const N = shift(A, -l), rel = `$${sum(v.map((c, i) => [c, `C_${i + 1}`]))}=0$`;
    const why = byCols ? (l === 0 ? `entre les colonnes de $A$, ${rel}` : `entre les colonnes de $${shiftTex(l, 3)}=${mat(N)}$, ${rel}`)
      : (l === 0 ? 'c’est un vecteur non nul du noyau de $A$' : `on résout le système triangulaire de matrice $${shiftTex(l, 3)}=${mat(N)}$`);
    return { q: `$A=${mat(A)}$, $\\lambda=${l}$`, a: `$${vec(v)}$, ou tout vecteur non nul colinéaire : ${why}`,
      h: byCols ? 'retrancher $\\lambda$ sur la diagonale, puis chercher une relation entre les colonnes de $A-\\lambda I_3$ : si $aC_1+bC_2+cC_3=0$, alors $(a,b,c)$ convient'
        : 'retrancher $\\lambda$ sur la diagonale : le système $(A-\\lambda I_3)X=0$ est triangulaire, il se résout de proche en proche',
      chk: [{ k: 'tuples', f: `lambda T: (lambda N: [len(T)-1, len(T[0])-3, any(c != 0 for c in T[0]), len(N.nullspace())-1]+list(N*Matrix(T[0])))(${py(A)}-(${l})*eye(3))` },
        { k: 'txt', f: `lambda ANS: (lambda N, L, R: [len(L)-${l === 0 ? 0 : 1}, len(R)-${byCols ? 1 : 0}]+[v for M in L for v in M-N]+[v for s in R for v in N*Matrix(c33_lin(s, ['C_1', 'C_2', 'C_3']))]+[any(c33_lin(s, ['C_1', 'C_2', 'C_3'])) for s in R])(${py(A)}-(${l})*eye(3), c33_mats(ANS), re.findall(r'\\$([^$]*C_\\d[^$]*)=0\\$', ANS))` }] };
  } },

  { id: '33.G10', c: 33, l: 2, t: 'Polynôme caractéristique, valeurs propres complexes (MP)', k: 'Donner le polynôme caractéristique de $A$, puis ses valeurs propres complexes.', make() {
    // trace 2a, determinant a² + B: eigenvalues a ± i√B
    const [A, a, B] = until(() => {
      const a = ri(-3, 3), m = ri(-3, 3), B = pick([1, 1, 1, 4, 4, 9, 2, 3]), K = m * m + B, c = pick([1, 2, 3, 4, 5, 6].filter(v => K % v === 0)) * pick([1, -1]);
      return [[[a + m, c], [-K / c, a - m]], a, B];
    }, ([M]) => maxAbs(M) <= 6);
    const b = Math.round(Math.sqrt(B)), sq = b * b === B, im = s => (sq ? cplx(a, s * b) : sum([[a, ''], [s, `i\\sqrt{${B}}`]]));
    return { q: `$A=${mat(A)}$`, a: `$\\chi_A=${poly([a * a + B, -2 * a, 1], 'X')}$ ; valeurs propres : $${im(1)}$ et $${im(-1)}$`,
      h: '$\\chi_A=X^2-\\tr(A)\\,X+\\det A$ ; discriminant strictement négatif : deux racines complexes conjuguées',
      chk: { k: 'vals', f: `lambda ANS: [len(ANS)-3, expand(ANS[0]-(X*eye(2)-${py(A)}).det()), sameset(ANS[1:], list(${py(A)}.eigenvals()))]` } };
  } },
];
