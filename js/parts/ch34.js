// Chapter 34 — Diagonalisation et polynômes de matrices (second year of both tracks: MP and ECG maths
// approfondies): diagonalisable or not, reading P^{-1}AP, A^n on eigenvectors, diagonalising a 2×2 matrix,
// A^n from an annihilating polynomial, similar matrices; four families flagged (MP): Cayley-Hamilton in size 2,
// minimal polynomial, characteristic polynomial, exponential of a matrix.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read by tools/verify_gen.py only
// (its helpers c34_* are in tools/chk/ch34.py).
import { ri, pick, nz, gcd, until, shuffled, mat, fr, fl, fsum, sum, psum, pfsum, pw, poly, pn, lin, factors, py } from '../gen.js';
import { mul, madd, scal, ident, diagm, trace, det2, transpose, rank, prim } from './lib-lin.js';

const J = JSON.stringify;
const VALS = [-3, -2, -1, 0, 1, 2, 3, 4, 5];
const maxAbs = M => Math.max(...M.flat().map(Math.abs));
const zeros = M => M.flat().filter(v => !v).length;
const asc = a => [...new Set(a)].sort((x, y) => x - y);
const shift = (N, l) => madd(N, ident(N.length), l);                      // N + l·I
const isDiag = M => M.every((r, i) => r.every((v, j) => i === j || !v));
// "a, b et c"
const enumer = a => (a.length < 2 ? a.join('') : `${a.slice(0, -1).join(', ')} et ${a[a.length - 1]}`);
const list = a => enumer(a.map(v => `$${v}$`));
// a number in a product or under a power: brackets when negative
const br = v => (v < 0 ? `(${v})` : String(v));
// "2u", "-u", "u"
const co = (c, body) => (c === 1 ? '' : c === -1 ? '-' : c) + body;
// "Au=2u", "Au=0"
const eigen = (name, l) => `A${name}=${l === 0 ? '0' : co(l, name)}`;
// a chain of equalities without null links or consecutive repetitions
const eqs = parts => parts.filter(p => p !== null).filter((p, i, a) => p !== a[i - 1]).join('=');
// "A-2I_3", "A+I_3", "A" for the matrix A - l·I_n, and "2I_3", "-I_3", "0" for l·I_n
const shiftTex = (l, n, M = 'A') => (l === 0 ? M : `${M}${l > 0 ? '-' : '+'}${Math.abs(l) === 1 ? '' : Math.abs(l)}I_${n}`);
const lamI = (l, n) => (l === 0 ? '0' : co(l, `I_${n}`));
// "\rg(A-2I_3)=1", "\rg A=1"
const rkTex = (l, n, r, M = 'A') => (l === 0 ? `\\rg ${M}=${r}` : `\\rg(${shiftTex(l, n, M)})=${r}`);
// integer 2×2 matrix of determinant ±1 with at most one zero, and its inverse
const unimod2 = () => until(() => [[ri(-2, 3), ri(-2, 3)], [ri(-2, 3), ri(-2, 3)]], M => Math.abs(det2(M)) === 1 && zeros(M) <= 1);
const inv2 = M => { const d = det2(M); return [[M[1][1] / d, -M[0][1] / d], [-M[1][0] / d, M[0][0] / d]].map(r => r.map(v => v + 0)); };
// triangular matrix of diagonal d; o: the entries above the diagonal, row by row; up = false: its transpose
function tri(d, o, up = true) {
  let k = 0;
  const U = d.map((v, i) => d.map((_, j) => (i === j ? v : j > i ? o[k++] : 0)));
  return up ? U : transpose(U);
}
// n(n-1)/2 entries for tri(), at least `min` of them non-zero
const offs = (n, min = 1) => until(() => Array.from({ length: n * (n - 1) / 2 }, () => ri(-3, 4)), o => o.filter(Boolean).length >= min);
// 2×2 matrices of trace 0 and determinant 1: A² = -I_2
const NOREAL = [[[0, -1], [1, 0]], [[0, 1], [-1, 0]], [[1, -2], [1, -1]], [[2, -5], [1, -2]], [[1, -1], [2, -1]], [[-1, 2], [-1, 1]], [[2, 5], [-1, -2]], [[3, -5], [2, -3]], [[1, 2], [-1, -1]]];
// a triangular 3×3 matrix of diagonal (l, l, m) in some order, with rank(A - l·I) = want (1: diagonalisable, 2: not)
function twice(want) {
  return until(() => {
    const [l, m] = shuffled(VALS), d = pick([[l, l, m], [l, m, l], [m, l, l]]);
    return [tri(d, offs(3), ri(0, 1) === 1), l, m];
  }, ([M, l]) => rank(shift(M, -l)) === want && !isDiag(M));
}

// ---------- 34.G1: is A diagonalisable? returns [A, answer, one more check or nothing] ----------
function diagCase() {
  const t = pick(['dist', 'dist', 'one', 'one', 'sym', 'sym', 'diag', 'rk', 'rk', 'rk', 'noreal', 'gen', 'gen', 'gen']);
  if (t === 'dist') {
    const n = pick([2, 3, 3]), d = shuffled(VALS).slice(0, n);
    return [tri(d, offs(n, n - 1), ri(0, 1) === 1), `Oui : $${n}$ valeurs propres distinctes, ${list(asc(d))} (la diagonale de $A$, qui est triangulaire)`];
  }
  if (t === 'one') {
    const n = pick([2, 3, 3]), l = pick(VALS);
    return [tri(Array(n).fill(l), offs(n), ri(0, 1) === 1), `Non : la seule valeur propre est $${l}$ et $A\\neq ${lamI(l, n)}$ (diagonalisable, $A$ serait semblable à $${lamI(l, n)}$, donc égale à $${lamI(l, n)}$)`];
  }
  if (t === 'sym') {
    const n = pick([2, 3, 3]);
    const A = until(() => {
      const M = ident(n);
      for (let i = 0; i < n; i++) for (let j = i; j < n; j++) M[i][j] = M[j][i] = ri(-3, 5);
      return M;
    }, M => zeros(M) <= (n === 2 ? 0 : 2) && !isDiag(M));
    return [A, 'Oui : $A$ est symétrique réelle'];
  }
  if (t === 'diag') {
    const [a, b] = shuffled(VALS);
    return [diagm(pick([[a, a, b], [a, b, a], [b, a, a], [a, a, a], [a, a]])), 'Oui : $A$ est déjà diagonale'];
  }
  if (t === 'rk') {
    const r = pick([1, 2]), [A, l, m] = twice(r);
    return [A, `${r === 1 ? 'Oui' : 'Non'} : $${rkTex(l, 3, r)}$ donc $\\dim E_{${l}}(A)=${3 - r}$, et $\\dim E_{${m}}(A)=1$ : la somme vaut $${r === 1 ? '3' : '2<3'}$`];
  }
  if (t === 'noreal') return [pick(NOREAL), 'Non : $A^2=-I_2$, donc $A$ n’a aucune valeur propre réelle (elle vérifierait $\\lambda^2=-1$)'];
  // 2×2, not triangular: the equation (a-λ)(d-λ)-bc = 0, with two distinct roots or a double one (no root 0)
  const jordan = ri(0, 2) === 0, L = '\\lambda';
  const [A, ev] = until(() => {
    if (jordan) {
      const l = nz(-3, 4), p = nz(-2, 2), q = nz(-2, 2), k = pick([1, -1]);
      return [shift([[k * p * q, -k * p * p], [k * q * q, -k * p * q]], l), [l, l]];
    }
    const d = [nz(-4, 5), nz(-4, 5)], P = unimod2();
    return [mul(mul(P, diagm(d)), inv2(P)), d];
  }, ([M, d]) => (jordan || d[0] !== d[1]) && maxAbs(M) <= 7 && M.flat().every(Boolean));
  const [[a, b], [c, d]] = A;
  const eqn = eqs([`(${a}-${L})(${d}-${L})${b * c > 0 ? '-' : '+'}${Math.abs(b * c)}`, poly([a * d - b * c, -a - d, 1], L), factors(ev, L)]);
  const more = { k: 'txt', f: `lambda ANS: [expand(tex(s)-(${py(A)}-Symbol('lambda')*eye(2)).det()) for s in re.search(r'\\$(.*?)\\$', ANS).group(1).split('=')]` };
  if (jordan) return [A, `Non : $${eqn}$ : la seule valeur propre est $${ev[0]}$ et $A\\neq ${lamI(ev[0], 2)}$`, more];
  return [A, `Oui : $${eqn}$ : $2$ valeurs propres distinctes, ${list(asc(ev))}`, more];
}

// ---------- 34.G6: are A and B similar? returns [A, B, answer] ----------
function simCase() {
  const t = pick(['tr', 'tr', 'rk', 'rk', 'sp', 'sp', 'scal', 'yes', 'yes', 'yes', 'yes', 'rkl', 'rkl']);
  const swap = P => (ri(0, 1) ? P : [P[1], P[0]]);
  if (t === 'tr') {
    const n = pick([2, 2, 3]), R = () => Array.from({ length: n }, () => Array.from({ length: n }, () => (n === 2 ? ri(-3, 5) : ri(-2, 3))));
    const [A, B] = until(() => [R(), R()], ([M, N]) => [1, 2].includes(Math.abs(trace(M) - trace(N))) && zeros(M) <= n - 1 && zeros(N) <= n - 1);
    return [A, B, `Non : $\\tr A=${trace(A)}\\neq\\tr B=${trace(B)}$`];
  }
  if (t === 'rk') {
    // same trace, ranks 1 and 2
    const n = pick([2, 2, 3]);
    const [A, B] = swap(until(() => {
      if (n === 2) {
        const p = nz(-3, 3), q = nz(-3, 3), k = pick([1, -1, 2, -2]), M = [[p, q], [k * p, k * q]], x = ri(-3, 4);
        return [M, [[x, nz(-3, 4)], [nz(-3, 4), trace(M) - x]]];
      }
      const u = [0, 1, 2].map(() => pick([1, 1, -1, 2, -2])), r = [0, 1, 2].map(() => nz(-2, 3)), s = [0, 1, 2].map(() => ri(-2, 3)), k = pick([1, -1, 2]);
      return [u.map(x => r.map(y => x * y)), shuffled([s, s.map(v => k * v), [0, 1, 2].map(() => ri(-3, 3))])];
    }, ([M, N]) => rank(M) === 1 && rank(N) === 2 && trace(M) === trace(N) && maxAbs(M) <= 6 && maxAbs(N) <= 6 && zeros(N) <= n - 1));
    return [A, B, `Non : $\\rg A=${rank(A)}$ et $\\rg B=${rank(B)}$`];
  }
  if (t === 'sp') {
    // triangular, same trace, different eigenvalues
    const n = pick([2, 2, 3]), D = () => Array.from({ length: n }, () => ri(-3, 5));
    const [dA, dB] = until(() => [D(), D()], ([x, y]) => trace(diagm(x)) === trace(diagm(y)) && String(asc(x)) !== String(asc(y)));
    return [tri(dA, offs(n), ri(0, 1) === 1), tri(dB, offs(n), ri(0, 1) === 1), `Non : $\\Sp(A)=\\{${asc(dA)}\\}$ et $\\Sp(B)=\\{${asc(dB)}\\}$`];
  }
  if (t === 'scal') {
    const n = pick([2, 2, 3]), l = nz(-3, 5), S = lamI(l, n);
    const [A, B] = swap([scal(l, ident(n)), tri(Array(n).fill(l), offs(n), ri(0, 1) === 1)]);
    return [A, B, `Non : la seule matrice semblable à $${S}$ est elle-même, car $P^{-1}(${S})P=${S}$`];
  }
  if (t === 'yes') {
    const n = pick([2, 3, 3]), d = shuffled(VALS).slice(0, n);
    const [A, B] = swap(until(() => [tri(shuffled(d), offs(n, n - 1), ri(0, 1) === 1), ri(0, 3) ? tri(shuffled(d), offs(n, n - 1), ri(0, 1) === 1) : diagm(shuffled(d))], ([M, N]) => J(M) !== J(N)));
    return [A, B, `Oui : les mêmes $${n}$ valeurs propres distinctes, ${list(asc(d))} : $A$ et $B$ sont semblables à la même matrice diagonale`];
  }
  // same diagonal (l, l, m), but the ranks of M - l·I differ
  const [[M, l], [N]] = until(() => { const one = twice(1); return [one, until(() => twice(2), ([, x, y]) => x === one[1] && y === one[2])]; }, () => true);
  const [A, B] = swap([M, N]);
  return [A, B, `Non : $${rkTex(l, 3, rank(shift(A, -l)), 'A')}$ et $${rkTex(l, 3, rank(shift(B, -l)), 'B')}$`];
}

// ---------- 34.G8: minimal polynomials. returns [A, the polynomial, why] ----------
function minCase() {
  const t = pick(['diag', 'diag', 'scal', 'jord2', 'jord3', 'jord3', 'proj', 'proj', 'sym', 'ones', 'dist', 'trap', 'trap', 'rot']);
  const [l, m] = shuffled([-3, -2, -1, 0, 1, 2, 3, 4]), up = ri(0, 1) === 1;
  if (t === 'diag') return [diagm(pick([[l, l, m], [l, m, l], [m, l, l]])), factors(asc([l, m])), '$A$ est diagonale, donc diagonalisable : $\\pi_A$ est le produit des $X-\\lambda$, chaque valeur propre $\\lambda$ étant prise une seule fois'];
  if (t === 'scal') { const n = pick([2, 3]), k = l || m; return [scal(k, ident(n)), lin(k), `$A=${lamI(k, n)}$, donc $${lin(k)}$ annule $A$`]; }
  if (t === 'jord2') {
    const N = l === 0 ? 'A' : shiftTex(l, 2);
    return [tri([l, l], [nz(-3, 3)], up), factors([l, l]), `$${N}\\neq0$ et $${l === 0 ? 'A' : `(${N})`}^2=0$`];
  }
  if (t === 'jord3') {
    // N = A - l·I is strictly triangular: N² ≠ 0 exactly when its two entries next to the diagonal are non-zero
    const cube = ri(0, 1) === 1, o = until(() => [ri(-3, 3), ri(-3, 3), ri(-3, 3)], ([a, , c]) => (cube ? a * c !== 0 : a * c === 0 && (a || c)));
    const N = l === 0 ? 'A' : shiftTex(l, 3), P = l === 0 ? 'A' : `(${N})`;
    return [tri([l, l, l], o, up), factors(cube ? [l, l, l] : [l, l]), cube ? `$${P}^2\\neq0$ et $${P}^3=0$` : `$${N}\\neq0$ et $${P}^2=0$`];
  }
  if (t === 'proj') {
    if (ri(0, 1)) {
      const A = until(() => { const P = unimod2(); return mul(mul(P, diagm([1, 0])), inv2(P)); }, M => maxAbs(M) <= 6 && M.flat().every(Boolean));
      return [A, 'X(X-1)', '$A$ est de rang $1$ et de trace $1$, donc $A^2=(\\tr A)A=A$ ; et $A$ n’est ni $0$ ni $I_2$'];
    }
    const a = nz(-3, 3), b = ri(-3, 3), A = pick([[[1, 0, a], [0, 1, b], [0, 0, 0]], [[1, a, b], [0, 0, 0], [0, 0, 0]], [[0, a, b], [0, 1, 0], [0, 0, 1]], [[0, 0, 0], [0, 0, 0], [a, b, 1]]]);
    return [up ? A : transpose(A), 'X(X-1)', '$A^2=A$ (calcul direct) ; et $A$ n’est ni $0$ ni $I_3$'];
  }
  if (t === 'sym') {
    const A = ri(0, 2) ? until(() => { const P = unimod2(); return mul(mul(P, diagm([1, -1])), inv2(P)); }, M => maxAbs(M) <= 7 && zeros(M) <= 1) : pick([[[0, 1], [1, 0]], [[0, -1], [-1, 0]], [[1, nz(-4, 4)], [0, -1]], [[-1, 0], [nz(-4, 4), 1]]]);
    return [A, '(X-1)(X+1)', '$A^2=I_2$ (trace nulle et déterminant $-1$) ; et $A$ n’est ni $I_2$ ni $-I_2$'];
  }
  if (t === 'ones') {
    const n = pick([2, 3, 3]), k = pick([1, 1, 2, -1]), s = k * n;
    return [ident(n).map(r => r.map(() => k)), factors([0, s]), `$A^2=${co(s, 'A')}$, et $A$ n’est pas proportionnelle à $I_${n}$`];
  }
  if (t === 'dist') {
    const n = pick([2, 3, 3]), d = shuffled(VALS).slice(0, n);
    return [tri(d, offs(n, n - 1), up), factors(d), `$A$ est triangulaire, avec $${n}$ valeurs propres distinctes : chacune est racine de $\\pi_A$, qui est donc de degré $${n}$`];
  }
  if (t === 'trap') {
    const r = pick([1, 2]), [A, x, y] = twice(r);
    return [A, factors(r === 1 ? [x, y] : [x, x, y]), r === 1 ? `$${rkTex(x, 3, 1)}$, donc $\\dim E_{${x}}(A)=2$ : $A$ est diagonalisable, et $\\pi_A$ est à racines simples`
      : `$${rkTex(x, 3, 2)}$, donc $\\dim E_{${x}}(A)=1$ : $A$ n’est pas diagonalisable, donc $\\pi_A$ n’est pas à racines simples`];
  }
  if (ri(0, 1)) return [pick(NOREAL), 'X^2+1', '$A^2=-I_2$ (trace nulle et déterminant $1$), et aucun polynôme de degré $1$ n’annule $A$'];
  const k = pick([2, 3]);
  return [up ? [[0, -k], [k, 0]] : [[0, k], [-k, 0]], `X^2+${k * k}`, `$A^2=-${k * k}I_2$, et aucun polynôme de degré $1$ n’annule $A$`];
}

export const FAMILIES = [
  { id: '34.G1', c: 34, l: 1, t: 'Diagonalisable ou non ?', k: 'La matrice $A$ est-elle diagonalisable dans $\\mathcal{M}_n(\\R)$ ? Répondre par oui ou non, avec la raison.', make() {
    const [A, a, more] = diagCase();
    return { q: `$A=${mat(A)}$`, a,
      h: 'symétrique réelle : diagonalisable ; triangulaire : les valeurs propres sont sur la diagonale ; $n$ valeurs propres distinctes : diagonalisable ; une seule valeur propre $\\lambda$ : diagonalisable seulement si $A=\\lambda I_n$ ; sinon, comparer $n$ à la somme des dimensions des sous-espaces propres',
      chk: [{ k: 'txt', f: `lambda ANS: c34_diag(ANS, ${py(A)})` }, ...(more ? [more] : [])] };
  } },

  { id: '34.G2', c: 34, l: 1, t: 'Lire $P^{-1}AP$ et ses invariants', make() {
    const t = pick(['cols', 'cols', 'cols', 'inv', 'inv', 'inv', 'inv', 'delta', 'delta']);
    if (t === 'cols') {
      // P is made of eigenvectors, in another order and up to factors
      const n = pick([2, 3, 3]), names = n === 2 ? ['u', 'v'] : ['u', 'v', 'w'];
      const lams = until(() => names.map(() => ri(-3, 5)), v => new Set(v).size >= Math.max(2, n - 1));
      const order = until(() => shuffled(names.map((_, i) => i)), o => o.some((v, i) => v !== i));
      const k = order.map(() => pick([1, 1, 1, -1, 2, -2, 3]));
      return { q: `$A\\in\\mathcal{M}_${n}(\\R)$ ; ${enumer(names.map(s => `$${s}$`))} forment une base de $\\R^${n}$, avec ${enumer(names.map((s, i) => `$${eigen(s, lams[i])}$`))} ; $P$ a pour colonnes, dans cet ordre, ${enumer(order.map((o, j) => `$${co(k[j], names[o])}$`))} : $P^{-1}AP$`,
        a: `$${mat(diagm(order.map(o => lams[o])))}$ : le $j$-ième coefficient diagonal est la valeur propre de la $j$-ième colonne de $P$ (la multiplier par un réel non nul ne change rien)`,
        h: 'chaque colonne de $P$ est un vecteur propre : $P^{-1}AP$ est diagonale, et ses coefficients diagonaux sont les valeurs propres, dans l’ordre des colonnes de $P$',
        chk: { k: 'mat', f: `lambda ANS: c34_cols(ANS, ${J(lams)}, ${J(order)}, ${J(k)})` } };
    }
    const n = pick([2, 3, 3]), D = d => `$A=PDP^{-1}$, avec $P$ inversible et $D=${mat(diagm(d))}$`, M = d => `c34_conj(diag(${d}))`;
    const h = '$A$ et $D$ sont semblables : même trace, même rang, mêmes valeurs propres ; et $A^k=PD^kP^{-1}$';
    if (t === 'delta') {
      const inv = ri(0, 2) === 0, d = until(() => Array.from({ length: n }, () => ri(-3, 4)), v => new Set(v).size >= n - 1 && (!inv || !v.includes(0)) && v.some(x => Math.abs(x) > 1));
      if (inv) return { q: `${D(d)} : la matrice diagonale $\\Delta$ telle que $A^{-1}=P\\Delta P^{-1}$`, a: `$${mat(diagm(d.map(v => fl(fr(1, v)))).map((r, i) => r.map((v, j) => (i === j ? v : 0))))}$, c’est-à-dire $D^{-1}$`, h,
        chk: { k: 'mat', f: `lambda ANS: (lambda P, D: P.inv()*(P*D*P.inv()).inv()*P-ANS)(c34_P(${n}), diag(${d}))` } };
      return { q: `${D(d)} : la matrice diagonale $\\Delta$ telle que $A^n=P\\Delta P^{-1}$ ($n\\geqslant 1$)`, a: `$${mat(diagm(d).map((r, i) => r.map((v, j) => (i !== j || v === 0 ? 0 : v === 1 ? 1 : pn(v)))))}$, c’est-à-dire $D^n$`, h,
        chk: { k: 'mat', n: [1, 5], f: `lambda ANS: (lambda P, D: P.inv()*(P*D*P.inv())**n*P-ANS)(c34_P(${n}), diag(${d}))` } };
    }
    const what = pick(['tr', 'tr2', 'rg', 'rg', 'rgl', 'sp', 'trinv']);
    const d = until(() => {
      const v = Array.from({ length: n }, () => ri(-3, 4));
      if (what === 'rg' && ri(0, 2)) v[ri(0, n - 1)] = 0;
      if ((what === 'rgl' || what === 'sp') && n === 3) v[ri(0, 1)] = v[2];
      return v;
    }, v => (what !== 'trinv' || (!v.includes(0) && v.some(x => Math.abs(x) > 1))) && v.some(Boolean) && (what !== 'rgl' || new Set(v).size > 1));
    const q = s => `${D(d)} : $${s}$`, val = expr => ({ k: 'val', f: `lambda ANS: [ANS-(${expr})]` });
    if (what === 'tr') return { q: q('\\tr A'), a: `$\\tr A=${eqs([sum(d.map(v => [v, ''])), String(trace(diagm(d)))])}$, la trace de $D$`, h, chk: val(`${M(d)}.trace()`) };
    if (what === 'tr2') return { q: q('\\tr(A^2)'), a: `$\\tr(A^2)=${eqs([d.map(v => `${br(v)}^2`).join('+'), String(d.reduce((s, v) => s + v * v, 0))])}$, la trace de $D^2$`, h, chk: val(`(${M(d)}**2).trace()`) };
    if (what === 'rg') { const r = d.filter(Boolean).length; return { q: q('\\rg A'), a: `$\\rg A=${r}$ : c’est le rang de $D$, le nombre de ses coefficients diagonaux non nuls`, h, chk: val(`${M(d)}.rank()`) }; }
    if (what === 'rgl') {
      const l = d[n - 1], r = d.filter(v => v !== l).length;
      return { q: q(`\\rg(${shiftTex(l, n)})`.replace(/^\\rg\(A\)$/, '\\rg A')), a: `$${rkTex(l, n, r)}$ : c’est le rang de $${shiftTex(l, n, 'D')}$, dont ${r === 0 ? 'tous les coefficients sont nuls' : (r > 1 ? `$${r}$ coefficients diagonaux sont non nuls` : 'un seul coefficient diagonal est non nul')}`, h, chk: val(`(${M(d)}-(${l})*eye(${n})).rank()`) };
    }
    if (what === 'sp') return { q: q('\\Sp(A)'), a: `$\\Sp(A)=\\{${asc(d)}\\}$ : les coefficients diagonaux de $D$`, h, chk: { k: 'set', f: `lambda S: [sameset(S, list(${M(d)}.eigenvals())), len(S)-${asc(d).length}]` } };
    const s = d.reduce((acc, v) => { const [p, q2] = fr(1, v); return fr(acc[0] * q2 + p * acc[1], acc[1] * q2); }, [0, 1]);
    return { q: q('\\tr(A^{-1})'), a: `$\\tr(A^{-1})=${eqs([fsum(d.map(v => [fr(1, v), ''])), fl(s)])}$, la trace de $D^{-1}$`, h, chk: val(`${M(d)}.inv().trace()`) };
  } },

  { id: '34.G3', c: 34, l: 1, t: '$A^n$ sur une combinaison de vecteurs propres', make() {
    const m = pick([2, 2, 3]), names = m === 3 ? ['u', 'v', 'w'] : pick([['u', 'v'], ['u', 'w'], ['v', 'w']]), what = pick(['n', 'n', 'n', 'n', 'k', 'k', 'inv']);
    const k = what === 'k' ? ri(2, 5) : 1;
    const [lams, cs] = until(() => [names.map(() => ri(-3, 4)), names.map(() => nz(-3, 4))], ([L, C]) => new Set(L).size === m && (what === 'k' ? L.filter(x => !x).length <= 1 : !L.includes(0))
      && L.some(x => Math.abs(x) > 1) && L.every((x, i) => Math.abs(C[i] * x ** k) <= 200));
    const given = `${enumer(names.map((s, i) => `$${eigen(s, lams[i])}$`))} ; $x=${sum(cs.map((c, i) => [c, names[i]]))}$`;
    const h = 'si $Au=\\lambda u$, alors $A^ku=\\lambda^ku$ (et $A^{-1}u=\\frac{1}{\\lambda}u$ si $A$ est inversible) ; on conclut par linéarité';
    const chk = e => ({ k: 'val', f: `lambda ANS: c34_pw(ANS, ${J(names)}, ${J(lams)}, ${J(cs)}, ${e})` });
    if (what === 'n') return { q: `${given} : $A^nx$`, a: `$A^nx=${sum(cs.map((c, i) => [c, pn(lams[i]) + names[i]]))}$ : chaque vecteur propre est multiplié par $\\lambda^n$`, h, chk: chk("'n'") };
    if (what === 'k') return { q: `${given} : $A^${k}x$`, a: `$A^${k}x=${sum(cs.map((c, i) => [c * lams[i] ** k, names[i]]))}$ : chaque vecteur propre est multiplié par $\\lambda^${k}$`, h, chk: chk(k) };
    return { q: `$A$ est inversible, ${given} : $A^{-1}x$`, a: `$A^{-1}x=${fsum(cs.map((c, i) => [fr(c, lams[i]), names[i]]))}$ : chaque vecteur propre est multiplié par $\\frac{1}{\\lambda}$`, h, chk: chk(-1) };
  } },

  { id: '34.G4', c: 34, l: 2, t: 'Diagonaliser une matrice 2×2', k: 'Donner une matrice diagonale $D$ et une matrice inversible $P$ telles que $A=PDP^{-1}$.', make() {
    const [d, A, P] = until(() => { const d = asc([ri(-4, 6), ri(-4, 6)]), P = unimod2(); return [d, mul(mul(P, diagm(d.length === 2 ? d : [0, 0])), inv2(P)), P]; },
      ([d, M]) => d.length === 2 && maxAbs(M) <= 9 && M[0][1] && M[1][0]);
    const Q = transpose(transpose(P).map(prim));
    return { q: `$A=${mat(A)}$${ri(0, 1) ? `, dont les valeurs propres sont $${d[0]}$ et $${d[1]}$` : ''}`,
      a: `$D=${mat(diagm(d))}$ et $P=${mat(Q)}$ ; toute matrice $P$ dont les colonnes sont des vecteurs propres pour $${d[0]}$, puis pour $${d[1]}$, convient`,
      h: '$\\lambda$ est valeur propre si et seulement si $A-\\lambda I_2$ n’est pas inversible, soit $(a-\\lambda)(d-\\lambda)-bc=0$ ; les lignes de $A-\\lambda I_2$ sont alors proportionnelles : si l’une est $(\\alpha,\\beta)$, le vecteur $(\\beta,-\\alpha)$ est propre',
      chk: { k: 'txt', f: `lambda ANS: (lambda D, P: [${py(A)}*P-P*D, P.det() != 0, D.is_diagonal()])(*c34_mats(ANS))` } };
  } },

  { id: '34.G5', c: 34, l: 2, t: '$A^n$ à partir d’un polynôme annulateur', make() {
    const p = pick([2, 3, 3]), I = `I_${p}`, k = ri(0, 3) ? 0 : ri(3, 5);
    const [a, b] = until(() => asc([nz(-3, 4), nz(-3, 4)]), v => v.length === 2 && (!k || Math.max(...v.map(Math.abs)) ** k <= 250));
    const form = pick(['fact', 'fact', 'dev', 'moved']);
    const rel = form === 'fact' ? `(${shiftTex(a, p)})(${shiftTex(b, p)})=0` : form === 'dev' ? `${sum([[1, 'A^2'], [-a - b, 'A'], [a * b, I]])}=0` : `A^2=${sum([[a + b, 'A'], [-a * b, I]])}`;
    const P = factors([a, b]), one = v => pn(v) || '1';
    const h = 'si $P(A)=0$ et si $R$ est le reste de la division de $X^n$ par $P$, alors $A^n=R(A)$ ; ici $R=\\alpha X+\\beta$, et $\\alpha$, $\\beta$ s’obtiennent en évaluant $X^n=PQ+R$ en chaque racine de $P$';
    if (k) {
      const al = (b ** k - a ** k) / (b - a), be = (b * a ** k - a * b ** k) / (b - a);
      return { q: `$A\\in\\mathcal{M}_${p}(\\R)$ vérifie $${rel}$ : exprimer $A^${k}$ comme combinaison linéaire de $A$ et $${I}$`,
        a: `$A^${k}=${sum([[al, 'A'], [be, I]])}$ : le reste de $X^${k}$ par $${P}$ est $${sum([[al, 'X'], [be, '']])}$ (il vaut $${a ** k}$ en $${a}$ et $${b ** k}$ en $${b}$)`, h,
        chk: { k: 'val', f: `lambda ANS: c34_annk(ANS, ${a}, ${b}, ${p}, ${k})` } };
    }
    const d = b - a, g = gcd(gcd(a, b), d), frac = (num, den) => (den === 1 ? `(${num})` : `\\frac{${num}}{${den}}`);
    const al = frac(psum([[1, pn(b)], [-1, pn(a)]]), d), be = frac(psum([[b / g, pn(a)], [-a / g, pn(b)]]), d / g);
    return { q: `$A\\in\\mathcal{M}_${p}(\\R)$ vérifie $${rel}$ : exprimer $A^n$ en fonction de $n$, $A$ et $${I}$`,
      a: `$A^n=${al}A+${be}${I}$ : le reste de $X^n$ par $${P}$ est $\\alpha X+\\beta$, avec $${sum([[a, '\\alpha'], [1, '\\beta']])}=${one(a)}$ et $${sum([[b, '\\alpha'], [1, '\\beta']])}=${one(b)}$`, h,
      chk: { k: 'val', f: `lambda ANS: c34_ann(ANS, ${a}, ${b}, ${p})` } };
  } },

  { id: '34.G6', c: 34, l: 1, t: 'Matrices semblables ?', k: 'Les matrices $A$ et $B$ sont-elles semblables ? Répondre par oui ou non, avec la raison.', make() {
    const [A, B, a] = simCase();
    return { q: `$A=${mat(A)}$ et $B=${mat(B)}$`, a,
      h: 'deux matrices semblables ont même trace, même rang, mêmes valeurs propres (et $A-\\lambda I_n$, $B-\\lambda I_n$ ont alors même rang) ; deux matrices qui ont les mêmes $n$ valeurs propres distinctes sont semblables à la même matrice diagonale',
      chk: { k: 'txt', f: `lambda ANS: c34_sim(ANS, ${py(A)}, ${py(B)})` } };
  } },

  { id: '34.G7', c: 34, l: 1, t: 'Cayley-Hamilton en taille 2 (MP)', make() {
    const what = pick(['2', '2', '2', 'inv', 'inv', '3']);
    const A = until(() => [[ri(-4, 5), ri(-4, 5)], [ri(-4, 5), ri(-4, 5)]], M => {
      const t = trace(M), d = det2(M);
      return (M[0][1] || M[1][0]) && zeros(M) <= 1 && (t || d) && Math.abs(d) <= 12 && (what !== 'inv' || (d && Math.abs(d) <= 6)) && (what !== '3' || (t && d && Math.abs(t) <= 4 && Math.abs(d) <= 4));
    });
    const t = trace(A), d = det2(A), chi = poly([d, -t, 1], 'X'), h = '$\\chi_A=X^2-\\tr(A)X+\\det A$ annule $A$ : $A^2=\\tr(A)A-\\det(A)I_2$';
    const chk = e => ({ k: 'val', f: `lambda ANS: c34_ch2(ANS, ${py(A)}, ${e})` });
    if (what === '2') return { q: `$A=${mat(A)}$ : exprimer $A^2$ comme combinaison linéaire de $A$ et $I_2$`, a: `$A^2=${sum([[t, 'A'], [-d, 'I_2']])}$, car $\\chi_A=${chi}$ annule $A$ (théorème de Cayley-Hamilton)`, h, chk: chk(2) };
    if (what === '3') return { q: `$A=${mat(A)}$ : exprimer $A^3$ comme combinaison linéaire de $A$ et $I_2$`, a: `$A^3=${sum([[t * t - d, 'A'], [-t * d, 'I_2']])}$, car $A^2=${sum([[t, 'A'], [-d, 'I_2']])}$, puis $A^3=${sum([[t, 'A^2'], [-d, 'A']])}$`, h, chk: chk(3) };
    return { q: `$A=${mat(A)}$ : exprimer $A^{-1}$ comme combinaison linéaire de $A$ et $I_2$`,
      a: `$A^{-1}=${pfsum([[fr(-1, d), 'A'], [fr(t, d), 'I_2']])}$, car $${sum([[1, 'A^2'], [-t, 'A'], [d, 'I_2']])}=0$ s’écrit $A${t ? `(${sum([[1, 'A'], [-t, 'I_2']])})` : '^2'}=${sum([[-d, 'I_2']])}$`, h, chk: chk(-1) };
  } },

  { id: '34.G8', c: 34, l: 2, t: 'Polynôme minimal (MP)', k: 'Donner le polynôme minimal $\\pi_A$ de la matrice $A$.', make() {
    const [A, pi, why] = minCase();
    return { q: `$A=${mat(A)}$`, a: `$\\pi_A=${pi}$ : ${why}`,
      h: '$\\pi_A$ divise tout polynôme annulateur de $A$ et a pour racines les valeurs propres de $A$ ; il est scindé à racines simples si et seulement si $A$ est diagonalisable',
      chk: { k: 'val', f: `lambda ANS: expand(ANS-c34_minpoly(${py(A)}))` } };
  } },

  { id: '34.G9', c: 34, l: 1, t: 'Polynôme caractéristique : trace et déterminant (MP)', make() {
    const t = pick(['fact', 'fact', 'fact', 'fact', 'dev', 'dev', 'td', 'tri']);
    const h = '$\\chi_A=\\det(XI_n-A)=X^n-\\tr(A)X^{n-1}+\\dots+(-1)^n\\det A$ ; si $\\chi_A$ est scindé, la trace est la somme de ses racines et le déterminant leur produit, comptées avec multiplicité';
    const val = (M, expr) => ({ k: 'val', f: `lambda ANS: (lambda M: [ANS-(${expr})])(${M})` });
    if (t === 'fact') {
      const what = pick(['tr', 'det', 'det', 'tr2', 'detk', 'det2', 'detinv']);
      const r = until(() => { const [a, b, c] = shuffled([-3, -2, -1, 0, 1, 2, 3]); return pick([[a, a, b], [a, a, b], [a, b, c], [a, b, c], [a, b], [a, a, b, c]]); },
        v => (what !== 'detinv' || !v.includes(0)) && (!['detk', 'det2'].includes(what) || v.length < 4));
      const n = r.length, T = r.reduce((s, v) => s + v, 0), D = r.reduce((s, v) => s * v, 1), M = `c34_tri(${J(r)})`, q = s => `$A\\in\\mathcal{M}_${n}(\\R)$ et $\\chi_A=${factors(r)}$ : $${s}$`;
      const prod = r.map(br).join('\\times ');
      if (what === 'tr') return { q: q('\\tr A'), a: `$\\tr A=${eqs([sum(r.map(v => [v, ''])), String(T)])}$, la somme des racines de $\\chi_A$`, h, chk: val(M, 'M.trace()') };
      if (what === 'det') return { q: q('\\det A'), a: `$\\det A=${eqs([prod, String(D)])}$, le produit des racines de $\\chi_A$`, h, chk: val(M, 'M.det()') };
      if (what === 'tr2') return { q: q('\\tr(A^2)'), a: `$\\tr(A^2)=${eqs([r.map(v => `${br(v)}^2`).join('+'), String(r.reduce((s, v) => s + v * v, 0))])}$ : les valeurs propres de $A^2$ sont les carrés de celles de $A$`, h, chk: val(M, '(M**2).trace()') };
      if (what === 'det2') return { q: q('\\det(A^2)'), a: `$\\det(A^2)=${eqs(['(\\det A)^2', `${br(D)}^2`, String(D * D)])}$`, h, chk: val(M, '(M**2).det()') };
      if (what === 'detinv') return { q: q('\\det(A^{-1})'), a: `$\\det(A^{-1})=${eqs(['\\frac{1}{\\det A}', fl(fr(1, D))])}$, car $\\det A=${eqs([prod, String(D)])}$`, h, chk: val(M, 'M.inv().det()') };
      const k = pick([2, 2, -1, 3]);
      return { q: q(`\\det(${co(k, 'A')})`), a: `$\\det(${co(k, 'A')})=${eqs([`${br(k)}^${n}\\det A`, `${br(k ** n)}\\times ${br(D)}`, String(k ** n * D)])}$`, h, chk: val(M, `(${k}*M).det()`) };
    }
    if (t === 'dev') {
      const n = pick([2, 3, 3, 4]), c = until(() => [...Array.from({ length: n }, () => ri(-5, 6)), 1], v => v[0] && v[n - 1] && v.filter(Boolean).length >= 3);
      const M = `c34_comp(${J(c)})`, q = s => `$A\\in\\mathcal{M}_${n}(\\R)$ et $\\chi_A=${poly(c, 'X')}$ : $${s}$`;
      if (ri(0, 1)) return { q: q('\\tr A'), a: `$\\tr A=${-c[n - 1]}$ : l’opposé du coefficient de $${pw('X', n - 1)}$`, h, chk: val(M, 'M.trace()') };
      return { q: q('\\det A'), a: `$\\det A=${eqs([`(-1)^${n}\\chi_A(0)`, String((-1) ** n * c[0])])}$`, h, chk: val(M, 'M.det()') };
    }
    if (t === 'td') {
      const [x, y] = until(() => [ri(-4, 5), ri(-4, 5)], ([u, v]) => u <= v && (u || v)), T = x + y, D = x * y;
      return { q: `$A\\in\\mathcal{M}_2(\\R)$, $\\tr A=${T}$ et $\\det A=${D}$ : $\\chi_A$, puis le spectre de $A$`, a: `$\\chi_A=${poly([D, -T, 1], 'X')}=${factors([x, y])}$, donc $\\Sp(A)=\\{${asc([x, y])}\\}$`, h,
        chk: { k: 'txt', f: `lambda ANS: (lambda F: [expand(tex(s)-(X**2-(${T})*X+(${D}))) for s in F[0].split('=')[1:]]+[sameset([tex(v) for v in re.search(r'\\\\\\{(.*?)\\\\\\}', F[1]).group(1).split(',')], list(c34_comp([${D}, ${-T}, 1]).eigenvals()))])(re.findall(r'\\$(.*?)\\$', ANS))` } };
    }
    const [a, b, c] = shuffled(VALS), d = pick([[a, b, c], [a, b, c], [a, a, b], [a, b, a], [b, a, a], [a, a, a]]), A = tri(d, offs(3, 2), ri(0, 1) === 1);
    return { q: `$A=${mat(A)}$ : $\\chi_A$`, a: `$\\chi_A=${factors(d)}$ : $XI_3-A$ est triangulaire, son déterminant est le produit de ses coefficients diagonaux`, h,
      chk: { k: 'val', f: `lambda ANS: expand(ANS-(X*eye(3)-${py(A)}).det())` } };
  } },

  { id: '34.G10', c: 34, l: 2, t: 'Exponentielle d’une matrice (MP)', make() {
    const t = pick(['diag', 'diag', 'nil2', 'nil2', 'nil3', 'jord', 'jord', 'rot', 'rel', 'rel', 'rel']);
    const h = '$\\exp(tA)=\\sum_{k\\geqslant 0}\\frac{t^k}{k!}A^k$ : pour une matrice diagonale, on prend l’exponentielle de chaque coefficient diagonal ; pour une matrice nilpotente, la somme est finie ; et $\\exp(\\lambda tI_n+tN)=e^{\\lambda t}\\exp(tN)$';
    if (t === 'rel') {
      const k = pick([2, 3]), s = pick([2, 3, -1, -2]);
      const [rel, ans, model, why] = pick([
        ['A^2=A', 'I_2+(e^{t}-1)A', 'c34_conj(diag(1, 0))', '$A^k=A$ pour tout $k\\geqslant 1$'],
        ['A^2=A', 'I_2+(e^{t}-1)A', 'c34_conj(diag(1, 0))', '$A^k=A$ pour tout $k\\geqslant 1$'],
        ['A^2=I_2', '\\ch(t)I_2+\\sh(t)A', 'c34_conj(diag(1, -1))', '$A^{2k}=I_2$ et $A^{2k+1}=A$'],
        ['A^2=I_2', '\\ch(t)I_2+\\sh(t)A', 'c34_conj(diag(1, -1))', '$A^{2k}=I_2$ et $A^{2k+1}=A$'],
        ['A^2=0', 'I_2+tA', 'Matrix([[2, -4], [1, -2]])', '$A^k=0$ dès que $k\\geqslant 2$'],
        ['A^2=-I_2', '\\cos(t)I_2+\\sin(t)A', 'Matrix([[0, -1], [1, 0]])', '$A^{2k}=(-1)^kI_2$ et $A^{2k+1}=(-1)^kA$'],
        ['A^2=-I_2', '\\cos(t)I_2+\\sin(t)A', 'Matrix([[0, -1], [1, 0]])', '$A^{2k}=(-1)^kI_2$ et $A^{2k+1}=(-1)^kA$'],
        [`A^2=${co(s, 'A')}`, `I_2+${s === -1 ? '(1-e^{-t})' : s > 0 ? `\\frac{e^{${s}t}-1}{${s}}` : `\\frac{1-e^{${s}t}}{${-s}}`}A`, `c34_conj(diag(${s}, 0))`, `$A^k=${pn(s, 'k-1')}A$ pour tout $k\\geqslant 1$`],
        [`A^2=${k * k}I_2`, `\\ch(${k}t)I_2+\\frac{\\sh(${k}t)}{${k}}A`, `c34_conj(diag(${k}, ${-k}))`, `$A^{2k}=${k}^{2k}I_2$ et $A^{2k+1}=${k}^{2k}A$`],
        [`A^2=-${k * k}I_2`, `\\cos(${k}t)I_2+\\frac{\\sin(${k}t)}{${k}}A`, `Matrix([[0, ${-k}], [${k}, 0]])`, `$A^{2k}=(-1)^k${k}^{2k}I_2$ et $A^{2k+1}=(-1)^k${k}^{2k}A$`],
      ]);
      return { q: `$A\\in\\mathcal{M}_2(\\R)$ vérifie $${rel}$ : exprimer $\\exp(tA)$ en fonction de $t$, $A$ et $I_2$`, a: `$\\exp(tA)=${ans}$, car ${why}`, h,
        chk: { k: 'val', f: `lambda ANS: c34_expf(ANS, ${model})` } };
    }
    // a matrix is given: exp(tA), or exp(A) one time out of four
    const num = ri(0, 3) === 0, up = ri(0, 1) === 1, T = M => (up ? M : transpose(M));
    const mon = c => (num ? String(c) : sum([[c, 't']])), aff = c => (num ? String(1 + c) : psum([[1, ''], [c, 't']]));
    const et = k => (k === 0 ? '1' : num ? (k === 1 ? 'e' : `e^{${k}}`) : `e^{${co(k, 't')}}`);
    const out = (A, pre, E, why) => ({ q: `$A=${mat(A)}$ : $\\exp(${num ? 'A' : 'tA'})$`, a: `$${pre}${mat(E)}$ : ${why}`, h,
      chk: { k: 'mat', f: num ? `lambda ANS: ANS-c34_expm(${py(A)})` : `lambda ANS: ANS.subs(t, Rational(7, 10))-c34_expm(Rational(7, 10)*${py(A)})` } });
    const X = num ? 'A' : 'tA';
    if (t === 'diag') {
      const n = pick([2, 2, 3]), d = until(() => Array.from({ length: n }, () => ri(-3, 3)), v => new Set(v).size >= 2);
      return out(diagm(d), '', diagm(d).map((r, i) => r.map((v, j) => (i === j ? et(v) : 0))), 'pour une matrice diagonale, on prend l’exponentielle de chaque coefficient diagonal');
    }
    if (t === 'nil2') {
      const A = ri(0, 2) === 0 ? T([[0, nz(-4, 5)], [0, 0]]) : (() => { const p = pick([1, -1, 2]), q = pick([1, -1, 2]), k = pick([1, -1]); return [[k * p * q, -k * p * p], [k * q * q, -k * p * q]]; })();
      return out(A, '', A.map((r, i) => r.map((v, j) => (i === j ? aff(v) : mon(v)))), `$A^2=0$, donc $\\exp(${X})=I_2+${X}$`);
    }
    if (t === 'nil3') {
      const [a, b, c] = until(() => [ri(-3, 3), ri(-3, 3), ri(-3, 3)], v => v[0] && v[2]), two = num ? fl(fr(2 * b + a * c, 2)) : fsum([[fr(b), 't'], [fr(a * c, 2), 't^2']]);
      return out(T([[0, a, b], [0, 0, c], [0, 0, 0]]), '', T([[1, mon(a), two], [0, 1, mon(c)], [0, 0, 1]]), `$A^3=0$, donc $\\exp(${X})=I_3+${X}+\\frac{${num ? '1' : 't^2'}}{2}A^2$, et $A^2$ a un seul coefficient non nul, $${a * c}$`);
    }
    if (t === 'jord') {
      const l = nz(-3, 3), a = nz(-4, 5);
      return out(T([[l, a], [0, l]]), et(l), T([[1, mon(a)], [0, 1]]), `$A=${lamI(l, 2)}+N$ avec $N^2=0$, et $${lamI(l, 2)}$ commute avec $N$ : $\\exp(${X})=${et(l)}(I_2+${num ? 'N' : 'tN'})$`);
    }
    const w = pick([1, 1, 2, 3]), s = up ? 1 : -1, ang = num ? String(w) : co(w, 't'), A = [[0, -s * w], [s * w, 0]];
    return out(A, '', [[`\\cos ${ang}`, `${s > 0 ? '-' : ''}\\sin ${ang}`], [`${s > 0 ? '' : '-'}\\sin ${ang}`, `\\cos ${ang}`]],
      w === 1 ? `$A^2=-I_2$, donc $\\exp(${X})=\\cos(${ang})I_2+\\sin(${ang})A$ (les puissances paires donnent le cosinus, les impaires le sinus)`
        : `$A=${w}J$ avec $J=${mat([[0, -s], [s, 0]])}$ et $J^2=-I_2$ : $\\exp(${num ? `${w}J` : `${w}tJ`})=\\cos(${ang})I_2+\\sin(${ang})J$`);
  } },
];
