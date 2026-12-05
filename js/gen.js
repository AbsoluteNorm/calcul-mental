// Generated calculations. Each family draws fresh numbers and computes the exact answer, so the
// same statement practically never comes back; progress is tracked per family (ids like "3.G2").
// make() returns { q, a, h? }: rich text with math between $...$, as in data.json. It also returns
// chk, read only by tools/verify_gen.py: a Python lambda that receives the answer as parsed back
// from its LaTeX and returns values that must all be zero (or True), computed by sympy from the
// question's data.
// Ids are stored in the user's history: never renumber or reuse one.

const ri = (a, b) => a + Math.floor(Math.random() * (b - a + 1));
const pick = a => a[ri(0, a.length - 1)];
const nz = (a, b) => { let v; do v = ri(a, b); while (!v); return v; };
const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
const until = (make, ok) => { for (;;) { const v = make(); if (ok(v)) return v; } };
const rmat = (r, c, f) => Array.from({ length: r }, () => Array.from({ length: c }, f));
const mul = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((s, v, k) => s + v * B[k][j], 0)));
const det2 = M => M[0][0] * M[1][1] - M[0][1] * M[1][0];
const det3 = M => M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
const transpose = M => M[0].map((_, j) => M.map(r => r[j]));
const shuffled = a => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = ri(0, i); [a[i], a[j]] = [a[j], a[i]]; } return a; };

// ---------- LaTeX ----------
const mat = M => `\\begin{pmatrix}${M.map(r => r.join('&')).join('\\\\')}\\end{pmatrix}`;
// a rational [n, d]: reduced, d > 0
const fr = (n, d = 1) => { if (d < 0) { n = -n; d = -d; } const g = gcd(n, d) || 1; return [n / g, d / g]; };
const fl = ([n, d]) => d === 1 ? String(n) : `${n < 0 ? '-' : ''}\\frac{${Math.abs(n)}}{${d}}`;
// Signed sum of [rational coefficient, body] terms. A coefficient 1 is not written in front of a
// body, a body starting with a digit gets a dot ("4·3^n"), π and powers of e go into the numerator
// of a fractional coefficient ("3π/2"), zero terms are dropped.
function fsum(terms) {
  let s = '';
  for (const [[n, d], b] of terms) {
    if (!n) continue;
    const m = Math.abs(n);
    let t;
    if (d === 1) t = b ? (m === 1 ? b : m + (/^\d/.test(b) ? '\\cdot ' : '') + b) : String(m);
    else if (/^(\\pi|e(\^\{-?\d+\})?)$/.test(b)) t = `\\frac{${m === 1 ? '' : m}${b}}{${d}}`;
    else t = `\\frac{${m}}{${d}}${b}`;
    s += (n < 0 ? '-' : s ? '+' : '') + t;
  }
  return s || '0';
}
const sum = terms => fsum(terms.map(([c, b]) => [[c, 1], b]));
// the same sums with a positive term in front when there is one: "3-2e" rather than "-2e+3"
const lead = terms => {
  const v = c => Array.isArray(c) ? c[0] : c, t = terms.filter(([c]) => v(c)), i = t.findIndex(([c]) => v(c) > 0);
  return i > 0 ? [t[i], ...t.slice(0, i), ...t.slice(i + 1)] : t;
};
const psum = terms => sum(lead(terms)), pfsum = terms => fsum(lead(terms));
// (sum)·tail: no brackets around a single term, "-(…)tail" when every term is negative
function times(terms, tail) {
  const t = terms.filter(([c]) => c);
  if (!t.length) return '0';
  if (t.length === 1) { const [c, b] = t[0]; return b ? `${sum(t)}\\,${tail}` : (c === 1 ? '' : c === -1 ? '-' : c) + tail; }
  if (t.every(([c]) => c < 0)) return `-(${sum(t.map(([c, b]) => [-c, b]))})${tail}`;
  return `(${psum(t)})${tail}`;
}
const pw = (v, k) => k === 0 ? '' : k === 1 ? v : `${v}^{${k}}`;
const poly = (c, v = 'x') => sum(c.map((ck, k) => [ck, pw(v, k)]).reverse());
// a^n as a body: 1^n is nothing, negative bases get brackets
const pn = (a, e = 'n') => a === 1 ? '' : `${a < 0 ? `(${a})` : a}^{${e}}`;
const ex = (k, v = 'x') => k === 0 ? '' : `e^{${k === 1 ? '' : k === -1 ? '-' : k}${v}}`;
const lnq = (n, d) => { [n, d] = fr(n, d); return d === 1 ? `\\ln ${n}` : `\\ln\\frac{${n}}{${d}}`; };
const cplx = (p, q) => sum([[p, ''], [q, 'i']]);
// X - r as a factor, and a product of such factors with multiplicities
const lin = (r, v = 'X') => r === 0 ? v : `${v}${r > 0 ? '-' : '+'}${Math.abs(r)}`;
function factors(roots, v = 'X') {
  const order = [...new Set(roots)].sort((a, b) => (a !== 0) - (b !== 0) || (a < 0) - (b < 0) || Math.abs(a) - Math.abs(b));
  return order.map(r => {
    const m = roots.filter(x => x === r).length;
    return (r === 0 ? v : `(${lin(r, v)})`) + (m > 1 ? `^${m}` : '');
  }).join('');
}
// a fraction of π as an integral bound or a value: "π/6", "2π/3", "π"
const piBound = ([n, d]) => `${n === 1 ? '' : n}\\pi${d === 1 ? '' : '/' + d}`;

// ---------- rationals, monomials, truncated power series ----------
const radd = (p, q) => fr(p[0] * q[1] + q[0] * p[1], p[1] * q[1]);
const rmul = (p, q) => fr(p[0] * q[0], p[1] * q[1]);
const rdiv = (p, q) => fr(p[0] * q[1], p[1] * q[0]);
const fact = k => k < 2 ? 1 : k * fact(k - 1);
// a rational times a power of v, the book's way: "3x^2/8" as one fraction, "1/(2x)" for negative powers
function mono([n, d], v, k) {
  if (!n) return '0';
  const m = Math.abs(n), s = n < 0 ? '-' : '';
  if (k === 0) return fl([n, d]);
  if (k > 0) return s + (d === 1 ? (m === 1 ? '' : m) + pw(v, k) : `\\frac{${m === 1 ? '' : m}${pw(v, k)}}{${d}}`);
  return `${s}\\frac{${m}}{${d === 1 ? '' : d}${pw(v, -k)}}`;
}
// signed terms put end to end, zeros dropped
const join = parts => parts.filter(t => t !== '0' && t !== '').map((t, i) => (i && !t.startsWith('-') ? '+' : '') + t).join('') || '0';
const dl = (c, N, v = 'x') => `${join(c.map((ck, k) => mono(ck, v, k)))}+o(${pw(v, N)})`;
const ax = (a, v = 'x') => a === 1 ? v : a === -1 ? '-' + v : a + v;
const one = a => sum([[1, ''], [a, 'x']]);
// usual functions of ax: coefficients up to x^N, LaTeX, sympy
const SER = {
  exp: (a, N) => Array.from({ length: N + 1 }, (_, k) => fr(a ** k, fact(k))),
  ln: (a, N) => Array.from({ length: N + 1 }, (_, k) => k ? fr(-((-a) ** k), k) : [0, 1]),
  inv: (a, N) => Array.from({ length: N + 1 }, (_, k) => fr((-a) ** k)),
  sqrt: (a, N) => [[1, 1], [1, 2], [-1, 8], [1, 16]].slice(0, N + 1).map(([n, d], k) => fr(n * a ** k, d)),
  isqrt: (a, N) => [[1, 1], [-1, 2], [3, 8], [-5, 16]].slice(0, N + 1).map(([n, d], k) => fr(n * a ** k, d)),
  cos: (a, N) => Array.from({ length: N + 1 }, (_, k) => k % 2 ? [0, 1] : fr((-1) ** (k / 2) * a ** k, fact(k))),
  sin: (a, N) => Array.from({ length: N + 1 }, (_, k) => k % 2 ? fr((-1) ** ((k - 1) / 2) * a ** k, fact(k)) : [0, 1]),
};
const smul = (A, B, N) => Array.from({ length: N + 1 }, (_, k) => { let s = [0, 1]; for (let i = 0; i <= k; i++) s = radd(s, rmul(A[i], B[k - i])); return s; });
const FTEX = {
  exp: a => ex(a), ln: a => `\\ln(${one(a)})`, inv: a => `\\frac{1}{${one(a)}}`, sqrt: a => `\\sqrt{${one(a)}}`,
  isqrt: a => `\\frac{1}{\\sqrt{${one(a)}}}`, cos: a => `\\cos ${ax(a)}`, sin: a => `\\sin ${ax(a)}`,
};
const FPY = {
  exp: a => `exp(${a}*x)`, ln: a => `log(1+(${a})*x)`, inv: a => `1/(1+(${a})*x)`, sqrt: a => `sqrt(1+(${a})*x)`,
  isqrt: a => `1/sqrt(1+(${a})*x)`, cos: a => `cos(${a}*x)`, sin: a => `sin(${a}*x)`,
};
// usual functions vanishing at 0, for a > 0: [LaTeX, needs brackets in a product, coefficient, order, sympy]
const U0 = {
  sin: a => [`\\sin ${ax(a)}`, false, fr(a), 1, `sin(${a}*x)`],
  tan: a => [`\\tan ${ax(a)}`, false, fr(a), 1, `tan(${a}*x)`],
  atan: a => [`\\arctan ${ax(a)}`, false, fr(a), 1, `atan(${a}*x)`],
  ln: a => [`\\ln(1+${ax(a)})`, false, fr(a), 1, `log(1+${a}*x)`],
  exp: a => [`${ex(a)}-1`, true, fr(a), 1, `(exp(${a}*x)-1)`],
  sqrt: a => [`\\sqrt{1+${ax(a)}}-1`, true, fr(a, 2), 1, `(sqrt(1+${a}*x)-1)`],
  cos: a => [`1-\\cos ${ax(a)}`, true, fr(a * a, 2), 2, `(1-cos(${a}*x))`],
};

// ---------- sympy ----------
const py = M => `Matrix(${JSON.stringify(M)})`;
const fpy = ([n, d]) => `Rational(${n},${d})`;
const ppy = (c, v = 'x') => c.map((ck, k) => `(${ck})*${v}**${k}`).join('+');
const zero = expr => ({ k: 'val', f: `lambda ANS: [ANS-(${expr})]` });

// integer matrix with determinant ±1, built from shears
function unimodular() {
  return until(() => {
    let M = [[1, 0], [0, 1]];
    for (let s = ri(2, 3); s > 0; s--) { const k = nz(-2, 2); M = mul(M, ri(0, 1) ? [[1, k], [0, 1]] : [[1, 0], [k, 1]]); }
    if (ri(0, 2) === 0) M = [M[1], M[0]];
    return M;
  }, M => M.flat().every(v => Math.abs(v) <= 7) && M.flat().filter(v => !v).length <= 1);
}
const inv2 = M => { const d = det2(M); return [[M[1][1] / d, -M[0][1] / d], [-M[1][0] / d, M[0][0] / d]]; };
const perms3 = [[0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];

const S5 = ['Systèmes linéaires', 'Systèmes non linéaires'];
const S6 = 'Dérivées premières';
const S7 = ['Limites de fonctions', 'Limites de suites'];
const S9 = ['Développements limités en $0$', 'Développements asymptotiques en $+\\infty$'];
const S10 = ['Suites arithmético-géométriques et assimilées', "Récurrences linéaires d'ordre 2 (et 3)"];
const S11 = ['Équations algébriques, exponentielles et logarithmiques', 'Équations dans $\\C$', 'Équations différentielles'];
const S12 = ['Racines, factorisation', 'Relations coefficients-racines', 'Division euclidienne, restes, PGCD', 'Décomposition en éléments simples'];
const S13 = 'Formes usuelles';

export const GENERATORS = [
  // ---------- 1. Produits de matrices ----------
  { id: '1.G1', c: 1, l: 1, t: 'Produit de deux matrices 2×2', make() {
    const A = rmat(2, 2, () => ri(-3, 4)), B = rmat(2, 2, () => ri(-3, 4));
    return { q: `$${mat(A)}${mat(B)}$`, a: `$${mat(mul(A, B))}$`, chk: { k: 'mat', f: `lambda ANS: ANS-${py(A)}*${py(B)}` } };
  } },
  { id: '1.G2', c: 1, l: 1, t: 'Matrice 3×3 par une colonne', make() {
    const A = rmat(3, 3, () => ri(-2, 3)), B = rmat(3, 1, () => ri(-2, 3));
    return { q: `$${mat(A)}${mat(B)}$`, a: `$${mat(mul(A, B))}$`, chk: { k: 'mat', f: `lambda ANS: ANS-${py(A)}*${py(B)}` } };
  } },
  { id: '1.G3', c: 1, l: 2, t: 'Produit de deux matrices 3×3', make() {
    const A = rmat(3, 3, () => pick([-1, 0, 0, 1, 1, 2])), B = rmat(3, 3, () => pick([-1, 0, 1, 1, 2, 3]));
    return { q: `$${mat(A)}${mat(B)}$`, a: `$${mat(mul(A, B))}$`, chk: { k: 'mat', f: `lambda ANS: ANS-${py(A)}*${py(B)}` } };
  } },
  { id: '1.G4', c: 1, l: 1, t: 'Colonne par ligne (matrice de rang 1)', make() {
    const A = rmat(3, 1, () => nz(-3, 3)), B = rmat(1, 3, () => ri(-3, 4));
    return { q: `$${mat(A)}${mat(B)}$`, a: `$${mat(mul(A, B))}$`, chk: { k: 'mat', f: `lambda ANS: ANS-${py(A)}*${py(B)}` } };
  } },
  { id: '1.G5', c: 1, l: 1, t: 'Produit par une matrice diagonale ou de permutation', make() {
    const A = rmat(3, 3, () => ri(-2, 6));
    let P;
    if (ri(0, 1)) { const d = until(() => [0, 1, 2].map(() => pick([-1, 1, 2, 3, 0])), v => new Set(v).size > 1); P = [0, 1, 2].map(i => [0, 1, 2].map(j => i === j ? d[i] : 0)); }
    else { const s = pick(perms3); P = [0, 1, 2].map(i => [0, 1, 2].map(j => +(s[i] === j))); }
    const [L, R] = ri(0, 1) ? [P, A] : [A, P];
    return { q: `$${mat(L)}${mat(R)}$`, a: `$${mat(mul(L, R))}$`, h: 'à gauche : opération sur les lignes ; à droite : sur les colonnes', chk: { k: 'mat', f: `lambda ANS: ANS-${py(L)}*${py(R)}` } };
  } },
  { id: '1.G6', c: 1, l: 2, t: 'Matrice 2×3 par matrice 3×2', make() {
    const A = rmat(2, 3, () => ri(-2, 3)), B = rmat(3, 2, () => ri(-2, 3));
    return { q: `$${mat(A)}${mat(B)}$`, a: `$${mat(mul(A, B))}$`, chk: { k: 'mat', f: `lambda ANS: ANS-${py(A)}*${py(B)}` } };
  } },

  // ---------- 2. Puissances de matrices ----------
  { id: '2.G1', c: 2, l: 1, t: 'Puissance n-ième : triangulaire à valeur propre double', make() {
    const a = pick([1, 1, 2, 3, -1, -2]), b = nz(-3, 4), up = ri(0, 1);
    const off = a === 1 ? sum([[b, 'n']]) : sum([[b, 'n\\,' + pn(a, 'n-1')]]);
    const A = up ? [[a, b], [0, a]] : [[a, 0], [b, a]];
    const d = pn(a) || '1';
    const R = up ? [[d, off], [0, d]] : [[d, 0], [off, d]];
    return { q: `$A=${mat(A)}$`, a: `$${mat(R)}$` + (a === 1 ? '' : ' $(n\\geqslant 1)$'), chk: { k: 'mat', n: [1, 6], f: `lambda ANS: ANS-${py(A)}**n` } };
  } },
  { id: '2.G2', c: 2, l: 1, t: 'Puissance n-ième : triangulaire à valeurs propres distinctes', make() {
    const [a, d] = shuffled([1, 2, 3, -1]).slice(0, 2), k = nz(-2, 3), b = k * (a - d), up = ri(0, 1);
    const Pa = pn(a) || '1', Pd = pn(d) || '1';
    const diff = k > 0 ? `${Pa}-${Pd}` : `${Pd}-${Pa}`;
    const off = Math.abs(k) === 1 ? diff : `${Math.abs(k)}\\left(${diff}\\right)`;
    const A = up ? [[a, b], [0, d]] : [[a, 0], [b, d]];
    const R = up ? [[Pa, off], [0, Pd]] : [[Pa, 0], [off, Pd]];
    return { q: `$A=${mat(A)}$`, a: `$${mat(R)}$`, chk: { k: 'mat', n: [0, 6], f: `lambda ANS: ANS-${py(A)}**n` } };
  } },
  { id: '2.G3', c: 2, l: 2, t: 'Puissance n-ième : multiple de $J$', make() {
    const m = ri(2, 4), a = pick([1, 2, 3, -1, -2, -3, 4]);
    const A = rmat(m, m, () => a), J = rmat(m, m, () => 1);
    const pre = a === 1 ? `${m}^{n-1}` : `\\frac{${pn(a * m)}}{${m}}`;
    return { q: `$A=${mat(A)}$`, a: `$${pre}${mat(J)}$ $(n\\geqslant 1)$`, h: `$J^2=${m}J$`, chk: { k: 'mat', n: [1, 6], f: `lambda ANS: ANS-${py(A)}**n` } };
  } },
  { id: '2.G4', c: 2, l: 1, t: 'Carré d’une matrice 2×2', k: 'Calculer.', make() {
    const A = rmat(2, 2, () => ri(-3, 4));
    return { q: `$A^2$ pour $A=${mat(A)}$`, a: `$${mat(mul(A, A))}$`, chk: { k: 'mat', f: `lambda ANS: ANS-${py(A)}**2` } };
  } },
  { id: '2.G5', c: 2, l: 2, t: 'Puissance n-ième : $I+N$ avec $N$ nilpotente', make() {
    const a = nz(-2, 3), c = 2 * nz(-1, 2), b = ri(-2, 3), k = a * c / 2;
    const A = [[1, a, b], [0, 1, c], [0, 0, 1]];
    const R = [[1, sum([[a, 'n']]), sum([[b, 'n'], [k, 'n(n-1)']])], [0, 1, sum([[c, 'n']])], [0, 0, 1]];
    return { q: `$A=${mat(A)}$`, a: `$${mat(R)}$`, h: '$A=I_3+N$, $N^3=0$ : binôme de Newton', chk: { k: 'mat', n: [0, 6], f: `lambda ANS: ANS-${py(A)}**n` } };
  } },
  { id: '2.G6', c: 2, l: 2, t: 'Puissance n-ième : matrice de rang 1', make() {
    const [u, v] = until(() => [[nz(-2, 3), nz(-2, 3)], [nz(-2, 3), nz(-2, 3)]], ([u, v]) => ![0, 1].includes(u[0] * v[0] + u[1] * v[1]));
    const A = [[u[0] * v[0], u[0] * v[1]], [u[1] * v[0], u[1] * v[1]]], t = A[0][0] + A[1][1];
    return { q: `$A=${mat(A)}$`, a: `$${pn(t, 'n-1')}${mat(A)}$ $(n\\geqslant 1)$`, h: `$A^2=(\\tr A)\\,A=${t === -1 ? '-' : t}A$`, chk: { k: 'mat', n: [1, 6], f: `lambda ANS: ANS-${py(A)}**n` } };
  } },
  { id: '2.G7', c: 2, l: 2, t: 'Cube d’une matrice 2×2', k: 'Calculer.', make() {
    const A = rmat(2, 2, () => ri(-2, 2));
    return { q: `$A^3$ pour $A=${mat(A)}$`, a: `$${mat(mul(A, mul(A, A)))}$`, h: '$A^2=(\\tr A)A-(\\det A)I_2$', chk: { k: 'mat', f: `lambda ANS: ANS-${py(A)}**3` } };
  } },

  // ---------- 3. Inversion de matrices ----------
  { id: '3.G1', c: 3, l: 1, t: 'Inverse 2×2 de déterminant ±1', make() {
    const A = unimodular();
    return { q: `$${mat(A)}$`, a: `$${mat(inv2(A))}$`, chk: { k: 'mat', f: `lambda ANS: ANS*${py(A)}-eye(2)` } };
  } },
  { id: '3.G2', c: 3, l: 1, t: 'Inverse 2×2 quelconque', make() {
    const A = until(() => rmat(2, 2, () => ri(-3, 5)), M => { const d = Math.abs(det2(M)); return d >= 2 && d <= 9; });
    const d = det2(A), s = Math.sign(d);
    const adj = [[s * A[1][1], -s * A[0][1]], [-s * A[1][0], s * A[0][0]]];
    return { q: `$${mat(A)}$`, a: `$\\frac{1}{${Math.abs(d)}}${mat(adj)}$`, chk: { k: 'mat', f: `lambda ANS: ANS*${py(A)}-eye(2)` } };
  } },
  { id: '3.G3', c: 3, l: 2, t: 'Inverse 3×3 triangulaire à diagonale de 1', make() {
    const a = nz(-3, 3), b = ri(-3, 3), c = nz(-3, 3), up = ri(0, 1);
    let A = [[1, a, b], [0, 1, c], [0, 0, 1]], R = [[1, -a, a * c - b], [0, 1, -c], [0, 0, 1]];
    if (!up) { A = transpose(A); R = transpose(R); }
    return { q: `$${mat(A)}$`, a: `$${mat(R)}$`, chk: { k: 'mat', f: `lambda ANS: ANS*${py(A)}-eye(3)` } };
  } },
  { id: '3.G4', c: 3, l: 1, t: 'Inverse d’une matrice monomiale', make() {
    const s = pick(perms3), d = until(() => [0, 1, 2].map(() => pick([1, -1, 2, -2, 3, 4])), v => v.some(x => Math.abs(x) > 1));
    const A = [0, 1, 2].map(i => [0, 1, 2].map(j => s[i] === j ? d[i] : 0));
    const R = [0, 1, 2].map(i => [0, 1, 2].map(j => s[j] === i ? fl(fr(1, d[j])) : 0));
    return { q: `$${mat(A)}$`, a: `$${mat(R)}$`, chk: { k: 'mat', f: `lambda ANS: ANS*${py(A)}-eye(3)` } };
  } },
  { id: '3.G5', c: 3, l: 2, t: 'Inverse par polynôme annulateur', k: 'Exprimer $A^{-1}$ en fonction de $A$.', make() {
    const p = ri(-4, 4), q = nz(-4, 4), s = q < 0 ? 1 : -1, m = Math.abs(q);
    const pre = m === 1 ? '' : `\\frac{1}{${m}}`;
    const a = p === 0 ? (s < 0 ? '-' : '') + pre + 'A' : pre ? `${pre}\\left(${psum([[s, 'A'], [s * p, 'I_n']])}\\right)` : psum([[s, 'A'], [s * p, 'I_n']]);
    return { q: `$${sum([[1, 'A^2'], [p, 'A'], [q, 'I_n']])}=0$`, a: `$A^{-1}=${a}$`, h: 'factoriser par $A$', chk: { k: 'val', f: `lambda ANS: [rem(expand(ANS.subs(In,1)*A-1), A**2+(${p})*A+(${q}), A)]` } };
  } },

  // ---------- 4. Déterminants, rang, spectre ----------
  { id: '4.G1', c: 4, l: 1, t: 'Déterminant 2×2', make() {
    const A = rmat(2, 2, () => ri(-5, 7));
    return { q: `$\\det${mat(A)}$`, a: `$${det2(A)}$`, chk: zero(`${py(A)}.det()`) };
  } },
  { id: '4.G2', c: 4, l: 2, t: 'Déterminant 3×3', make() {
    const A = rmat(3, 3, () => ri(-2, 3));
    for (const k of shuffled([0, 1, 2, 3, 4, 5, 6, 7, 8]).slice(0, ri(2, 3))) A[Math.floor(k / 3)][k % 3] = 0;
    return { q: `$\\det${mat(A)}$`, a: `$${det3(A)}$`, chk: zero(`${py(A)}.det()`) };
  } },
  { id: '4.G3', c: 4, l: 2, t: 'Spectre d’une matrice 2×2', make() {
    const [l1, l2] = until(() => [ri(-3, 5), ri(-3, 5)], ([x, y]) => x < y);
    const A = until(() => { const P = unimodular(); return mul(mul(P, [[l1, 0], [0, l2]]), inv2(P)); }, M => M.flat().every(v => Math.abs(v) <= 12) && (M[0][1] || M[1][0]));
    return { q: `$\\Sp${mat(A)}$`, a: `$\\{${l1},${l2}\\}$`, h: `somme $=\\tr A=${l1 + l2}$, produit $=\\det A=${l1 * l2}$`, chk: { k: 'set', f: `lambda S: sorted(S)==sorted(${py(A)}.eigenvals(multiple=True))` } };
  } },
  { id: '4.G4', c: 4, l: 1, t: 'Rang d’une matrice 3×3', make() {
    const r = pick([1, 2, 2, 3]);
    const A = until(() => {
      if (r === 3) return rmat(3, 3, () => ri(-2, 3));
      const u = rmat(1, 3, () => ri(-2, 3))[0], v = rmat(1, 3, () => ri(-2, 3))[0];
      if (r === 1) return [1, nz(-2, 3), nz(-2, 3)].map(k => u.map(x => k * x));
      const al = ri(-1, 2), be = nz(-1, 2);
      return shuffled([u, v, u.map((x, j) => al * x + be * v[j])]);
    }, M => {
      const minors = [[0, 1], [0, 2], [1, 2]].flatMap(([i, j]) => [[0, 1], [0, 2], [1, 2]].map(([a, b]) => M[i][a] * M[j][b] - M[i][b] * M[j][a]));
      const rk = det3(M) ? 3 : minors.some(Boolean) ? 2 : M.flat().some(Boolean) ? 1 : 0;
      return rk === r && M.flat().every(v => Math.abs(v) <= 6);
    });
    return { q: `$\\rg${mat(A)}$`, a: `$${r}$`, chk: zero(`${py(A)}.rank()`) };
  } },
  { id: '4.G5', c: 4, l: 1, t: 'Propriétés du déterminant', make() {
    const m = ri(2, 3), d = pick([2, 3, -2, 5, -1, 4, -3]), k = pick([2, 3, -1, -2]);
    const D = `diag(${[d, 1, 1].slice(0, m)})`;
    const [ask, val, truth] = pick([
      [`\\det(${k === -1 ? '-' : k}A)`, fr(k ** m * d), `(${k}*${D}).det()`],
      ['\\det(A^{-1})', fr(1, d), `${D}.inv().det()`],
      ['\\det(A^2)', fr(d * d), `(${D}**2).det()`],
      [`\\det(${k === -1 ? '-' : k}A^{-1})`, fr(k ** m, d), `(${k}*${D}.inv()).det()`],
      ['\\det(A^\\top A)', fr(d * d), `(${D}.T*${D}).det()`],
    ]);
    return { q: `$A\\in\\mathcal{M}_${m}(\\R)$, $\\det A=${d}$ : $${ask}$`, a: `$${fl(val)}$`, chk: zero(truth) };
  } },
  { id: '4.G6', c: 4, l: 2, t: 'Spectre de $aI_3+bJ$', make() {
    const a = ri(-2, 4), b = nz(-2, 3);
    const A = [0, 1, 2].map(i => [0, 1, 2].map(j => (i === j ? a : 0) + b));
    return { q: `$\\Sp${mat(A)}$`, a: `$\\{${a},${a + 3 * b}\\}$, $${a}$ double`, h: `$A=${sum([[a, 'I_3'], [b, 'J']])}$ et $\\Sp J=\\{0,0,3\\}$`, chk: { k: 'set', f: `lambda S: sorted(S)==sorted(set(${py(A)}.eigenvals(multiple=True)))` } };
  } },

  // ---------- 5. Systèmes ----------
  { id: '5.G1', c: 5, l: 1, s: S5[0], t: 'Système 2×2', make() {
    const M = until(() => rmat(2, 2, () => nz(-3, 4)), det2), X = [ri(-4, 5), ri(-4, 5)];
    const B = M.map(r => r[0] * X[0] + r[1] * X[1]);
    const rows = M.map((r, i) => `${sum([[r[0], 'x'], [r[1], 'y']])}=${B[i]}`);
    return { q: `$\\begin{cases}${rows.join('\\\\')}\\end{cases}$`, a: `$(${X})$`, chk: { k: 'tuples', f: `lambda T: [len(T)-1]+list(${py(M)}*Matrix(T[0])-Matrix(${JSON.stringify(B)}))` } };
  } },
  { id: '5.G2', c: 5, l: 1, s: S5[0], t: 'Système 3×3 triangulaire', make() {
    const M = [[pick([1, 1, 2, -1]), ri(-2, 3), ri(-2, 3)], [0, pick([1, 1, -1, 2]), nz(-2, 3)], [0, 0, pick([1, 2, -1, 3])]];
    const X = [ri(-3, 4), ri(-3, 4), ri(-3, 4)], B = M.map(r => r[0] * X[0] + r[1] * X[1] + r[2] * X[2]);
    const rows = M.map((r, i) => `${sum([[r[0], 'x'], [r[1], 'y'], [r[2], 'z']])}=${B[i]}`);
    return { q: `$\\begin{cases}${rows.join('\\\\')}\\end{cases}$`, a: `$(${X})$`, chk: { k: 'tuples', f: `lambda T: [len(T)-1]+list(${py(M)}*Matrix(T[0])-Matrix(${JSON.stringify(B)}))` } };
  } },
  { id: '5.G3', c: 5, l: 2, s: S5[0], t: 'Système cyclique $x+y$, $y+z$, $z+x$', make() {
    const X = [ri(-4, 6), ri(-4, 6), ri(-4, 6)];
    const M = [[1, 1, 0], [0, 1, 1], [1, 0, 1]], B = [X[0] + X[1], X[1] + X[2], X[2] + X[0]];
    return { q: `$\\begin{cases}x+y=${B[0]}\\\\y+z=${B[1]}\\\\z+x=${B[2]}\\end{cases}$`, a: `$(${X})$`, h: `sommer : $x+y+z=${X[0] + X[1] + X[2]}$`, chk: { k: 'tuples', f: `lambda T: [len(T)-1]+list(${py(M)}*Matrix(T[0])-Matrix(${JSON.stringify(B)}))` } };
  } },
  { id: '5.G4', c: 5, l: 1, s: S5[1], t: 'Somme et produit', make() {
    const [r1, r2] = [ri(-5, 6), ri(-5, 6)].sort((a, b) => a - b), s = r1 + r2, p = r1 * r2;
    return { q: `$\\begin{cases}x+y=${s}\\\\xy=${p}\\end{cases}$`, a: r1 === r2 ? `$(${r1},${r2})$` : `$(${r1},${r2})$ ou $(${r2},${r1})$`, h: `racines de $${poly([p, -s, 1], 't')}$`,
      chk: { k: 'tuples', f: `lambda T: [len(set(T))-${r1 === r2 ? 1 : 2}]+[v for t in T for v in (t[0]+t[1]-(${s}), t[0]*t[1]-(${p}))]` } };
  } },

  // ---------- 6. Dérivées ----------
  { id: '6.G1', c: 6, l: 1, s: S6, t: 'Dérivée de $(ax+b)e^{kx}$', make() {
    const a = nz(-3, 4), b = ri(-3, 4), k = pick([2, 3, -1, -2, 1]);
    return { q: `$f(x)=${times([[a, 'x'], [b, '']], ex(k))}$`, a: `$${times([[k * a, 'x'], [k * b + a, '']], ex(k))}$`, chk: zero(`diff((${a}*x+(${b}))*exp(${k}*x),x)`) };
  } },
  { id: '6.G2', c: 6, l: 1, s: S6, t: 'Dérivée d’un produit ou d’un quotient avec $\\ln x$', make() {
    const v = ri(0, 2);
    if (v === 0) { const n = ri(2, 6); return { q: `$f(x)=x^${n}\\ln x$`, a: `$${pw('x', n - 1)}(${n}\\ln x+1)$`, chk: zero(`diff(x**${n}*log(x),x)`) }; }
    if (v === 1) { const n = ri(1, 5); return { q: `$f(x)=\\frac{\\ln x}{${pw('x', n)}}$`, a: `$\\frac{1-${n === 1 ? '' : n}\\ln x}{${pw('x', n + 1)}}$`, chk: zero(`diff(log(x)/x**${n},x)`) }; }
    const a = nz(-3, 4), b = nz(-4, 5);
    return { q: `$f(x)=(${sum([[a, 'x'], [b, '']])})\\ln x$`, a: `$${sum([[a, '\\ln x'], [a, '']])}${b < 0 ? '-' : '+'}\\frac{${Math.abs(b)}}{x}$`, chk: zero(`diff((${a}*x+(${b}))*log(x),x)`) };
  } },
  { id: '6.G3', c: 6, l: 1, s: S6, t: 'Dérivée d’une homographie', make() {
    const [a, b, c, d] = until(() => [nz(-3, 4), ri(-3, 4), ri(1, 3), nz(-3, 4)], ([a, b, c, d]) => a * d - b * c !== 0);
    return { q: `$f(x)=\\frac{${psum([[a, 'x'], [b, '']])}}{${sum([[c, 'x'], [d, '']])}}$`, a: `$${a * d - b * c < 0 ? '-' : ''}\\frac{${Math.abs(a * d - b * c)}}{(${sum([[c, 'x'], [d, '']])})^2}$`, h: 'numérateur : $ad-bc$', chk: zero(`diff((${a}*x+(${b}))/(${c}*x+(${d})),x)`) };
  } },
  { id: '6.G4', c: 6, l: 2, s: S6, t: 'Dérivée de $e^{ax}\\cos bx$ ou $e^{ax}\\sin bx$', make() {
    const a = pick([1, 2, 3, -1, -2]), b = ri(1, 4), isCos = ri(0, 1), bx = b === 1 ? 'x' : b + 'x';
    const inner = isCos ? sum([[a, `\\cos ${bx}`], [-b, `\\sin ${bx}`]]) : sum([[a, `\\sin ${bx}`], [b, `\\cos ${bx}`]]);
    return { q: `$f(x)=${ex(a)}\\${isCos ? 'cos' : 'sin'} ${bx}$`, a: `$${ex(a)}\\left(${inner}\\right)$`, chk: zero(`diff(exp(${a}*x)*${isCos ? 'cos' : 'sin'}(${b}*x),x)`) };
  } },
  { id: '6.G5', c: 6, l: 1, s: S6, t: 'Dérivée de $\\ln(ax^2+b)$ ou $\\sqrt{ax^2+b}$', make() {
    const a = ri(1, 4), b = ri(1, 5), u = sum([[a, 'x^2'], [b, '']]);
    return ri(0, 1)
      ? { q: `$f(x)=\\ln\\left(${u}\\right)$`, a: `$\\frac{${2 * a}x}{${u}}$`, chk: zero(`diff(log(${a}*x**2+${b}),x)`) }
      : { q: `$f(x)=\\sqrt{${u}}$`, a: `$\\frac{${a === 1 ? '' : a}x}{\\sqrt{${u}}}$`, chk: zero(`diff(sqrt(${a}*x**2+${b}),x)`) };
  } },

  // ---------- 7. Limites ----------
  { id: '7.G1', c: 7, l: 1, s: S7[0], t: 'Limite en une racine commune', make() {
    const [a, b, c] = until(() => [ri(-3, 3), ri(-4, 4), ri(-4, 4)], ([a, b, c]) => a !== b && a !== c && b !== c);
    const P = [a * b, -(a + b), 1], Q = [a * c, -(a + c), 1];
    return { q: `$\\lim_{x\\to${a}}\\frac{${poly(P)}}{${poly(Q)}}$`, a: `$${fl(fr(a - b, a - c))}$`, h: `factoriser par $${lin(a, 'x')}$`, chk: zero(`limit((${ppy(P)})/(${ppy(Q)}),x,${a})`) };
  } },
  { id: '7.G2', c: 7, l: 1, s: S7[0], t: 'Limite en $0$ d’un quotient d’usuels', make() {
    const a = ri(1, 5), b = ri(1, 5);
    if (ri(0, 3) === 0) {
      const f = U0.cos(a), g = U0[pick(['sin', 'tan', 'ln'])](b);
      return { q: `$\\lim_{x\\to0}\\frac{${f[0]}}{x${g[0]}}$`, a: `$${fl(rdiv(f[2], g[2]))}$`, h: 'équivalents usuels', chk: zero(`limit(${f[4]}/(x*${g[4]}),x,0)`) };
    }
    const keys = ['sin', 'tan', 'atan', 'ln', 'exp', 'sqrt'];
    const [kf, kg] = until(() => [pick(keys), pick(keys)], ([p, q]) => p !== q);
    const f = U0[kf](a), g = U0[kg](b);
    return { q: `$\\lim_{x\\to0}\\frac{${f[0]}}{${g[0]}}$`, a: `$${fl(rdiv(f[2], g[2]))}$`, h: 'équivalents usuels', chk: zero(`limit(${f[4]}/${g[4]},x,0)`) };
  } },
  { id: '7.G3', c: 7, l: 1, s: S7[0], t: 'Limites classiques en $+\\infty$', make() {
    const v = ri(0, 3), L = '\\lim_{x\\to+\\infty}';
    if (v === 0) {
      const [a, b] = until(() => [nz(-3, 3), ri(1, 3)], ([a, b]) => a * b !== 1), k = a * b;
      return { q: `$${L}\\left(1${a < 0 ? '-' : '+'}\\frac{${Math.abs(a)}}{x}\\right)^{${b === 1 ? '' : b}x}$`, a: `$${k === 1 ? 'e' : k === -1 ? '\\frac{1}{e}' : `e^{${k}}`}$`, chk: zero(`limit((1+Rational(${a})/x)**(${b}*x),x,oo)`) };
    }
    if (v === 1) {
      const a = nz(-5, 6), b = ri(0, 4);
      return { q: `$${L}\\left(\\sqrt{${poly([b, a, 1])}}-x\\right)$`, a: `$${fl(fr(a, 2))}$`, h: 'quantité conjuguée', chk: zero(`limit(sqrt(x**2+(${a})*x+${b})-x,x,oo)`) };
    }
    const [a, b] = until(() => [nz(-4, 5), nz(-4, 5)], ([a, b]) => a !== b);
    if (v === 2) return { q: `$${L}\\left(\\sqrt{${poly([0, a, 1])}}-\\sqrt{${poly([0, b, 1])}}\\right)$`, a: `$${fl(fr(a - b, 2))}$`, h: 'quantité conjuguée', chk: zero(`limit(sqrt(x**2+(${a})*x)-sqrt(x**2+(${b})*x),x,oo)`) };
    return { q: `$${L}x\\ln\\frac{${sum([[1, 'x'], [a, '']])}}{${sum([[1, 'x'], [b, '']])}}$`, a: `$${a - b}$`, h: '$\\ln(1+u)\\sim u$', chk: zero(`limit(x*log((x+(${a}))/(x+(${b}))),x,oo)`) };
  } },
  { id: '7.G4', c: 7, l: 1, s: S7[1], t: 'Limite d’une suite : termes dominants', make() {
    const v = ri(0, 2), L = '\\lim_{n\\to+\\infty}';
    if (v === 0) {
      const c = [ri(-4, 5), ri(-4, 5), nz(-4, 5)], d = [ri(-4, 5), ri(-4, 5), nz(-4, 5)];
      return { q: `$${L}\\frac{${poly(c, 'n')}}{${poly(d, 'n')}}$`, a: `$${fl(fr(c[2], d[2]))}$`, chk: zero(`limit((${ppy(c, 'n')})/(${ppy(d, 'n')}),n,oo)`) };
    }
    if (v === 1) {
      const [q0, p0] = pick([[2, 3], [2, 5], [3, 4], [3, 5], [2, 4]]), a = nz(-4, 5), b = nz(-4, 5), c = nz(-3, 3), d = nz(-3, 3), sw = ri(0, 1);
      const line = (u, w) => sum(sw ? [[w, pn(q0)], [u, pn(p0)]] : [[u, pn(p0)], [w, pn(q0)]]);
      return { q: `$${L}\\frac{${line(a, c)}}{${line(b, d)}}$`, a: `$${fl(fr(a, b))}$`, h: `factoriser par $${p0}^n$`, chk: zero(`limit(((${a})*${p0}**n+(${c})*${q0}**n)/((${b})*${p0}**n+(${d})*${q0}**n),n,oo)`) };
    }
    const [a, c] = until(() => [ri(1, 4), ri(1, 4)], ([a, c]) => a !== c), b = ri(1, 5), d = ri(1, 5);
    return { q: `$${L}\\frac{\\ln(${pw('n', a)}+${b})}{\\ln(${pw('n', c)}+${d})}$`, a: `$${fl(fr(a, c))}$`, chk: zero(`limit(log(n**${a}+${b})/log(n**${c}+${d}),n,oo)`) };
  } },

  // ---------- 8. Équivalents ----------
  { id: '8.G1', c: 8, l: 1, t: 'Équivalent en $0$ : produit ou quotient d’usuels', make() {
    const keys = ['sin', 'tan', 'atan', 'ln', 'exp', 'sqrt', 'cos'], a = ri(1, 4), b = ri(1, 4);
    const [kf, kg] = until(() => [pick(keys), pick(keys)], ([p, q]) => p !== q);
    const f = U0[kf](a), g = U0[kg](b), br = t => t[1] ? `\\left(${t[0]}\\right)` : t[0];
    if (f[3] > g[3] && ri(0, 1)) return { q: `$\\frac{${f[0]}}{${g[0]}}$ en $0$`, a: `$${mono(rdiv(f[2], g[2]), 'x', f[3] - g[3])}$`, chk: { k: 'val', f: `lambda ANS: [limit(${f[4]}/${g[4]}/ANS,x,0)-1]` } };
    return { q: `$${br(f)}${f[1] ? '' : '\\,'}${br(g)}$ en $0$`, a: `$${mono(rmul(f[2], g[2]), 'x', f[3] + g[3])}$`, chk: { k: 'val', f: `lambda ANS: [limit(${f[4]}*${g[4]}/ANS,x,0)-1]` } };
  } },
  { id: '8.G2', c: 8, l: 1, t: 'Équivalent d’une suite : termes dominants', make() {
    const v = pick([0, 0, 0, 1, 1, 2]);
    if (v === 0) {
      const [p, q] = until(() => [ri(1, 3), ri(1, 3)], ([p, q]) => p !== q), a = nz(-4, 5), b = nz(-4, 5), d = ri(1, 4), e = ri(-3, 4), f = nz(-4, 5);
      const num = sum([[a, pw('n', p)], [b, '']]), den = q > 1 ? sum([[d, pw('n', q)], [e, 'n'], [f, '']]) : sum([[d, 'n'], [f, '']]);
      return { q: `$\\frac{${num}}{${den}}$`, a: `$${mono(fr(a, d), 'n', p - q)}$`, chk: { k: 'val', f: `lambda ANS: [limit(((${a})*n**${p}+(${b}))/(${d}*n**${q}+(${q > 1 ? e : 0})*n+(${f}))/ANS,n,oo)-1]` } };
    }
    if (v === 1) {
      const r = ri(2, 4), b = ri(1, 5), c = ri(1, 4), d = ri(1, 5), [n0, d0] = fr(r, c);
      return { q: `$\\frac{\\sqrt{${r * r}n+${b}}}{${c === 1 ? '' : c}n+${d}}$`, a: `$\\frac{${n0}}{${d0 === 1 ? '' : d0}\\sqrt{n}}$`, chk: { k: 'val', f: `lambda ANS: [limit(sqrt(${r * r}*n+${b})/(${c}*n+${d})/ANS,n,oo)-1]` } };
    }
    const p = ri(2, 4), a = ri(1, 5), b = ri(1, 5);
    return { q: `$\\ln(${a === 1 ? '' : a}${pw('n', p)}+${b})$`, a: `$${p}\\ln n$`, chk: { k: 'val', f: `lambda ANS: [limit(log(${a}*n**${p}+${b})/ANS,n,oo)-1]` } };
  } },
  { id: '8.G3', c: 8, l: 2, t: 'Équivalent d’une différence', make() {
    const [a, b] = until(() => [ri(0, 6), ri(0, 6)], ([a, b]) => a !== b), v = ri(0, 3), np = k => k ? `n+${k}` : 'n';
    const eq = expr => ({ k: 'val', f: `lambda ANS: [limit((${expr})/ANS,n,oo)-1]` });
    if (v === 0) {
      const [p, q] = fr(a - b, 2);
      return { q: `$\\sqrt{${np(a)}}-\\sqrt{${np(b)}}$`, a: `$${p < 0 ? '-' : ''}\\frac{${Math.abs(p)}}{${q === 1 ? '' : q}\\sqrt{n}}$`, h: 'quantité conjuguée', chk: eq(`sqrt(n+${a})-sqrt(n+${b})`) };
    }
    const ln = k => k ? `\\ln(n+${k})` : '\\ln n';
    if (v === 1) return { q: `$${ln(a)}-${ln(b)}$`, a: `$${mono(fr(a - b), 'n', -1)}$`, chk: eq(`log(n+${a})-log(n+${b})`) };
    if (v === 2) return { q: `$\\frac{1}{${np(a)}}-\\frac{1}{${np(b)}}$`, a: `$${mono(fr(b - a), 'n', -2)}$`, chk: eq(`1/(n+${a})-1/(n+${b})`) };
    return { q: `$e^{${a + 1}/n}-e^{${b + 1}/n}$`, a: `$${mono(fr(a - b), 'n', -1)}$`, chk: eq(`exp(Rational(${a + 1})/n)-exp(Rational(${b + 1})/n)`) };
  } },

  // ---------- 9. Développements limités ----------
  { id: '9.G1', c: 9, l: 1, s: S9[0], t: 'DL d’une fonction usuelle de $ax$', make() {
    const [f, N] = pick([['exp', 3], ['ln', 3], ['inv', 3], ['sqrt', 2], ['sqrt', 3], ['isqrt', 2], ['cos', 4], ['sin', 3], ['sin', 5]]);
    const a = f === 'cos' || f === 'sin' ? ri(2, 3) : pick([2, 3, -1, -2, -3]);
    return { q: `$${FTEX[f](a)}$ à l'ordre ${N}`, a: `$${dl(SER[f](a, N), N)}$`, chk: { k: 'val', f: `lambda ANS: [ANS-series(${FPY[f](a)},x,0,${N + 1}).removeO()]` } };
  } },
  { id: '9.G2', c: 9, l: 2, s: S9[0], t: 'DL d’un produit ou d’un quotient d’usuels', make() {
    const [f, g] = pick([['exp', 'sin'], ['exp', 'cos'], ['exp', 'ln'], ['exp', 'inv'], ['ln', 'inv'], ['cos', 'inv'], ['sin', 'inv'], ['sqrt', 'exp'], ['cos', 'ln'], ['sin', 'ln'], ['sqrt', 'inv']]);
    const trig = k => k === 'cos' || k === 'sin', N = f === 'sqrt' ? 2 : 3;
    const a = trig(f) ? ri(1, 2) : pick([1, 1, 2, -1]), b = trig(g) ? ri(1, 2) : pick([1, 1, 2, -1]);
    const q = g === 'inv' ? `\\frac{${FTEX[f](a)}}{${one(b)}}` : `${FTEX[f](a)}${f === 'exp' ? '' : '\\,'}${FTEX[g](b)}`;
    return { q: `$${q}$ à l'ordre ${N}`, a: `$${dl(smul(SER[f](a, N), SER[g](b, N), N), N)}$`, chk: { k: 'val', f: `lambda ANS: [ANS-series(${FPY[f](a)}*(${FPY[g](b)}),x,0,${N + 1}).removeO()]` } };
  } },
  { id: '9.G3', c: 9, l: 2, s: S9[0], t: 'DL après mise en facteur de la constante', make() {
    const v = ri(0, 2), s = pick([1, -1]), pm = s > 0 ? '+' : '-';
    const chk = (expr, N) => ({ k: 'val', f: `lambda ANS: [ANS-series(${expr},x,0,${N + 1}).removeO()]` });
    if (v === 0) {
      const a = ri(2, 4), c = [0, 1, 2, 3].map(k => fr((-s) ** k, a ** (k + 1)));
      return { q: `$\\frac{1}{${a}${pm}x}$ à l'ordre 3`, a: `$${dl(c, 3)}$`, h: `$\\frac{1}{${a}}\\cdot\\frac{1}{1${pm}\\frac{x}{${a}}}$`, chk: chk(`1/(${a}+(${s})*x)`, 3) };
    }
    if (v === 1) {
      const a = ri(2, 3), c = [fr(a), fr(s, 2 * a), fr(-1, 8 * a ** 3)];
      return { q: `$\\sqrt{${a * a}${pm}x}$ à l'ordre 2`, a: `$${dl(c, 2)}$`, h: `$${a}\\sqrt{1${pm}\\frac{x}{${a * a}}}$`, chk: chk(`sqrt(${a * a}+(${s})*x)`, 2) };
    }
    const a = ri(2, 4), c = [1, 2, 3].map(k => mono(fr(-((-s) ** k), k * a ** k), 'x', k));
    return { q: `$\\ln(${a}${pm}x)$ à l'ordre 3`, a: `$${join([`\\ln ${a}`, ...c])}+o(x^{3})$`, h: `$\\ln ${a}+\\ln\\left(1${pm}\\frac{x}{${a}}\\right)$`, chk: chk(`log(${a}+(${s})*x)`, 3) };
  } },
  { id: '9.G4', c: 9, l: 2, s: S9[1], t: 'Développement asymptotique en $+\\infty$', make() {
    const prec = 'o\\left(\\frac{1}{x}\\right)';
    if (ri(0, 1)) {
      const [a, b] = until(() => [nz(-4, 5), ri(-3, 4)], ([a, b]) => 4 * b !== a * a);
      return { q: `$\\sqrt{${poly([b, a, 1])}}$ à la précision $${prec}$`, a: `$${join(['x', fl(fr(a, 2)), mono(fr(4 * b - a * a, 8), 'x', -1)])}+${prec}$`, h: '$x\\sqrt{1+u}$ avec $u\\to0$', chk: { k: 'val', f: `lambda ANS: [limit((sqrt(x**2+(${a})*x+(${b}))-ANS)*x,x,oo)]` } };
    }
    const [a, b] = until(() => [nz(-3, 4), ri(-3, 4)], ([a, b]) => a !== b);
    return { q: `$\\frac{${poly([0, b, 1])}}{${sum([[1, 'x'], [a, '']])}}$ à la précision $${prec}$`, a: `$${join(['x', String(b - a), mono(fr(a * (a - b)), 'x', -1)])}+${prec}$`, h: 'division euclidienne', chk: { k: 'val', f: `lambda ANS: [limit(((x**2+(${b})*x)/(x+(${a}))-ANS)*x,x,oo)]` } };
  } },

  // ---------- 10. Suites ----------
  { id: '10.G1', c: 10, l: 1, s: S10[0], t: 'Suite arithmético-géométrique', make() {
    const c0 = nz(-3, 4);
    if (ri(0, 4) === 0) {
      const l = 2 * nz(-2, 3), u0 = l + c0;
      return { q: `$u_0=${u0}$, $u_{n+1}=\\frac{u_n}{2}${l > 0 ? '+' : ''}${l / 2}$`, a: `$u_n=${psum([[l, ''], [c0, '2^{-n}']])}$`, h: `point fixe $\\ell=${l}$`, chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,k)-rec1(Rational(1,2),${l / 2},${u0},k) for k in range(7)]` } };
    }
    const a = pick([2, 3, -2, 4, -1, 5]), l = nz(-3, 4), b = l * (1 - a), u0 = l + c0;
    return { q: `$u_0=${u0}$, $u_{n+1}=${sum([[a, 'u_n'], [b, '']])}$`, a: `$u_n=${psum([[l, ''], [c0, pn(a)]])}$`, h: `point fixe $\\ell=${l}$`, chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,k)-rec1(${a},${b},${u0},k) for k in range(7)]` } };
  } },
  { id: '10.G2', c: 10, l: 2, s: S10[1], t: 'Récurrence d’ordre 2, racines distinctes', make() {
    const [r1, r2] = shuffled([-2, -1, 1, 2, 3]).slice(0, 2).sort((a, b) => a - b), A = nz(-3, 3), B = nz(-3, 3), s = r1 + r2, p = r1 * r2;
    const u0 = A + B, u1 = A * r1 + B * r2;
    return { q: `$u_0=${u0}$, $u_1=${u1}$, $u_{n+2}=${sum([[s, 'u_{n+1}'], [-p, 'u_n']])}$`, a: `$u_n=${psum([[A, pn(r1)], [B, pn(r2)]])}$`, h: `racines $${r1}$ et $${r2}$`, chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,k)-rec2(${s},${-p},${u0},${u1},k) for k in range(8)]` } };
  } },
  { id: '10.G3', c: 10, l: 2, s: S10[1], t: 'Récurrence d’ordre 2, racine double', make() {
    const r = pick([2, 3, -1, -2, 1]), A = ri(-3, 3), B = nz(-3, 3), u0 = A, u1 = (A + B) * r;
    const a = r === 1 ? psum([[B, 'n'], [A, '']]) : times([[B, 'n'], [A, '']], pn(r));
    return { q: `$u_0=${u0}$, $u_1=${u1}$, $u_{n+2}=${sum([[2 * r, 'u_{n+1}'], [-r * r, 'u_n']])}$`, a: `$u_n=${a}$`, h: `racine double $${r}$`, chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,k)-rec2(${2 * r},${-r * r},${u0},${u1},k) for k in range(8)]` } };
  } },
  { id: '10.G4', c: 10, l: 1, s: S10[0], t: 'Suite $u_{n+1}=u_n+an+b$', make() {
    const a = nz(-2, 3), b = ri(-3, 4), u0 = ri(-3, 4);
    return { q: `$u_0=${u0}$, $u_{n+1}=${sum([[1, 'u_n'], [2 * a, 'n'], [b, '']])}$`, a: `$u_n=${poly([u0, b - a, a], 'n')}$`, h: 'sommer les différences $u_{k+1}-u_k$', chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,k)-recf(lambda u,j: u+${2 * a}*j+(${b}),${u0},k) for k in range(7)]` } };
  } },
  { id: '10.G5', c: 10, l: 2, s: S10[0], t: 'Suite $u_{n+1}=au_n+c\\,a^n$', make() {
    const a = ri(2, 3), k = nz(-2, 3), u0 = ri(-2, 3);
    const res = times([[k, 'n'], [u0, '']], pn(a));
    return { q: `$u_0=${u0}$, $u_{n+1}=${sum([[a, 'u_n'], [k * a, pn(a)]])}$`, a: `$u_n=${res}$`, h: `poser $v_n=\\frac{u_n}{${a}^n}$`, chk: { k: 'val', f: `lambda ANS: [ANS.subs(n,k)-recf(lambda u,j: ${a}*u+(${k * a})*${a}**j,${u0},k) for k in range(7)]` } };
  } },

  // ---------- 11. Équations ----------
  { id: '11.G1', c: 11, l: 1, s: S11[0], t: 'Second degré à racines entières', make() {
    const [r1, r2] = [ri(-6, 7), ri(-6, 7)].sort((a, b) => a - b), a = pick([1, 1, 1, 2, -1, 3]);
    const c = [a * r1 * r2, -a * (r1 + r2), a];
    return { q: `$${poly(c)}=0$`, a: `$\\{${r1 === r2 ? r1 : r1 + ',' + r2}\\}$`, chk: { k: 'set', f: `lambda S: sorted(S)==sorted(solve(${ppy(c)},x))` } };
  } },
  { id: '11.G2', c: 11, l: 2, s: S11[0], t: 'Second degré à racines rationnelles', make() {
    const [p, q, r, s] = until(() => [ri(1, 3), nz(-5, 5), ri(1, 3), nz(-5, 5)], ([p, q, r, s]) => p * r > 1 && gcd(p, q) === 1 && gcd(r, s) === 1 && q * r !== s * p && (p > 1 || r > 1));
    const c = [q * s, -(p * s + q * r), p * r];
    const roots = [fr(q, p), fr(s, r)].sort((x, y) => x[0] / x[1] - y[0] / y[1]);
    return { q: `$${poly(c)}=0$`, a: `$\\left\\{${roots.map(fl).join(',')}\\right\\}$`, chk: { k: 'set', f: `lambda S: sorted(S)==sorted(solve(${ppy(c)},x))` } };
  } },
  { id: '11.G3', c: 11, l: 2, s: S11[1], t: 'Second degré à racines complexes', make() {
    const p = ri(-3, 4), q = ri(1, 4), c = [p * p + q * q, -2 * p, 1];
    return { q: `$${poly(c, 'z')}=0$ dans $\\C$`, a: `$\\{${cplx(p, -q)},\\ ${cplx(p, q)}\\}$`, chk: { k: 'set', f: `lambda S: [len(S)-2, S[0]!=S[1]]+[expand(${ppy(c, 'z')}).subs(z,s) for s in S]` } };
  } },
  { id: '11.G4', c: 11, l: 2, s: S11[1], t: 'Racines carrées d’un complexe', make() {
    const p = ri(1, 4), q = nz(-4, 4);
    return { q: `$z^2=${cplx(p * p - q * q, 2 * p * q)}$ dans $\\C$`, a: `$\\{${cplx(p, q)},\\ ${cplx(-p, -q)}\\}$`, h: '$|z|^2$ donne $x^2+y^2$', chk: { k: 'set', f: `lambda S: [len(S)-2, S[0]!=S[1]]+[expand(s**2-(${p * p - q * q}+(${2 * p * q})*I)) for s in S]` } };
  } },
  { id: '11.G5', c: 11, l: 2, s: S11[0], t: 'Équation en $e^x$', make() {
    if (ri(0, 2) === 0) {
      const a = ri(2, 6), c = ri(1, 5);
      return { q: `$${sum([[1, 'e^{2x}'], [c - a, 'e^x'], [-a * c, '']])}=0$`, a: `$\\{\\ln ${a}\\}$`, h: '$X=e^x>0$', chk: { k: 'set', f: `lambda S: [len(S)-1, S[0]-log(${a})]` } };
    }
    const [a, b] = until(() => [ri(1, 6), ri(1, 6)], ([a, b]) => a < b), L = v => v === 1 ? '0' : `\\ln ${v}`;
    return { q: `$${sum([[1, 'e^{2x}'], [-(a + b), 'e^x'], [a * b, '']])}=0$`, a: `$\\{${L(a)},\\ ${L(b)}\\}$`, h: '$X=e^x$', chk: { k: 'set', f: `lambda S: [len(S)-2, S[0]-log(${a}), S[1]-log(${b})]` } };
  } },
  { id: '11.G6', c: 11, l: 1, s: S11[2], t: 'Équation différentielle d’ordre 1 avec condition initiale', make() {
    const a = nz(-3, 3), l = ri(-3, 3), b = -a * l, c0 = nz(-3, 4), y0 = l + c0;
    return { q: `$y'=${sum([[a, 'y'], [b, '']])}$, $y(0)=${y0}$`, a: `$y=${psum([[l, ''], [c0, ex(a)]])}$`, chk: { k: 'val', f: `lambda Y: [Y.diff(x)-(${a})*Y-(${b}), Y.subs(x,0)-(${y0})]` } };
  } },
  { id: '11.G7', c: 11, l: 2, s: S11[2], t: 'Équation différentielle d’ordre 2 avec conditions initiales', make() {
    const [r1, r2] = shuffled([-2, -1, 0, 1, 2, 3]).slice(0, 2).sort((a, b) => a - b), A = nz(-3, 3), B = nz(-3, 3), s = r1 + r2, p = r1 * r2;
    return { q: `$${sum([[1, "y''"], [-s, "y'"], [p, 'y']])}=0$, $y(0)=${A + B}$, $y'(0)=${A * r1 + B * r2}$`, a: `$y=${psum([[A, ex(r1)], [B, ex(r2)]])}$`, h: `racines $${r1}$ et $${r2}$`,
      chk: { k: 'val', f: `lambda Y: [Y.diff(x,2)-(${s})*Y.diff(x)+(${p})*Y, Y.subs(x,0)-(${A + B}), Y.diff(x).subs(x,0)-(${A * r1 + B * r2})]` } };
  } },

  // ---------- 12. Polynômes et fractions rationnelles ----------
  { id: '12.G1', c: 12, l: 1, s: S12[0], t: 'Factoriser un polynôme de degré 3', make() {
    const r = until(() => [ri(-3, 3), ri(-3, 3), ri(-3, 3)], v => new Set(v).size > 1);
    const c = [-r[0] * r[1] * r[2], r[0] * r[1] + r[0] * r[2] + r[1] * r[2], -(r[0] + r[1] + r[2]), 1];
    return { q: `Factoriser $${poly(c, 'X')}$`, a: `$${factors(r)}$`, h: 'chercher une racine évidente', chk: { k: 'val', f: `lambda ANS: [expand(ANS-(${ppy(c, 'X')}))]` } };
  } },
  { id: '12.G2', c: 12, l: 1, s: S12[2], t: 'Reste par $X-a$', make() {
    const c = [ri(-3, 4), ri(-3, 4), ri(-3, 4), nz(-2, 2)], a = pick([-2, -1, 1, 2, 3]);
    return { q: `Reste de $${poly(c, 'X')}$ par $${lin(a)}$`, a: `$${c.reduce((s, ck, k) => s + ck * a ** k, 0)}$`, h: `c’est $P(${a})$`, chk: zero(`rem(${ppy(c, 'X')}, X-(${a}), X)`) };
  } },
  { id: '12.G3', c: 12, l: 2, s: S12[2], t: 'Reste de $X^n$ par un produit', make() {
    const [a, b] = pick([[1, 2], [1, -1], [-1, 2], [1, 3], [1, -2], [0, 2], [2, 3]]);
    const n = ri(4, Math.max(Math.abs(a), Math.abs(b)) >= 3 ? 5 : 7);
    const al = (a ** n - b ** n) / (a - b), be = (a * b ** n - b * a ** n) / (a - b);
    return { q: `Reste de $X^{${n}}$ par $${factors([a, b])}$`, a: `$${sum([[al, 'X'], [be, '']])}$`, h: `$R=\\alpha X+\\beta$, évaluer en $${a}$ et en $${b}$`, chk: zero(`rem(X**${n}, (X-(${a}))*(X-(${b})), X)`) };
  } },
  { id: '12.G4', c: 12, l: 2, s: S12[1], t: 'Fonctions symétriques des racines', make() {
    const p = ri(-4, 5), q = ri(-4, 5), r = nz(-4, 5), c = [r, q, p, 1];
    return ri(0, 1)
      ? { q: `Somme des carrés des racines complexes de $${poly(c, 'X')}$`, a: `$${p * p - 2 * q}$`, h: '$\\sigma_1^2-2\\sigma_2$', chk: zero(`sum(z**2 for z in roots(Poly(${ppy(c, 'X')},X),multiple=True))`) }
      : { q: `Somme des inverses des racines complexes de $${poly(c, 'X')}$`, a: `$${fl(fr(-q, r))}$`, h: '$\\frac{\\sigma_2}{\\sigma_3}$', chk: zero(`sum(1/z for z in roots(Poly(${ppy(c, 'X')},X),multiple=True))`) };
  } },
  { id: '12.G5', c: 12, l: 1, s: S12[3], t: 'Éléments simples : deux pôles simples', make() {
    const [a, b] = until(() => [ri(-3, 3), ri(-3, 3)], ([a, b]) => a < b), A = nz(-3, 4), B = nz(-3, 4);
    const num = sum([[A + B, 'X'], [-(A * b + B * a), '']]);
    const term = (C, r, first) => `${C < 0 ? '-' : first ? '' : '+'}\\frac{${Math.abs(C)}}{${lin(r)}}`;
    return { q: `$\\frac{${num}}{${factors([a, b])}}$`, a: `$${A < 0 && B > 0 ? term(B, b, true) + term(A, a) : term(A, a, true) + term(B, b)}$`, chk: { k: 'val', f: `lambda ANS: [ANS-((${A + B})*X-(${A * b + B * a}))/((X-(${a}))*(X-(${b})))]` } };
  } },
  { id: '12.G6', c: 12, l: 2, s: S12[3], t: 'Éléments simples : dénominateur à factoriser', make() {
    const [a, b] = until(() => [ri(-3, 3), ri(-3, 3)], ([a, b]) => a < b), A = nz(-3, 4), B = nz(-3, 4);
    const num = sum([[A + B, 'X'], [-(A * b + B * a), '']]);
    const term = (C, r, first) => `${C < 0 ? '-' : first ? '' : '+'}\\frac{${Math.abs(C)}}{${lin(r)}}`;
    return { q: `$\\frac{${num}}{${poly([a * b, -(a + b), 1], 'X')}}$`, a: `$${A < 0 && B > 0 ? term(B, b, true) + term(A, a) : term(A, a, true) + term(B, b)}$`, chk: { k: 'val', f: `lambda ANS: [ANS-((${A + B})*X-(${A * b + B * a}))/((X-(${a}))*(X-(${b})))]` } };
  } },
  { id: '12.G7', c: 12, l: 3, s: S12[3], t: 'Éléments simples : trois pôles simples', make() {
    const r = shuffled([-2, -1, 0, 1, 2, 3]).slice(0, 3).sort((a, b) => a - b);
    const terms = r.map((x, i) => {
      const [n, d] = fr(1, r.reduce((s, y, j) => j === i ? s : s * (x - y), 1));
      const den = d === 1 ? lin(x) : x === 0 ? `${d}X` : `${d}(${lin(x)})`;
      return `${n < 0 ? '-' : i ? '+' : ''}\\frac{1}{${den}}`;
    });
    return { q: `$\\frac{1}{${factors(r)}}$`, a: `$${terms.join('')}$`, h: 'coefficient en $a$ : $\\frac{1}{Q’(a)}$', chk: { k: 'val', f: `lambda ANS: [ANS-1/(${r.map(x => `(X-(${x}))`).join('*')})]` } };
  } },

  // ---------- 13. Intégrales : calcul direct ----------
  { id: '13.G1', c: 13, l: 1, s: S13, t: 'Intégrale d’un polynôme', make() {
    const c = [ri(-3, 4), ri(-3, 4), nz(-3, 3)].concat(ri(0, 1) ? [nz(-2, 2)] : []), [a, b] = pick([[0, 1], [0, 2], [-1, 1], [1, 2], [-1, 0], [0, 3]]);
    let v = [0, 1];
    c.forEach((ck, k) => { const t = fr(ck * (b ** (k + 1) - a ** (k + 1)), k + 1); v = fr(v[0] * t[1] + t[0] * v[1], v[1] * t[1]); });
    return { q: `$\\int_{${a}}^{${b}}\\left(${poly(c)}\\right)\\dd x$`, a: `$${fl(v)}$`, chk: zero(`integrate(${ppy(c)},(x,${a},${b}))`) };
  } },
  { id: '13.G2', c: 13, l: 1, s: S13, t: 'Intégrale d’une exponentielle jusqu’à $\\ln m$', make() {
    const m = ri(2, 5), k = pick([1, 2, 3, -1, -2]);
    const v = k > 0 ? fr(m ** k - 1, k) : fr(m ** -k - 1, -k * m ** -k);
    return { q: `$\\int_0^{\\ln ${m}}${ex(k)}\\,\\dd x$`, a: `$${fl(v)}$`, chk: zero(`integrate(exp(${k}*x),(x,0,log(${m})))`) };
  } },
  { id: '13.G3', c: 13, l: 1, s: S13, t: 'Intégrale de $\\sin kx$ ou $\\cos kx$', make() {
    const isSin = ri(0, 1);
    const [k, m, B] = until(() => { const k = ri(1, 3), m = isSin ? ri(1, 3) : pick([1, 3, 5]); return [k, m, fr(m, (isSin ? 3 : 6) * k)]; }, ([, , B]) => B[1] <= 6);
    const v = isSin ? fr([1, 3, 4][m - 1], 2 * k) : fr(m === 3 ? 2 : 1, 2 * k);
    return { q: `$\\int_0^{${piBound(B)}}\\${isSin ? 'sin' : 'cos'} ${k === 1 ? '' : k}x\\,\\dd x$`, a: `$${fl(v)}$`, chk: zero(`integrate(${isSin ? 'sin' : 'cos'}(${k}*x),(x,0,${fpy(B)}*pi))`) };
  } },
  { id: '13.G4', c: 13, l: 1, s: S13, t: 'Intégrale de la forme $\\frac{u’}{u}$', make() {
    if (ri(0, 1)) {
      const a = ri(1, 3), b = ri(1, 4);
      return { q: `$\\int_0^1\\frac{\\dd x}{${sum([[a, 'x'], [b, '']])}}$`, a: `$${a === 1 ? '' : `\\frac{1}{${a}}`}${lnq(a + b, b)}$`, chk: zero(`integrate(1/(${a}*x+${b}),(x,0,1))`) };
    }
    const c = ri(1, 4), m = pick([1, 2]);
    return { q: `$\\int_0^1\\frac{${m === 2 ? '2' : ''}x}{x^2+${c}}\\,\\dd x$`, a: `$${m === 2 ? '' : '\\frac{1}{2}'}${lnq(1 + c, c)}$`, chk: zero(`integrate(${m}*x/(x**2+${c}),(x,0,1))`) };
  } },
  { id: '13.G5', c: 13, l: 2, s: S13, t: 'Intégrale de la forme $u’u^n$', make() {
    if (ri(0, 2) === 0) {
      const n = ri(1, 6), sc = ri(0, 1);
      return { q: `$\\int_0^{\\pi/2}\\${sc ? 'sin' : 'cos'}^${n} x\\,\\${sc ? 'cos' : 'sin'} x\\,\\dd x$`.replace('^1 ', ' '), a: `$\\frac{1}{${n + 1}}$`, chk: zero(`integrate(${sc ? 'sin' : 'cos'}(x)**${n}*${sc ? 'cos' : 'sin'}(x),(x,0,pi/2))`) };
    }
    const c = ri(1, 2), n = ri(2, 4);
    return { q: `$\\int_0^1 x\\left(x^2+${c}\\right)^${n}\\dd x$`, a: `$${fl(fr((1 + c) ** (n + 1) - c ** (n + 1), 2 * (n + 1)))}$`, chk: zero(`integrate(x*(x**2+${c})**${n},(x,0,1))`) };
  } },

  // ---------- 14. Intégration par parties ----------
  { id: '14.G1', c: 14, l: 1, t: 'Intégrale de $(ax+b)e^{\\pm x}$', make() {
    const a = ri(1, 4), b = ri(-3, 4), f = k => times([[a, 'x'], [b, '']], ex(k));
    if (ri(0, 1)) return { q: `$\\int_0^1 ${f(1)}\\,\\dd x$`, a: `$${psum([[b, 'e'], [a - b, '']])}$`, chk: zero(`integrate((${a}*x+(${b}))*exp(x),(x,0,1))`) };
    const c0 = a + b, c1 = -(2 * a + b), E1 = `\\frac{${Math.abs(c1)}}{e}`;
    const ans = !c1 ? String(c0) : !c0 ? (c1 < 0 ? '-' : '') + E1 : c1 > 0 && c0 < 0 ? `${E1}-${-c0}` : `${c0}${c1 < 0 ? '-' : '+'}${E1}`;
    return { q: `$\\int_0^1 ${f(-1)}\\,\\dd x$`, a: `$${ans}$`, chk: zero(`integrate((${a}*x+(${b}))*exp(-x),(x,0,1))`) };
  } },
  { id: '14.G2', c: 14, l: 1, t: 'Intégrale de $x^n\\ln x$', make() {
    const n = ri(0, 4);
    if (ri(0, 2) === 0) {
      const B = n > 2 ? 2 : ri(2, 3), P = B ** (n + 1);
      return { q: `$\\int_1^{${B}}${pw('x', n)}\\ln x\\,\\dd x$`, a: `$${fsum([[fr(P, n + 1), `\\ln ${B}`], [fr(1 - P, (n + 1) ** 2), '']])}$`, chk: zero(`integrate(x**${n}*log(x),(x,1,${B}))`) };
    }
    const m = ri(1, 2), e = m * (n + 1), d = (n + 1) ** 2;
    const num = sum([[e - 1, e === 1 ? 'e' : `e^{${e}}`], [1, '']]);
    return { q: `$\\int_1^{${m === 1 ? 'e' : 'e^2'}}${pw('x', n)}\\ln x\\,\\dd x$`, a: `$${d === 1 ? num : `\\frac{${num}}{${d}}`}$`, chk: zero(`integrate(x**${n}*log(x),(x,1,exp(${m})))`) };
  } },
  { id: '14.G3', c: 14, l: 2, t: 'Intégrale de $(ax+b)\\sin x$ ou $(ax+b)\\cos x$', make() {
    const a = ri(1, 4), b = ri(-3, 4), isSin = ri(0, 1), half = ri(0, 1), inner = sum([[a, 'x'], [b, '']]);
    const v = isSin ? (half ? [[fr(a + b), '']] : [[fr(a), '\\pi'], [fr(2 * b), '']]) : (half ? [[fr(a, 2), '\\pi'], [fr(b - a), '']] : [[fr(-2 * a), '']]);
    return { q: `$\\int_0^{${half ? '\\pi/2' : '\\pi'}}${b === 0 ? inner : `(${inner})`}\\${isSin ? 'sin' : 'cos'} x\\,\\dd x$`, a: `$${pfsum(v)}$`, chk: zero(`integrate((${a}*x+(${b}))*${isSin ? 'sin' : 'cos'}(x),(x,0,pi${half ? '/2' : ''}))`) };
  } },
  { id: '14.G4', c: 14, l: 2, t: 'Intégrale de $(x^2+ax+b)e^x$', make() {
    const a = ri(-3, 3), b = ri(-3, 3), P = poly([b, a, 1]);
    return { q: `$\\int_0^1 ${a || b ? `\\left(${P}\\right)` : P}e^x\\,\\dd x$`, a: `$${psum([[b + 1, 'e'], [a - b - 2, '']])}$`, h: 'deux intégrations par parties', chk: zero(`integrate((x**2+(${a})*x+(${b}))*exp(x),(x,0,1))`) };
  } },

  // ---------- 15. Changement de variable ----------
  { id: '15.G1', c: 15, l: 1, t: 'Changement de variable $u=\\ln x$', make() {
    const v = ri(0, 3), eb = k => k === 1 ? 'e' : `e^{${k}}`, h = '$u=\\ln x$';
    if (v === 0) {
      const n = ri(1, 4), k = ri(1, 3);
      return { q: `$\\int_1^{${eb(k)}}\\frac{${n === 1 ? '\\ln x' : `\\ln^{${n}} x`}}{x}\\,\\dd x$`, a: `$${fl(fr(k ** (n + 1), n + 1))}$`, h, chk: zero(`integrate(log(x)**${n}/x,(x,1,exp(${k})))`) };
    }
    if (v === 1) { const k = ri(2, 5); return { q: `$\\int_e^{${eb(k)}}\\frac{\\dd x}{x\\ln x}$`, a: `$\\ln ${k}$`, h, chk: zero(`integrate(1/(x*log(x)),(x,exp(1),exp(${k})))`) }; }
    if (v === 2) {
      const k = ri(2, 5), n = ri(2, 3);
      return { q: `$\\int_e^{${eb(k)}}\\frac{\\dd x}{x\\ln^{${n}} x}$`, a: `$${fl(fr(k ** (n - 1) - 1, (n - 1) * k ** (n - 1)))}$`, h, chk: zero(`integrate(1/(x*log(x)**${n}),(x,exp(1),exp(${k})))`) };
    }
    const a = ri(1, 4), k = ri(1, 3);
    return { q: `$\\int_1^{${eb(k)}}\\frac{\\dd x}{x(${a}+\\ln x)}$`, a: `$${lnq(a + k, a)}$`, h, chk: zero(`integrate(1/(x*(${a}+log(x))),(x,1,exp(${k})))`) };
  } },
  { id: '15.G2', c: 15, l: 1, t: 'Changement de variable $u=e^x$', make() {
    const m = ri(2, 5), b = ri(1, 4), v = ri(0, 2), I = `\\int_0^{\\ln ${m}}`, h = '$u=e^x$';
    if (v === 0) return { q: `$${I}\\frac{e^x}{e^x+${b}}\\,\\dd x$`, a: `$${lnq(m + b, 1 + b)}$`, h, chk: zero(`integrate(exp(x)/(exp(x)+${b}),(x,0,log(${m})))`) };
    if (v === 1) return { q: `$${I}\\frac{e^x}{(e^x+${b})^2}\\,\\dd x$`, a: `$${fl(fr(m - 1, (1 + b) * (m + b)))}$`, h, chk: zero(`integrate(exp(x)/(exp(x)+${b})**2,(x,0,log(${m})))`) };
    return { q: `$${I}\\frac{e^{2x}}{e^x+${b}}\\,\\dd x$`, a: `$${fsum([[fr(m - 1), ''], [fr(-b), lnq(m + b, 1 + b)]])}$`, h, chk: zero(`integrate(exp(2*x)/(exp(x)+${b}),(x,0,log(${m})))`) };
  } },
  { id: '15.G3', c: 15, l: 2, t: 'Changement de variable $u=\\sqrt{x}$', make() {
    const v = ri(0, 3), a = ri(1, 3), b = ri(1, 3), h = '$u=\\sqrt{x}$';
    if (v === 0) return { q: `$\\int_0^{${a * a}}\\frac{\\dd x}{${b}+\\sqrt{x}}$`, a: `$${fsum([[fr(2 * a), ''], [fr(-2 * b), lnq(a + b, b)]])}$`, h, chk: zero(`integrate(1/(${b}+sqrt(x)),(x,0,${a * a}))`) };
    if (v === 1) {
      const lo = ri(1, 2), hi = lo + ri(1, 2);
      return { q: `$\\int_{${lo * lo}}^{${hi * hi}}\\frac{\\dd x}{\\sqrt{x}\\,(${b}+\\sqrt{x})}$`, a: `$2${lnq(hi + b, lo + b)}$`, h, chk: zero(`integrate(1/(sqrt(x)*(${b}+sqrt(x))),(x,${lo * lo},${hi * hi}))`) };
    }
    if (v === 2) return { q: `$\\int_0^{${a * a}}e^{\\sqrt{x}}\\,\\dd x$`, a: `$${sum([[2 * (a - 1), `e^{${a}}`], [2, '']])}$`, h, chk: zero(`integrate(exp(sqrt(x)),(x,0,${a * a}))`) };
    return { q: `$\\int_0^{${a * a}}\\frac{\\sqrt{x}}{${b}+\\sqrt{x}}\\,\\dd x$`, a: `$${fsum([[fr(2 * b * b), lnq(a + b, b)], [fr(a * a - 2 * a * b), '']])}$`, h, chk: zero(`integrate(sqrt(x)/(${b}+sqrt(x)),(x,0,${a * a}))`) };
  } },
  { id: '15.G4', c: 15, l: 1, t: 'Arctan et Arcsin après mise à l’échelle', make() {
    const v = ri(0, 3), a = ri(2, 5), r3 = ri(0, 1);
    if (v === 0) return { q: `$\\int_0^{${a}${r3 ? '\\sqrt{3}' : ''}}\\frac{\\dd x}{x^2+${a * a}}$`, a: `$${fsum([[fr(1, (r3 ? 3 : 4) * a), '\\pi']])}$`, h: `$x=${a}t$`, chk: zero(`integrate(1/(x**2+${a * a}),(x,0,${a}${r3 ? '*sqrt(3)' : ''}))`) };
    if (v === 1) {
      const k = ri(1, 3);
      return { q: `$\\int_0^{${r3 ? (k === 1 ? '' : k) + '\\sqrt{3}' : k}}\\frac{\\dd x}{\\sqrt{${4 * k * k}-x^2}}$`, a: `$\\frac{\\pi}{${r3 ? 3 : 6}}$`, h: `$x=${2 * k}t$`, chk: zero(`integrate(1/sqrt(${4 * k * k}-x**2),(x,0,${k}${r3 ? '*sqrt(3)' : ''}))`) };
    }
    if (v === 2) return { q: `$\\int_0^{${a}}\\sqrt{${a * a}-x^2}\\,\\dd x$`, a: `$${fsum([[fr(a * a, 4), '\\pi']])}$`, h: `$x=${a}\\sin t$ : quart de disque`, chk: zero(`integrate(sqrt(${a * a}-x**2),(x,0,${a}))`) };
    return { q: `$\\int_0^{1/${a}}\\frac{\\dd x}{1+${a * a}x^2}$`, a: `$${fsum([[fr(1, 4 * a), '\\pi']])}$`, h: `$u=${a}x$`, chk: zero(`integrate(1/(1+${a * a}*x**2),(x,0,Rational(1,${a})))`) };
  } },

  // ---------- 16. Intégrales : autres techniques ----------
  { id: '16.G1', c: 16, l: 2, t: 'Fraction rationnelle : deux pôles simples', make() {
    const [lo, hi] = pick([[0, 1], [0, 2], [1, 2], [1, 3]]), p = ri(lo ? 0 : 1, 3), q = p + ri(1, 3);
    const xp = k => k ? `(x+${k})` : 'x', xq = k => k ? `x+${k}` : 'x';
    return { q: `$\\int_${lo}^${hi}\\frac{\\dd x}{${xp(p)}${xp(q)}}$`, a: `$${q - p === 1 ? '' : `\\frac{1}{${q - p}}`}${lnq((hi + p) * (lo + q), (hi + q) * (lo + p))}$`,
      h: `$\\frac{1}{${xp(p)}${xp(q)}}=${q - p === 1 ? '' : `\\frac{1}{${q - p}}\\left(`}\\frac{1}{${xq(p)}}-\\frac{1}{${xq(q)}}${q - p === 1 ? '' : '\\right)'}$`, chk: zero(`integrate(1/((x+${p})*(x+${q})),(x,${lo},${hi}))`) };
  } },
  { id: '16.G2', c: 16, l: 2, t: 'Fraction rationnelle : division préalable', make() {
    const a = ri(1, 5), b = pick([1, 2, a]), L = lnq(a + b, a);
    if (ri(0, 1)) return { q: `$\\int_0^${b}\\frac{x}{x+${a}}\\,\\dd x$`, a: `$${fsum([[fr(b), ''], [fr(-a), L]])}$`, h: `$\\frac{x}{x+${a}}=1-\\frac{${a}}{x+${a}}$`, chk: zero(`integrate(x/(x+${a}),(x,0,${b}))`) };
    return { q: `$\\int_0^${b}\\frac{x^2}{x+${a}}\\,\\dd x$`, a: `$${fsum([[fr(a * a), L], [fr(b * b - 2 * a * b, 2), '']])}$`, h: `$x^2=(x+${a})(x-${a})+${a * a}$`, chk: zero(`integrate(x**2/(x+${a}),(x,0,${b}))`) };
  } },
  { id: '16.G3', c: 16, l: 1, t: 'Linéarisation de $\\sin^2$ et $\\cos^2$', make() {
    const isSin = ri(0, 1), [k, B, s] = pick([[1, fr(1, 4), 1], [1, fr(1, 2), 0], [1, fr(1), 0], [2, fr(1, 8), 1], [2, fr(1, 4), 0], [2, fr(1, 2), 0], [1, fr(3, 4), -1]]);
    const v = fsum([[fr(B[0], 2 * B[1]), '\\pi'], [fr(isSin ? -s : s, 4 * k), '']]);
    return { q: `$\\int_0^{${piBound(B)}}\\${isSin ? 'sin' : 'cos'}^2 ${k === 1 ? '' : k}x\\,\\dd x$`, a: `$${v}$`, h: isSin ? '$\\sin^2 u=\\frac{1-\\cos 2u}{2}$' : '$\\cos^2 u=\\frac{1+\\cos 2u}{2}$', chk: zero(`integrate(${isSin ? 'sin' : 'cos'}(${k}*x)**2,(x,0,${fpy(B)}*pi))`) };
  } },
];

// shared with js/gen-bases.js
export { ri, pick, nz, gcd, until, rmat, shuffled, mat, fr, fl, fsum, sum, lead, psum, pfsum, pw, poly, pn, lnq, cplx, lin, factors,
  radd, rmul, rdiv, fact, py, fpy, ppy, zero, S10 };
