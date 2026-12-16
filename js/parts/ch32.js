// Chapter 32 — Applications linéaires (ECG maths approfondies and MPSI/MP). Same contract as js/gen.js:
// make() returns { q, a, h?, chk }; chk is read by tools/verify_gen.py only (helpers c32_* in tools/chk/ch32.py).
import { ri, pick, nz, gcd, until, rmat, shuffled, mat, sum, psum, poly, py } from '../gen.js';
import { mul, transpose, det2, cross, rank, prim, vec } from './lib-lin.js';

const J = JSON.stringify;
const rv = (n, lo = -2, hi = 3) => Array.from({ length: n }, () => ri(lo, hi));
const small = (M, m) => M.flat().every(v => Math.abs(v) <= m);
const inv2 = M => { const d = det2(M); return [[M[1][1] / d, -M[0][1] / d], [-M[1][0] / d, M[0][0] / d]].map(r => r.map(v => v + 0)); };
// integer 2×2 matrix of determinant ±1, entries in [lo, hi], at most one zero
const unimod = (lo = -3, hi = 3) => until(() => rmat(2, 2, () => ri(lo, hi)), M => Math.abs(det2(M)) === 1 && M.flat().filter(v => !v).length <= 1);
// M_{p,n}(R)
const Mpn = (p, n) => (p === n ? `\\mathcal{M}_${p}(\\R)` : `\\mathcal{M}_{${p},${n}}(\\R)`);

// usual spaces: [LaTeX, arguments of c32_dim for the check, dimension]
const RK = [2, 3, 4, 5, 6].map(k => [`\\R^${k}`, `'R',${k}`, k]);
const OTHER = [...[1, 2, 3, 4, 5].map(k => [`\\R_${k}[X]`, `'P',${k}`, k + 1]), ['\\mathcal{M}_2(\\R)', "'M',2,2", 4], ['\\mathcal{M}_{2,3}(\\R)', "'M',2,3", 6]];
const space = () => pick(ri(0, 9) < 5 ? RK : OTHER);
// two different spaces E (departure) and F (arrival) whose dimensions satisfy ok(n, p)
const spaces = ok => until(() => [space(), space()], ([E, F]) => E[0] !== F[0] && ok(E[2], F[2]));
const D = s => `c32_dim(${s[1]})`;

// 2×2 integer matrices that are projectors, symmetries, or look like one without being one (never diagonal)
let NAT = null;
function natures() {
  if (NAT) return NAT;
  NAT = { p: [], s: [], n: [] };
  const tempting = ['1,-2', '1,1', '0,1', '0,0', '2,0', '-1,0', '0,-4', '0,-2', '2,1', '1,-6'];
  for (let a = -5; a <= 5; a++) for (let b = -6; b <= 6; b++) for (let c = -6; c <= 6; c++) for (let d = -5; d <= 5; d++) {
    if (!b && !c) continue;
    const A = [[a, b], [c, d]], S = String(mul(A, A).flat().map(v => v + 0));
    if (S === String(A.flat())) NAT.p.push(A);
    else if (S === '1,0,0,1') NAT.s.push(A);
    else if (tempting.includes(`${a + d},${a * d - b * c}`) && small(A, 4)) NAT.n.push(A);
  }
  return NAT;
}

export const FAMILIES = [
  { id: '32.G1', c: 32, l: 1, t: 'Matrice canoniquement associée', k: 'Donner la matrice de $f$ dans les bases canoniques.', make() {
    const [n, p] = pick([[2, 2], [3, 2], [3, 2], [2, 3], [2, 3], [3, 3], [3, 1]]);   // f : R^n -> R^p
    const M = until(() => rmat(p, n, () => pick([0, 0, 1, 1, -1, 2, -2, 3, -3, 4])),
      M => M.every(r => r.some(Boolean)) && transpose(M).every(c => c.some(Boolean)) && M.flat().filter(Boolean).length >= Math.ceil(0.6 * n * p));
    if (p === 1 || ri(0, 4) < 3) {
      // by a formula: the rows are read on the components (written in a random order of the variables half of the time)
      const V = ['x', 'y', 'z'].slice(0, n);
      const comps = M.map(r => { const t = r.map((c, j) => [c, V[j]]); return sum(ri(0, 1) ? t : shuffled(t)); });
      return { q: `$f(${V.join(',')})=${p === 1 ? comps[0] : `(${comps.join(',\\ ')})`}$`, a: `$${mat(M)}$`,
        h: `une ligne par composante : les coefficients de $${V.join('$, $')}$, dans cet ordre`,
        chk: { k: 'mat', f: `lambda ANS: [ANS.shape==(${p},${n})]+list(ANS*Matrix([${V.join(',')}])-Matrix([tex(c) for c in ${J(comps)}]))` } };
    }
    // by the images of the canonical basis: they are the columns
    const cols = transpose(M), E = cols.map((_, j) => `e_${j + 1}`);
    return { q: `$(${E.join(',')})$ base canonique de $\\R^${n}$, $f$ linéaire, ${cols.map((c, j) => `$f(${E[j]})=${vec(c)}$`).join(', ')}`, a: `$${mat(M)}$`,
      h: 'les colonnes sont les images des vecteurs de la base',
      chk: { k: 'mat', f: `lambda ANS: [ANS.shape==(${p},${n})]+[v for j, c in enumerate(${J(cols)}) for v in ANS*eye(${n})[:, j]-Matrix(c)]` } };
  } },

  { id: '32.G2', c: 32, l: 2, t: 'Image d’un vecteur par linéarité', make() {
    const [u, v] = until(() => rmat(2, 2, () => ri(-1, 3)), M => [1, 2].includes(Math.abs(det2(M))) && M.flat().filter(x => !x).length <= 1);
    const p = pick([2, 2, 3]);
    const [fu, fv] = until(() => [rv(p, -3, 3), rv(p, -3, 3)], ([s, t]) => s.some(Boolean) && t.some(Boolean) && String(s) !== String(t));
    const [a, b] = until(() => [nz(-3, 3), nz(-3, 3)], ([a, b]) => [0, 1].every(i => Math.abs(a * u[i] + b * v[i]) <= 7));
    const w = [0, 1].map(i => a * u[i] + b * v[i]), res = fu.map((x, i) => a * x + b * fv[i]);
    return { q: `$f$ linéaire sur $\\R^2$, $f${vec(u)}=${vec(fu)}$ et $f${vec(v)}=${vec(fv)}$ : $f${vec(w)}$`,
      a: `$f${vec(w)}=${sum([[a, 'f' + vec(u)], [b, 'f' + vec(v)]])}=${vec(res)}$`,
      h: `décomposer $${vec(w)}$ sur la base $\\big(${vec(u)},${vec(v)}\\big)$, puis utiliser la linéarité`,
      chk: [{ k: 'tuples', f: `lambda T: [len(T)-4]+list(Matrix(T[-1])-Matrix(${J([fu, fv])}).T*Matrix(${J([u, v])}).T.inv()*Matrix(${J(w)}))+list(Matrix(T[0])-Matrix(${J(w)}))+list(Matrix(T[1])-Matrix(${J(u)}))+list(Matrix(T[2])-Matrix(${J(v)}))` },
        { k: 'txt', f: `lambda ANS: (lambda c: [len(c)-3]+list(c[1]*Matrix(${J(u)})+c[2]*Matrix(${J(v)})-Matrix(${J(w)})))(c32_coefs(ANS))` }] };
  } },

  { id: '32.G3', c: 32, l: 1, t: 'Théorème du rang, majorations du rang', make() {
    const t = pick([0, 0, 1, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9]);
    const TR = 'théorème du rang pour $f:E\\to F$ : $\\dim E=\\dim\\Ker f+\\rg f$';
    const one = (cond, what, P, N) => ({ k: 'val', f: `lambda ANS: [ANS-c32_one(${what} for M in c32_maps(${P},${N}) if ${cond})]` });
    if (t === 0) {
      const [E, F] = spaces((n, p) => n >= 3), n = E[2], r = ri(1, Math.min(n, F[2]));
      return { q: `$f:${E[0]}\\to${F[0]}$ linéaire, $\\rg f=${r}$ : $\\dim\\Ker f$`, a: `$${n - r}$`, h: TR, chk: one(`M.rank()==${r}`, 'len(M.nullspace())', D(F), D(E)) };
    }
    if (t === 1) {
      const [E, F] = spaces((n, p) => n >= 3), n = E[2], k = ri(Math.max(1, n - F[2]), n - 1);
      return { q: `$f:${E[0]}\\to${F[0]}$ linéaire, $\\dim\\Ker f=${k}$ : $\\rg f$`, a: `$${n - k}$`, h: TR, chk: one(`len(M.nullspace())==${k}`, 'M.rank()', D(F), D(E)) };
    }
    if (t === 2) {
      const [E, F] = spaces((n, p) => n > p);
      return { q: `$f:${E[0]}\\to${F[0]}$ linéaire et surjective : $\\dim\\Ker f$`, a: `$${E[2] - F[2]}$`, h: `${TR}, et $f$ surjective : $\\rg f=\\dim F$`, chk: one('not M.T.nullspace()', 'len(M.nullspace())', D(F), D(E)) };
    }
    if (t === 3) {
      const [E, F] = spaces((n, p) => n < p);
      return { q: `$f:${E[0]}\\to${F[0]}$ linéaire et injective : $\\rg f$`, a: `$${E[2]}$`, h: `${TR}, et $f$ injective : $\\Ker f=\\{0\\}$`, chk: one('not M.nullspace()', 'M.rank()', D(F), D(E)) };
    }
    if (t === 4) {
      const [p, n] = until(() => [ri(2, 6), ri(2, 6)], ([p, n]) => p !== n), r = ri(1, Math.min(p, n));
      return { q: `$A\\in${Mpn(p, n)}$ de rang $${r}$ : $\\dim\\Ker A$`, a: `$${n - r}$`, h: 'théorème du rang : le nombre de colonnes est $\\dim\\Ker A+\\rg A$', chk: one(`M.rank()==${r}`, 'len(M.nullspace())', p, n) };
    }
    if (t === 5) {
      const p = ri(2, 5), n = ri(3, 6), r = ri(1, Math.min(p, n));
      return { q: `Système linéaire homogène $AX=0$ de $${p}$ équations à $${n}$ inconnues, avec $\\rg A=${r}$ : dimension de l’espace des solutions`, a: `$${n - r}$`, h: 'théorème du rang : le nombre d’inconnues est $\\dim\\Ker A+\\rg A$', chk: one(`M.rank()==${r}`, 'len(M.nullspace())', p, n) };
    }
    if (t === 6) {
      const [E, F] = spaces((n, p) => n > p);
      return { q: `$f:${E[0]}\\to${F[0]}$ linéaire : plus petite valeur possible de $\\dim\\Ker f$`, a: `$${E[2] - F[2]}$`, h: `${TR}, et $\\rg f\\leqslant\\dim F$`,
        chk: { k: 'val', f: `lambda ANS: [ANS-min(len(M.nullspace()) for M in c32_maps(${D(F)},${D(E)}))]` } };
    }
    if (t === 7) {
      const E = until(space, E => E[2] % 2 === 0);
      return { q: `$f$ endomorphisme de $${E[0]}$ tel que $\\Ker f=\\Im f$ : $\\rg f$`, a: `$${E[2] / 2}$`, h: `${TR}, avec ici $\\dim\\Ker f=\\rg f$`, chk: one('len(M.nullspace())==M.rank()', 'M.rank()', D(E), D(E)) };
    }
    if (t === 8) {
      const [p, k, n] = until(() => [ri(2, 6), ri(2, 6), ri(2, 6)], ([p, k, n]) => p !== k || k !== n);
      return { q: `$A\\in${Mpn(p, k)}$, $B\\in${Mpn(k, n)}$ : plus grande valeur possible de $\\rg(AB)$`, a: `$${Math.min(p, k, n)}$`, h: 'les colonnes de $AB$ sont des combinaisons linéaires de celles de $A$, donc $\\rg(AB)\\leqslant\\rg A$ ; et un rang ne dépasse ni le nombre de lignes ni le nombre de colonnes',
        chk: { k: 'val', f: `lambda ANS: [ANS-max((M*Q).rank() for M in c32_maps(${p},${k}) for Q in c32_maps(${k},${n}))]` } };
    }
    const E = until(space, E => E[2] >= 3);
    return { q: `$\\varphi$ forme linéaire non nulle sur $${E[0]}$ : $\\dim\\Ker\\varphi$`, a: `$${E[2] - 1}$`, h: 'l’image d’une forme linéaire non nulle est $\\R$ : théorème du rang', chk: one('M.rank()>0', 'len(M.nullspace())', 1, D(E)) };
  } },

  { id: '32.G4', c: 32, l: 1, t: 'Injectivité, surjectivité et dimensions', make() {
    if (ri(0, 2) === 0) {
      const [E, F] = spaces((n, p) => n !== p || ri(0, 1) === 0), n = E[2], p = F[2];
      return { q: `Une application linéaire de $${E[0]}$ dans $${F[0]}$ peut-elle être injective ? surjective ?`,
        a: `injective : ${n <= p ? 'oui' : 'non'} ; surjective : ${n >= p ? 'oui' : 'non'}, car $\\dim${E[0]}=${n}$ et $\\dim${F[0]}=${p}$`,
        h: 'pour $f:E\\to F$, injective : $\\rg f=\\dim E$ ; surjective : $\\rg f=\\dim F$ ; et $\\rg f\\leqslant\\min(\\dim E,\\dim F)$',
        chk: { k: 'txt', f: `lambda ANS: (lambda L: [ANS.startswith('injective : '+('oui' if any(not M.nullspace() for M in L) else 'non')+' ; surjective : '+('oui' if any(not M.T.nullspace() for M in L) else 'non')+', car '), ANS.endswith(r', car $\\dim%s=%d$ et $\\dim%s=%d$' % (${J(E[0])},${D(E)},${J(F[0])},${D(F)}))])(c32_maps(${D(F)},${D(E)}))` } };
    }
    const o = pick(['bij', 'inj', 'inj', 'sur', 'sur', 'none', 'none']);
    const [E, F] = spaces((n, p) => (o === 'bij' ? n === p : o === 'inj' ? n < p : o === 'sur' ? n > p : Math.min(n, p) >= 2)), n = E[2], p = F[2];
    const r = o === 'bij' || o === 'inj' ? n : o === 'sur' ? p : ri(1, Math.min(n, p) - 1), byKer = n > r && ri(0, 1) === 1;
    const label = r === n && r === p ? 'bijective' : r === n ? 'injective, non surjective' : r === p ? 'surjective, non injective' : 'ni injective ni surjective';
    return { q: `$f:${E[0]}\\to${F[0]}$ linéaire, $${byKer ? `\\dim\\Ker f=${n - r}` : `\\rg f=${r}`}$ : $f$ est-elle injective ? surjective ?`,
      a: `${label} ($\\dim\\Ker f=${n - r}$, $\\rg f=${r}$, $\\dim${F[0]}=${p}$)`,
      h: 'théorème du rang ; injective : $\\Ker f=\\{0\\}$ ; surjective : $\\rg f$ égal à la dimension de l’espace d’arrivée',
      chk: { k: 'txt', f: `lambda ANS: (lambda M: [ANS.startswith(c32_label(M)+' ('), int(re.search(r'Ker f=(\\d+)', ANS).group(1))-len(M.nullspace()), int(re.search(r'rg f=(\\d+)', ANS).group(1))-M.rank(), ANS.endswith(r', $\\dim%s=%d$)' % (${J(F[0])},${D(F)}))])(c32_one(M for M in c32_maps(${D(F)},${D(E)}) if ${byKer ? `len(M.nullspace())==${n - r}` : `M.rank()==${r}`}))` } };
  } },

  { id: '32.G5', c: 32, l: 1, t: 'Vecteur directeur du noyau', k: 'Donner un vecteur directeur de la droite $\\Ker A$.', make() {
    const t = pick([0, 1, 1, 2]);
    let A, v, h, rel = true;
    if (t === 0) {
      // 2×2 of rank 1: proportional rows
      const [a, b] = until(() => [nz(-3, 4), nz(-3, 4)], ([a, b]) => gcd(a, b) === 1), [r, s] = until(() => [nz(-3, 3), nz(-3, 3)], ([r, s]) => Math.abs(r * s) > 1 && Math.max(Math.abs(r), Math.abs(s)) * Math.max(Math.abs(a), Math.abs(b)) <= 9);
      A = [[r * a, r * b], [s * a, s * b]]; v = prim([b, -a]);
      h = 'les lignes sont proportionnelles : il reste une seule équation $ax+by=0$';
    } else if (t === 1) {
      // 3×3 of rank 2 with a visible relation between the columns
      const [al, be] = pick([[1, 1], [1, 1], [1, -1], [1, -1], [-1, -1], [1, 0], [-1, 0], [2, 0], [-2, 0], [3, 0]]);
      [A, v] = until(() => {
        const c1 = rv(3), c2 = rv(3), cols = [c1, c2, c1.map((x, i) => al * x + be * c2[i])], s = shuffled([0, 1, 2]), relc = [al, be, -1];
        return [transpose(s.map(j => cols[j])), prim(s.map(j => relc[j])), cross(c1, c2).some(Boolean)];
      }, ([M, , indep]) => indep && small(M, 6) && M.every(r => r.some(Boolean)));
      h = 'chercher une relation entre les colonnes : si $aC_1+bC_2+cC_3=0$, alors $(a,b,c)\\in\\Ker A$';
    } else {
      // 2×3 of rank 2, one zero in a row: a line, solved at sight
      const z = ri(0, 2);
      const [r1, r2] = until(() => [rv(3), [0, 1, 2].map(j => (j === z ? 0 : nz(-2, 3)))], ([r1, r2]) => r1.filter(Boolean).length >= 2 && r1[z] && cross(r1, r2).some(Boolean) && small([prim(cross(r1, r2))], 6));
      A = shuffled([r1, r2]); v = prim(cross(r1, r2)); rel = false;
      h = 'deux équations, trois inconnues : commencer par une équation qui n’a que deux inconnues, puis reporter dans l’autre';
    }
    return { q: `$A=${mat(A)}$`, a: `$\\Ker A=\\Vect\\big(${vec(v)}\\big)$` + (rel ? `, car $${sum(v.map((c, i) => [c, `C_${i + 1}`]))}=0$` : ''), h,
      chk: [{ k: 'tuples', f: `lambda T: [len(T)-1]+list(${py(A)}*Matrix(T[0]))+[any(c != 0 for c in T[0]), len(${py(A)}.nullspace())==1]` },
        { k: 'txt', f: rel ? `lambda ANS: (lambda c: [any(c), ('(%s)' % ','.join(str(x) for x in c)) in ANS]+list(${py(A)}*Matrix(c)))(c32_lin(re.search(r', car \\$(.*)=0\\$$', ANS).group(1), ${J(v.map((_, i) => `C_${i + 1}`))}))` : `lambda ANS: [ANS.endswith(r'\\big)$')]` }] };
  } },

  { id: '32.G6', c: 32, l: 1, t: 'Rang et noyau d’une matrice rectangulaire', k: 'Donner $\\rg A$ et $\\dim\\Ker A$.', make() {
    const [p, n] = pick([[2, 3], [2, 3], [3, 2], [2, 4], [4, 2], [3, 4], [3, 4], [4, 3]]);
    const R = Math.min(p, n), C = Math.max(p, n), want = R === 2 ? pick([1, 1, 2, 2, 2]) : pick([1, 2, 2, 2, 3, 3]);
    // R rows of length C with the wanted rank (transposed at the end for a tall matrix)
    const rows = until(() => {
      const u = rv(C), v = rv(C);
      if (want === 1) return (R === 2 ? pick([[1, 2], [1, -1], [2, -1], [1, 3], [2, 3], [-1, 2], [1, -2], [3, 1], [2, 1]]) : pick([[1, 2, -1], [1, -1, 2], [1, 2, 3], [2, 1, -1], [1, 1, -2], [1, -2, 3], [2, -1, 1]])).map(k => u.map(x => k * x));
      if (R === 2) {
        if (ri(0, 1)) return [u, v];
        const k = pick([2, -1, -2, 3]), j = ri(0, C - 1), e = pick([1, -1]);   // proportional but for one entry
        return shuffled([u, u.map((x, i) => k * x + (i === j ? e : 0))]);
      }
      const stair = () => [[nz(-2, 3), ri(-2, 3), ri(-2, 3), ri(-2, 3)], [0, nz(-2, 3), ri(-2, 3), ri(-2, 3)], [0, 0, nz(-2, 3), ri(-2, 3)]];
      if (want === 2) {
        if (ri(0, 2)) { const [al, be] = pick([[1, 1], [1, 1], [1, -1], [-1, 1], [-1, -1], [2, 0], [-1, 0], [1, 0], [-2, 0], [3, 0]]); return shuffled([u, v, u.map((x, i) => al * x + be * v[i])]); }
        const S = stair(), k = pick([2, -1, -2, 3]);
        return shuffled([S[0], S[1], S[1].map(x => k * x)]);
      }
      return shuffled(stair());   // rank 3 is read on an echelon shape (rows in a random order)
    }, M => rank(M) === want && small(M, 6) && M.every(r => r.filter(Boolean).length >= 2 && new Set(r).size > 1) && transpose(M).every(c => c.some(Boolean)));
    const A = p <= n ? rows : transpose(rows), r = rank(A);
    return { q: `$A=${mat(A)}$`, a: `$\\rg A=${r}$, $\\dim\\Ker A=${n - r}$`, h: 'lignes (ou colonnes) proportionnelles ? combinaison évidente ? puis $\\dim\\Ker A$ = nombre de colonnes $-\\,\\rg A$',
      chk: { k: 'vals', f: `lambda ANS: [len(ANS)-2, ANS[0]-${py(A)}.rank(), ANS[1]-len(${py(A)}.nullspace())]` } };
  } },

  { id: '32.G7', c: 32, l: 2, t: 'Matrice d’un endomorphisme de $\\R_2[X]$', k: 'Donner la matrice de $\\varphi$ dans la base $(1,X,X^2)$ de $\\R_2[X]$.', make() {
    const t = pick([1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4]);
    let op, M, F;
    if (t === 1) {
      // k(X+b)P' + cP
      const [k, b, c] = until(() => [pick([1, 1, 1, 2, -1]), ri(-2, 2), ri(-2, 2)], ([k, , c]) => k > 0 || c > 0);
      op = psum([[k, `${b ? `(${poly([b, 1], 'X')})` : 'X'}P'`], [c, 'P']]);
      M = [[c, k * b, 0], [0, k + c, 2 * k * b], [0, 0, 2 * k + c]];
      F = `(${k})*(X+(${b}))*diff(P,X)+(${c})*P`;
    } else if (t === 2) {
      // P(aX+b)
      const [a, b] = until(() => [pick([1, 1, 1, -1, -1, 2]), ri(-2, 3)], ([a, b]) => !(a === 1 && b === 0) && (a !== 2 || Math.abs(b) <= 1));
      op = `P(${psum([[a, 'X'], [b, '']])})`;
      M = [[1, b, b * b], [0, a, 2 * a * b], [0, 0, a * a]];
      F = `P.subs(X,(${a})*X+(${b}))`;
    } else if (t === 3) {
      // aP'' + bP' + cP
      const [a, b, c] = until(() => [pick([0, 0, 0, 1, 1, 2, -1]), ri(-2, 2), ri(-1, 2)], ([a, b, c]) => (a || b) && (a >= 0 || (!b && c > 0)) && Math.max(a, b, c) > 0);
      op = psum([[a, "P''"], [b, "P'"], [c, 'P']]);
      M = [[c, b, 2 * a], [0, c, 2 * b], [0, 0, c]];
      F = `(${a})*diff(P,X,2)+(${b})*diff(P,X)+(${c})*P`;
    } else {
      // P(X+a) - P(X+b)
      const [a, b] = pick([[1, 0], [1, -1], [2, 0], [0, -1], [0, 1], [-1, 0], [-1, 1], [2, 1]]);
      op = `P(${poly([a, 1], 'X')})-P(${poly([b, 1], 'X')})`;
      M = [[0, a - b, a * a - b * b], [0, 0, 2 * (a - b)], [0, 0, 0]];
      F = `P.subs(X,X+(${a}))-P.subs(X,X+(${b}))`;
    }
    return { q: `$\\varphi:P\\mapsto ${op}$`, a: `$${mat(M)}$`, h: 'les colonnes sont les coordonnées de $\\varphi(1)$, $\\varphi(X)$, $\\varphi(X^2)$ dans la base',
      chk: { k: 'mat', f: `lambda ANS: (lambda F: [ANS.shape==(3,3)]+[expand(F(X**j)-sum(ANS[i,j]*X**i for i in range(3))) for j in range(3)])(lambda P: ${F})` } };
  } },

  { id: '32.G8', c: 32, l: 1, t: 'Matrice de passage, changement de coordonnées', make() {
    const B = '\\mathcal{B}', B2 = "\\mathcal{B}'", t = pick([0, 0, 1, 1, 1, 2, 2]);
    if (t === 2) {
      // the new basis is given by its vectors: P has their coordinates in columns
      const inv = ri(0, 2) > 0, P = until(() => unimod(-2, 3), P => !inv || String(mul(P, P).flat()) !== '1,0,0,1'), E = [0, 1].map(j => sum([[P[0][j], 'e_1'], [P[1][j], 'e_2']]));
      const eq = inv ? ['a', 'b'].map((s, j) => `expand(ANS[0,${j}]*v[0]+ANS[1,${j}]*v[1]-${s})`) : [0, 1].map(j => `expand(ANS[0,${j}]*a+ANS[1,${j}]*b-v[${j}])`);
      return { q: `$${B}=(e_1,e_2)$ et $${B2}=(${E.join(',\\ ')})$ : matrice de passage de $${inv ? B2 : B}$ à $${inv ? B : B2}$`,
        a: inv ? `$${mat(inv2(P))}$, inverse de la matrice de passage $${mat(P)}$ de $${B}$ à $${B2}$` : `$${mat(P)}$`,
        h: `la matrice de passage de $${B}$ à $${B2}$ a pour colonnes les coordonnées dans $${B}$ des vecteurs de $${B2}$` + (inv ? ' ; dans l’autre sens, c’est son inverse' : ''),
        chk: [{ k: 'mat', f: `lambda ANS: (lambda a, b, v: [ANS.shape==(2,2), ${eq.join(', ')}])(Symbol('e_{1}'), Symbol('e_{2}'), [tex(s) for s in ${J(E)}])` },
          { k: 'txt', f: `lambda ANS: (lambda M, a, b, v: [len(M)-${inv ? 2 : 1}]+[expand(M[-1][0,j]*a+M[-1][1,j]*b-v[j]) for j in range(2)]+list(M[0]*M[-1]-${inv ? 'eye(2)' : 'M[0]**2'}))(c32_mats(ANS), Symbol('e_{1}'), Symbol('e_{2}'), [tex(s) for s in ${J(E)}])` }] };
    }
    if (t === 0) {
      // new coordinates known: X = PX'
      const [P, Y, X] = until(() => { const P = rmat(2, 2, () => ri(-2, 3)), Y = rv(2, -3, 4); return [P, Y, mul(P, Y.map(v => [v])).flat()]; },
        ([P, Y, X]) => det2(P) && P.flat().filter(v => !v).length <= 1 && Y[0] && Y[1] && small([X], 12));
      return { q: `$P=${mat(P)}$ est la matrice de passage de $${B}$ à $${B2}$. Un vecteur a pour coordonnées $${vec(Y)}$ dans $${B2}$ : ses coordonnées dans $${B}$`,
        a: `$${vec(X)}$ : $X=PX'$`, h: `$X=PX'$, où $X$ : coordonnées dans $${B}$ et $X'$ : coordonnées dans $${B2}$`,
        chk: { k: 'tuples', f: `lambda T: [len(T)-1]+list(${py(P)}.inv()*Matrix(T[0])-Matrix(${J(Y)}))` } };
    }
    // old coordinates known: X' = P^{-1}X (P not involutive, so that forgetting to invert shows)
    const [P, X, Y] = until(() => { const P = unimod(), X = rv(2, -3, 4); return [P, X, mul(inv2(P), X.map(v => [v])).flat()]; },
      ([P, X, Y]) => X[0] && X[1] && small([Y], 12) && String(mul(P, P).flat()) !== '1,0,0,1');
    return { q: `$P=${mat(P)}$ est la matrice de passage de $${B}$ à $${B2}$. Un vecteur a pour coordonnées $${vec(X)}$ dans $${B}$ : ses coordonnées dans $${B2}$`,
      a: `$${vec(Y)}$ : $X'=P^{-1}X$ avec $P^{-1}=${mat(inv2(P))}$`, h: `$X=PX'$, où $X$ : coordonnées dans $${B}$ et $X'$ : coordonnées dans $${B2}$`,
      chk: [{ k: 'tuples', f: `lambda T: [len(T)-1]+list(${py(P)}*Matrix(T[0])-Matrix(${J(X)}))` }, { k: 'txt', f: `lambda ANS: [len(c32_mats(ANS))-1]+list(c32_mats(ANS)[0]*${py(P)}-eye(2))` }] };
  } },

  { id: '32.G9', c: 32, l: 2, t: 'Matrice d’un endomorphisme dans une nouvelle base', k: 'Donner la matrice de $f$ dans la base $(u,v)$.', make() {
    const dg = ri(0, 4) < 3, up = ri(0, 1) === 1, al = dg ? 0 : pick([1, -1, 2, -2, 3]);
    // T diagonal (u, v eigenvectors) or triangular, A = PTP^{-1} with P = (u | v) of determinant ±1
    const [T, P, A] = until(() => {
      const l = ri(-3, 4), m = ri(-3, 4), T = up ? [[l, al], [0, m]] : [[l, 0], [al, m]], P = unimod(-2, 3);
      return [T, P, mul(mul(P, T), inv2(P))];
    }, ([T, P, A]) => (!dg || T[0][0] !== T[1][1]) && small(A, 9) && A[0][1] && A[1][0] && [0, 1].every(j => (P[0][j] || P[1][j]) > 0));
    const u = [P[0][0], P[1][0]], v = [P[0][1], P[1][1]];
    return { q: `$f$ canoniquement associé à $A=${mat(A)}$, $u=${vec(u)}$, $v=${vec(v)}$`,
      a: `$${mat(T)}$, car $f(u)=${sum([[T[0][0], 'u'], [T[1][0], 'v']])}$ et $f(v)=${sum([[T[0][1], 'u'], [T[1][1], 'v']])}$`,
      h: 'calculer $f(u)=Au$ et $f(v)=Av$, puis les écrire sur $(u,v)$ : leurs coordonnées sont les colonnes',
      chk: [{ k: 'mat', f: `lambda ANS: (lambda P: ANS-P.inv()*${py(A)}*P)(Matrix(${J([u, v])}).T)` },
        { k: 'txt', f: `lambda ANS: (lambda P, m: [P*Matrix(c32_lin(m.group(j+1), ['u', 'v']))-${py(A)}*P[:, j] for j in range(2)])(Matrix(${J([u, v])}).T, re.search(r', car \\$f\\(u\\)=(.*)\\$ et \\$f\\(v\\)=(.*)\\$$', ANS))` }] };
  } },

  { id: '32.G10', c: 32, l: 1, t: 'Projecteur, symétrie, ou ni l’un ni l’autre ?', k: 'L’endomorphisme canoniquement associé à $A$ est-il un projecteur, une symétrie, ou ni l’un ni l’autre ?', make() {
    const kind = pick(['p', 'p', 'p', 'p', 's', 's', 's', 's', 'n', 'n', 'n']);
    // triangular matrices are easy to spot: one draw out of four at most
    const A = until(() => pick(natures()[kind]), A => (A[0][1] && A[1][0]) || ri(0, 3) === 0), S = mul(A, A);
    const a = kind === 'p' ? 'projecteur : $A^2=A$' : kind === 's' ? 'symétrie : $A^2=I_2$' : `ni l’un ni l’autre : $A^2=${mat(S)}$`;
    return { q: `$A=${mat(A)}$`, a, h: 'calculer $A^2$ : projecteur si $A^2=A$, symétrie si $A^2=I_2$',
      chk: { k: 'txt', f: `lambda ANS: (lambda A, t: [ANS == t+' : $A^2=A$' if t == 'projecteur' else ANS == t+' : $A^2=I_2$' if t == 'symétrie' else ANS.startswith(t+r' : $A^2=\\begin{pmatrix}') and c32_mats(ANS) == [A**2]])(${py(A)}, c32_nature(${py(A)}))` } };
  } },
];
