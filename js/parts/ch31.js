// Chapter 31 — Espaces vectoriels et dimension: usual dimensions, subspaces given by equations, free or
// dependent families, rank of a family, coordinates in a basis, Grassmann's formula.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py
// (its helpers c31_* are in tools/chk/ch31.py).
import { ri, pick, nz, gcd, until, shuffled, fr, fl, sum, psum, poly, lin, py, ppy } from '../gen.js';
import { rank, vec, transpose, cross, prim, det2 } from './lib-lin.js';

const J = JSON.stringify;
const range = n => Array.from({ length: n }, (_, i) => i);
const comb = (cs, vs) => vs[0].map((_, i) => cs.reduce((s, c, j) => s + c * vs[j][i], 0));   // sum of c_j v_j
const maxAbs = vs => Math.max(...vs.flat().map(Math.abs));
const distinct = vs => new Set(vs.map(String)).size === vs.length;
const content = v => v.reduce((g, x) => gcd(g, x), 0);
const nonzero = v => v.some(Boolean);
const enumTex = items => (items.length < 2 ? items.join('') : `${items.slice(0, -1).join(', ')} et ${items[items.length - 1]}`);
const XYZT = ['x', 'y', 'z', 't'];
const eq = c => `${sum(c.map((v, i) => [v, XYZT[i]]))}=0`;
// the same vector with its first non-zero entry positive
const up = v => (v.find(Boolean) < 0 ? v.map(x => -x) : v);
// a random vector of R^d with small entries, at least two of them non-zero
const rvec = (d, pool = [-2, -1, -1, 0, 1, 1, 2, 3]) => until(() => range(d).map(() => pick(pool)), v => v.filter(Boolean).length >= 2);
// k vectors of R^d, triangular up to the order of the coordinates (hence independent), not all on the axes
function echelon(k, d) {
  return until(() => {
    const s = shuffled(range(d));
    return range(k).map(i => { const v = Array(d).fill(0); s.forEach((c, j) => { if (j >= i) v[c] = j === i ? pick([1, 1, -1, 2, 3]) : pick([-2, -1, 0, 1, 1, 2]); }); return v; });
  }, V => V.flat().filter(Boolean).length >= k + 2);
}
// a relation sum c_i x_i = 0 written the natural way: "w=u+v", "v=-2u", "w=0", or "3u-2v=0", "u+v+w=0"
function relTex(c, names) {
  let j = -1;
  c.forEach((v, i) => { if (Math.abs(v) === 1) j = i; });
  if (c.length > 2 && c.every(v => v === c[0])) j = -1;   // u+v+w=0
  if (j < 0) { const s = c.find(Boolean) < 0 ? -1 : 1; return `${sum(c.map((v, i) => [s * v, names[i]]))}=0`; }
  return `${names[j]}=${psum(c.map((v, i) => [i === j ? 0 : -v * c[j], names[i]]))}`;
}
// vectors put in a random order: [vectors, position of each original index]
function mix(all) {
  const order = shuffled(range(all.length));
  return [order.map(i => all[i]), i => order.indexOf(i)];
}

export const FAMILIES = [
  { id: '31.G1', c: 31, l: 1, t: 'Dimension d’un espace usuel', make() {
    const n = ri(2, 6), m = ri(2, 6), M = `\\mathcal{M}_{${n}}(\\R)`, [a, b] = until(() => [ri(-3, 3), ri(-3, 3)], ([a, b]) => a < b);
    const mats = (what, val, h, cond) => [`l’espace des matrices ${what} de $${M}$`, val, h, `c31_mat(${n},${n},'${cond}')`];
    const pols = (what, val, h, conds) => [`l’espace des polynômes ${what}`, val, h, `c31_pol(${m},${conds})`];
    const [what, val, h, truth] = pick([
      () => { const d = ri(2, 9); return [`$\\R_{${d}}[X]$`, d + 1, 'base canonique $(1,X,\\dots,X^n)$ de $\\R_n[X]$ : ne pas oublier le terme constant', `c31_pol(${d},[])`]; },
      () => { const r = ri(2, 5), s = until(() => ri(2, 5), v => v !== r); return [`$\\mathcal{M}_{${r},${s}}(\\R)$`, r * s, 'une matrice élémentaire $E_{i,j}$ par coefficient', `c31_mat(${r},${s},'all')`]; },
      () => mats('symétriques', n * (n + 1) / 2, 'coefficients libres : la diagonale et le triangle au-dessus, soit $\\frac{n(n+1)}{2}$', 'sym'),
      () => mats('symétriques', n * (n + 1) / 2, 'coefficients libres : la diagonale et le triangle au-dessus, soit $\\frac{n(n+1)}{2}$', 'sym'),
      () => mats('antisymétriques', n * (n - 1) / 2, 'diagonale nulle, coefficients libres au-dessus : $\\frac{n(n-1)}{2}$', 'anti'),
      () => mats('antisymétriques', n * (n - 1) / 2, 'diagonale nulle, coefficients libres au-dessus : $\\frac{n(n-1)}{2}$', 'anti'),
      () => (ri(0, 1) ? mats('triangulaires supérieures', n * (n + 1) / 2, 'coefficients libres : la diagonale et un triangle, soit $\\frac{n(n+1)}{2}$', 'sup')
        : mats('triangulaires inférieures', n * (n + 1) / 2, 'coefficients libres : la diagonale et un triangle, soit $\\frac{n(n+1)}{2}$', 'inf')),
      () => mats('triangulaires supérieures à diagonale nulle', n * (n - 1) / 2, 'coefficients libres : un triangle sans la diagonale, soit $\\frac{n(n-1)}{2}$', 'ssup'),
      () => mats('diagonales', n, 'un coefficient libre par terme diagonal', 'diag'),
      () => [`l’espace des matrices de $${M}$ dont la somme des coefficients diagonaux est nulle`, n * n - 1, 'une équation linéaire non nulle fait perdre une dimension', `c31_mat(${n},${n},'tr0')`],
      () => pols(`$P\\in\\R_{${m}}[X]$ tels que $P(${a})=0$`, m, 'une condition linéaire non nulle fait perdre une dimension ; ou bien $P=(X-a)Q$ avec $\\deg Q\\leqslant n-1$', `[('val',${a})]`),
      () => pols(`$P\\in\\R_{${m}}[X]$ tels que $P(${a})=P(${b})=0$`, m - 1, '$P=(X-a)(X-b)Q$ avec $\\deg Q\\leqslant n-2$', `[('val',${a}),('val',${b})]`),
      () => pols(`$P\\in\\R_{${m}}[X]$ tels que $P(${a})=P'(${a})=0$`, m - 1, '$a$ est racine au moins double : $P=(X-a)^2Q$ avec $\\deg Q\\leqslant n-2$', `[('val',${a}),('der',${a})]`),
      () => { const d = ri(2, 8); return [`l’espace des polynômes pairs de $\\R_{${d}}[X]$`, Math.floor(d / 2) + 1, 'base : les monômes de degré pair $1,X^2,X^4,\\dots$ de degré au plus $n$', `c31_pol(${d},[('even',)])`]; },
      () => { const d = ri(2, 8); return [`l’espace des polynômes impairs de $\\R_{${d}}[X]$`, Math.floor((d + 1) / 2), 'base : les monômes de degré impair $X,X^3,X^5,\\dots$ de degré au plus $n$', `c31_pol(${d},[('odd',)])`]; },
      // real characteristic roots only (p² + 4q >= 0): the ECG program stops there
      () => { const [p, q] = until(() => [nz(-3, 4), nz(-3, 4)], ([p, q]) => p * p + 4 * q >= 0); return [`l’espace des suites réelles $(u_n)$ telles que $u_{n+2}=${sum([[p, 'u_{n+1}'], [q, 'u_n']])}$ pour tout $n\\in\\N$`, 2, 'combien de termes initiaux faut-il se donner pour déterminer une telle suite ?', `c31_rec(${p},${q})`]; },
    ])();
    return { q: `Dimension de ${what}`, a: `$${val}$`, h, chk: { k: 'val', f: `lambda ANS: [ANS-${truth}]` } };
  } },

  { id: '31.G2', c: 31, l: 1, t: 'Dimension d’un sous-espace défini par des équations', make() {
    const n = pick([3, 3, 4, 4]), type = pick(['one', 'two', 'two', 'prop', 'prop', 'dep', 'dep', 'ech', 'ech', 'classic']);
    const row = () => until(() => rvec(n, n === 3 ? [-2, -1, -1, 0, 1, 1, 2, 3] : [-2, -1, 0, 0, 1, 1, 2]), r => content(r) === 1 && r.find(Boolean) > 0);
    const CLASSIC = n === 3
      ? [[[1, 1, 0], [0, 1, 1], [1, 0, 1]], [[1, -1, 0], [0, 1, -1], [1, 0, -1]], [[1, -1, 0], [0, 1, -1]], [[1, 1, 1], [1, -1, 0], [0, 1, -1]]]
      : [[[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]], [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]], [[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [1, 0, 0, -1]],
        [[1, -1, 0, 0], [0, 0, 1, -1]], [[1, 1, 1, 1], [1, -1, 1, -1]], [[1, 1, 0, 0], [0, 0, 1, 1], [1, 1, 1, 1]]];
    const S = until(() => {
      if (type === 'one') return [row()];
      if (type === 'two') return [row(), row()];
      if (type === 'prop') { const L = row(), k = pick([2, 3, -1, -2]); return shuffled([L, L.map(v => v * k)]); }
      if (type === 'dep') { const L1 = row(), L2 = row(); return shuffled([L1, L2, comb(pick([[1, 1], [1, 1], [1, -1], [1, -1], [2, 0], [-1, 0], [0, -2]]), [L1, L2])]); }
      if (type === 'ech') return shuffled(echelon(3, n).map(prim));
      return pick(CLASSIC);
    }, S => S.every(nonzero) && distinct(S) && maxAbs(S) <= 6 && (type !== 'two' || rank(S) === 2) && (type !== 'dep' || (rank(S.slice(0, 2)) + rank(S.slice(1)) + rank([S[0], S[2]]) >= 5 && S.every(r => r.filter(Boolean).length >= 2))));
    const r = rank(S);
    return { q: `Dans $\\R^${n}$, dimension du sous-espace des $(${XYZT.slice(0, n)})$ tels que ${enumTex(S.map(c => `$${eq(c)}$`))}`, a: `$${n - r}$ (système de rang $${r}$)`,
      h: 'nombre d’inconnues moins le rang du système : ne compter que les équations indépendantes',
      chk: { k: 'val', f: `lambda ANS: [ANS-len(Matrix(${J(S)}).nullspace())]` } };
  } },

  { id: '31.G3', c: 31, l: 1, t: 'Famille libre ou liée ?', k: 'La famille est-elle libre ou liée ?', make() {
    const type = pick(['col2', 'free2', 'col3', 'near3', 'many', 'many', 'rel', 'rel', 'readL', 'ech', 'ech', 'readF', 'readF']);
    const h = 'deux vecteurs : sont-ils colinéaires ? Au-delà : comparer le nombre de vecteurs à la dimension, puis chercher une relation simple (multiple, somme, différence) ou des zéros qui permettent de conclure coordonnée par coordonnée';
    const out = (names, V, a, need) => ({ q: `$(${names})$ avec ${enumTex(V.map((v, i) => `$${names[i]}=${vec(v)}$`))}`, a, h,
      chk: { k: 'txt', f: `lambda ANS: c31_free(ANS, ${J(names)}, ${J(V)}, ${need})` } });
    const UVW = ['u', 'v', 'w'];
    if (type === 'col2' || type === 'col3') {
      const d = type === 'col2' ? 2 : 3;
      const [V, p, q] = until(() => {
        const a = range(d).map(() => ri(-3, 4)), [p, q] = pick([[1, 2], [1, 3], [1, -1], [1, -2], [2, 1], [3, 1], [-1, 2], [-2, 1], [2, 3], [3, 2], [2, -3], [1, -3]]);
        return [[a.map(x => p * x), a.map(x => q * x)], p, q, a];
      }, ([V, , , a]) => content(a) === 1 && a.filter(Boolean).length >= 2 && maxAbs(V) <= 9);
      return out(['u', 'v'], V, `liée : $${relTex([q, -p], UVW)}$`, 1);
    }
    if (type === 'free2') {
      const V = until(() => [[nz(-4, 6), nz(-4, 6)], [nz(-4, 6), nz(-4, 6)]], det2);
      return out(['u', 'v'], V, 'libre : $u$ et $v$ ne sont pas colinéaires', 0);
    }
    if (type === 'near3') {
      const V = until(() => {
        const a = range(3).map(() => nz(-3, 3)), k = pick([2, -1, -2, 3]), j = ri(0, 2), e = pick([1, -1]);
        return ri(0, 2) ? [a, a.map((x, i) => k * x + (i === j ? e : 0))] : [rvec(3), rvec(3)];
      }, V => rank(V) === 2 && maxAbs(V) <= 9);
      return out(['u', 'v'], shuffled(V), 'libre : $u$ et $v$ ne sont pas colinéaires', 0);
    }
    if (type === 'many') {
      const [k, d] = pick([[3, 2], [3, 2], [4, 3]]);
      const V = until(() => range(k).map(() => range(d).map(() => ri(-3, 4))), V => V.every((v, i) => V.every((w, j) => j <= i || rank([v, w]) === 2)));
      const names = k === 3 ? UVW : ['u_1', 'u_2', 'u_3', 'u_4'];
      return out(names, V, `liée : $${k}$ vecteurs dans $\\R^${d}$, qui est de dimension $${d}$`, 0);
    }
    if (type === 'rel') {
      const sub = pick(['comb', 'comb', 'comb', 'comb', 'comb', 'pair', 'pair', 'zero']);
      const [all, c] = until(() => {
        const u = rvec(3), v = rvec(3);
        if (sub === 'comb') { const [al, be] = pick([[1, 1], [1, 1], [1, -1], [-1, 1], [-1, -1]]); return [[u, v, comb([al, be], [u, v])], [al, be, -1]]; }
        if (sub === 'pair') { const k = pick([2, -1, -2, 3]); return [[u, u.map(x => k * x), v], [k, -1, 0]]; }
        return [[u, v, [0, 0, 0]], [0, 0, 1]];
      }, ([all]) => rank(all) === 2 && rank(all.slice(0, 2)) === (sub === 'pair' ? 1 : 2) && distinct(all) && maxAbs(all) <= 6);
      const [V, pos] = mix(all);
      return out(UVW, V, `liée : $${relTex(range(3).map(i => c[[0, 1, 2].find(j => pos(j) === i)]), UVW)}$`, 1);
    }
    if (type === 'readL' || type === 'readF') {
      // u = (1,0,a), v = (0,1,b) up to the order of the coordinates: two coordinates of w give its only possible
      // coefficients on u and v, and the last coordinate agrees (readL) or not (readF)
      const [all, al, be, s] = until(() => {
        const a = nz(-2, 3), b = nz(-2, 3), al = nz(-2, 3), be = nz(-2, 3), s = shuffled([0, 1, 2]), dl = type === 'readL' ? 0 : pick([1, -1]);
        return [[[1, 0, a], [0, 1, b], [al, be, al * a + be * b + dl]].map(v => s.map(i => v[i])), al, be, s];
      }, ([all]) => distinct(all) && maxAbs(all) <= 6 && rank(all) === (type === 'readL' ? 2 : 3));
      const [V, pos] = mix(all), c = [al, be, -1];
      if (type === 'readL') return out(UVW, V, `liée : $${relTex(range(3).map(i => c[[0, 1, 2].find(j => pos(j) === i)]), UVW)}$`, 1);
      const [nu, nv, nw] = [0, 1, 2].map(i => UVW[pos(i)]), [p1, p2] = [s.indexOf(0), s.indexOf(1)].sort(), ORD = ['première', 'deuxième', 'troisième'];
      const cmb = psum([[al, nu], [be, nv]].sort((x, y) => (x[1] < y[1] ? -1 : 1)));
      return out(UVW, V, `libre : $${nu < nv ? nu : nv}$ et $${nu < nv ? nv : nu}$ ne sont pas colinéaires, et $${nw}$ n’est pas combinaison linéaire des deux (les ${ORD[p1]} et ${ORD[p2]} coordonnées imposeraient la combinaison $${cmb}$, ce que contredit la ${ORD[s.indexOf(2)]})`, 0);
    }
    const V = until(() => shuffled(echelon(3, 3)), V => maxAbs(V) <= 3);
    return out(UVW, V, 'libre : à l’ordre près des vecteurs et des coordonnées, la famille est échelonnée (triangulaire)', 0);
  } },

  { id: '31.G4', c: 31, l: 2, t: 'Rang d’une famille de vecteurs', make() {
    const [k, d] = pick([[4, 3], [4, 3], [3, 4], [3, 4], [4, 4]]), r = k === 3 ? pick([1, 2, 2, 2, 3, 3]) : pick([2, 2, 3]);
    const names = k === 3 ? ['u', 'v', 'w'] : ['u_1', 'u_2', 'u_3', 'u_4'];
    const TWO = [[1, 1], [1, -1], [-1, 1], [-1, -1]], MULT = [[2, 0], [0, 2], [-1, 0], [0, -1], [3, 0]], HARD = [[2, 1], [1, 2], [2, -1], [-1, 2]];
    const C3 = [[1, 1, 0], [1, 0, 1], [0, 1, 1], [1, -1, 0], [0, 1, -1], [1, 0, -1], [-1, 0, 1], [2, 0, 0], [0, -1, 0], [0, 0, 2], [0, 2, 0], [-1, 0, 0]];
    const [all, cos] = until(() => {
      if (r === 1) { const a = range(d).map(() => ri(-2, 2)); return [shuffled([1, 2, -1, -2, 3]).slice(0, 3).map(m => a.map(x => m * x)), [], a]; }
      const base = r === 2 ? [rvec(d), rvec(d)] : echelon(3, d);
      const cos = r === 3 ? shuffled(C3).slice(0, k - 3) : k === 3 ? [pick([...TWO, ...TWO, ...HARD, [2, 0], [0, 2]])] : shuffled([...TWO, ...MULT]).slice(0, 2);
      return [[...base, ...cos.map(c => comb(c, base))], cos];
    }, ([all, , a]) => rank(all) === r && distinct(all) && all.every(nonzero) && maxAbs(all) <= (r === 1 ? 6 : 5) && (r > 1 || (content(a) === 1 && a.filter(Boolean).length >= 3)));
    const [V, pos] = mix(all);
    const rels = cos.map((c, j) => `$${names[pos(r + j)]}=${psum(c.map((x, i) => [x, pos(i)]).sort((s, t) => s[1] - t[1]).map(([x, i]) => [x, names[i]]))}$`);
    const base = range(r).map(pos).sort((p, q) => p - q).map(i => names[i]);
    const why = r === 1 ? 'les trois vecteurs sont colinéaires'
      : r === 2 ? `${enumTex(rels)}, et $${base[0]}$, $${base[1]}$ ne sont pas colinéaires`
        : k === 3 ? 'à l’ordre près des vecteurs et des coordonnées, la famille est échelonnée, donc libre'
          : `${rels[0]}, et $(${base})$ est échelonnée à l’ordre près, donc libre`;
    return { q: `${V.map((v, i) => `$${names[i]}=${vec(v)}$`).join(', ')} : $\\rg(${names})$`, a: `$${r}$ : ${why}`,
      h: 'chercher les relations simples entre les vecteurs (multiple, somme, différence), puis une sous-famille visiblement libre',
      chk: [{ k: 'val', f: `lambda ANS: [ANS-Matrix(${J(V)}).rank()]` }, { k: 'txt', f: `lambda ANS: c31_rels(ANS, ${J(names)}, ${J(V)})` }] };
  } },

  { id: '31.G5', c: 31, l: 1, t: 'Coordonnées d’un vecteur dans une base', make() {
    if (ri(0, 2)) {
      const [E, c, u] = until(() => {
        const E = [[ri(-3, 4), ri(-3, 4)], [ri(-3, 4), ri(-3, 4)]], c = [nz(-4, 5), nz(-4, 5)];
        return [E, c, comb(c, E)];
      }, ([E, , u]) => [1, 2, 3].includes(Math.abs(det2(E))) && E.flat().filter(v => !v).length <= 1 && maxAbs(E) > 1 && maxAbs([u]) <= 20);
      return { q: `Coordonnées de $u=${vec(u)}$ dans la base $(e_1,e_2)$ de $\\R^2$, où $e_1=${vec(E[0])}$ et $e_2=${vec(E[1])}$`, a: `$${vec(c)}$, car $u=${sum([[c[0], 'e_1'], [c[1], 'e_2']])}$`,
        h: 'résoudre $u=ae_1+be_2$ : un système de deux équations d’inconnues $a$ et $b$',
        chk: { k: 'tuples', f: `lambda T: [len(T)-1]+list(Matrix(T[0])-${py(transpose(E))}.inv()*Matrix(${J(u)}))` } };
    }
    const [E, c, u] = until(() => {
      const [p, q, s] = [0, 1, 2].map(() => pick([-1, 0, 1, 1, 2])), up = ri(0, 1);
      const E = up ? [[1, 0, 0], [p, 1, 0], [q, s, 1]] : [[1, p, q], [0, 1, s], [0, 0, 1]], c = [nz(-3, 4), nz(-3, 4), nz(-3, 4)];
      return [E, c, comb(c, E)];
    }, ([E, , u]) => E.flat().filter(Boolean).length >= 5 && maxAbs([u]) <= 12);
    return { q: `Coordonnées de $u=${vec(u)}$ dans la base $(e_1,e_2,e_3)$ de $\\R^3$, où $e_1=${vec(E[0])}$, $e_2=${vec(E[1])}$ et $e_3=${vec(E[2])}$`, a: `$${vec(c)}$, car $u=${sum(c.map((v, i) => [v, `e_${i + 1}`]))}$`,
      h: 'le système $u=ae_1+be_2+ce_3$ est triangulaire : commencer par la coordonnée où un seul $e_i$ intervient',
      chk: { k: 'tuples', f: `lambda T: [len(T)-1]+list(Matrix(T[0])-${py(transpose(E))}.inv()*Matrix(${J(u)}))` } };
  } },

  { id: '31.G6', c: 31, l: 1, t: 'Coordonnées d’un polynôme dans une base de $\\R_2[X]$', make() {
    const P = until(() => [ri(-5, 5), ri(-5, 5), pick([1, 1, 2, -1, 3, -2])], P => P[0] || P[1]);
    let B, Bpy, c, h;
    if (ri(0, 2)) {
      const a = pick(Math.abs(P[2]) === 1 ? [1, -1, 2, -2, 3] : [1, -1, 2, -2]);
      B = [lin(a), `(${lin(a)})^2`]; Bpy = [`(X-(${a}))`, `(X-(${a}))**2`];
      c = [P[0] + P[1] * a + P[2] * a * a, P[1] + 2 * P[2] * a, P[2]];
      h = 'formule de Taylor en $a$ : les coordonnées dans $\\big(1,X-a,(X-a)^2\\big)$ sont $\\Big(P(a),P\'(a),\\frac{P\'\'(a)}{2}\\Big)$';
    } else {
      const [b1, b2, p, q, r] = pick([['X+1', 'X^2+X+1', 1, 1, 1], ['X', 'X(X-1)', 0, -1, 0], ['X-1', 'X^2-1', -1, 0, -1], ['X+1', 'X(X+1)', 1, 1, 0], ['X-1', '(X-1)(X-2)', -1, -3, 2], ['X-1', 'X^2+X+1', -1, 1, 1], ['X+2', 'X^2+1', 2, 0, 1]]);
      B = [b1, b2]; Bpy = [`(X+(${p}))`, `(X**2+(${q})*X+(${r}))`];
      const c2 = P[2], c1 = P[1] - c2 * q;
      c = [P[0] - c2 * r - c1 * p, c1, c2];
      h = 'famille de degrés échelonnés : identifier les coefficients en partant du plus haut degré';
    }
    return { q: `Coordonnées de $P=${poly(P, 'X')}$ dans la base $\\big(1,\\ ${B[0]},\\ ${B[1]}\\big)$ de $\\R_2[X]$`, a: `$${vec(c)}$`, h,
      chk: { k: 'tuples', f: `lambda T: [len(T)-1, len(T[0])-3, expand(T[0][0]+T[0][1]*${Bpy[0]}+T[0][2]*${Bpy[1]}-(${ppy(P, 'X')}))]` } };
  } },

  { id: '31.G7', c: 31, l: 1, t: 'Formule de Grassmann', make() {
    const type = pick(['sum', 'sum', 'int', 'int', 'min', 'min', 'full', 'hyp', 'dir', 'max']);
    const val = (q, v, h, f) => ({ q, a: `$${v}$`, h, chk: { k: 'val', f: `lambda ANS: [${f}]` } });
    const pairs = (n, p, q) => `for S in combinations(range(${n}),${p}) for T in combinations(range(${n}),${q})`;
    const G = '$\\dim(F+G)=\\dim F+\\dim G-\\dim(F\\cap G)$';
    if (type === 'sum' || type === 'int') {
      const [p, q, i] = until(() => [ri(2, 6), ri(2, 6), ri(1, 4)], ([p, q, i]) => i < Math.min(p, q)), s = p + q - i;
      const FG = `$F$ et $G$ sous-espaces d’un espace vectoriel $E$, $\\dim F=${p}$, $\\dim G=${q}$`, U = i => `len(set(range(${p}))|set(range(${p}-${i},${p}-${i}+${q})))`;
      if (type === 'sum') return val(`${FG}, $\\dim(F\\cap G)=${i}$ : $\\dim(F+G)$`, s, G, `ANS-${U(i)}`);
      return val(`${FG}, $\\dim(F+G)=${s}$ : $\\dim(F\\cap G)$`, i, G, `[ANS]==[i for i in range(${Math.min(p, q) + 1}) if ${U('i')}==${s}]`);
    }
    if (type === 'hyp') {
      const n = ri(3, 9);
      return val(`$F$ et $G$ sont deux sous-espaces distincts de $\\R^${n}$, tous deux de dimension $${n - 1}$ : $\\dim(F\\cap G)$`, n - 2, '$F+G$ contient strictement $F$ : que vaut $\\dim(F+G)$ ?',
        `sorted(set(len(set(S)&set(T)) ${pairs(n, n - 1, n - 1)} if S!=T))==[ANS]`);
    }
    if (type === 'dir') {
      const n = ri(4, 9);
      if (ri(0, 1)) { const p = ri(1, n - 1); return val(`$F$ et $G$ sont supplémentaires dans $\\R^${n}$ et $\\dim F=${p}$ : $\\dim G$`, n - p, '$F\\oplus G=\\R^n$ : les dimensions s’ajoutent',
        `sorted(set(len(T) for k in range(${n + 1}) for T in combinations(range(${n}),k) if not set(T)&set(range(${p})) and len(set(T)|set(range(${p})))==${n}))==[ANS]`); }
      const [p, q] = until(() => [ri(1, 5), ri(1, 5)], ([p, q]) => p + q <= n && p + q > 2);
      return val(`$F$ et $G$ sous-espaces de $\\R^${n}$, $\\dim F=${p}$, $\\dim G=${q}$ et $F\\cap G=\\{0\\}$ : $\\dim(F+G)$`, p + q, G, `sorted(set(len(set(S)|set(T)) ${pairs(n, p, q)} if not set(S)&set(T)))==[ANS]`);
    }
    const n = ri(4, 8), [p, q] = until(() => [ri(2, n - 1), ri(2, n - 1)], ([p, q]) => (type === 'full' || ri(0, 3) ? p + q > n : p + q <= n));
    const FG = `$F$ et $G$ sous-espaces de $\\R^${n}$, $\\dim F=${p}$, $\\dim G=${q}$`;
    if (type === 'full') return val(`${FG} et $F+G=\\R^${n}$ : $\\dim(F\\cap G)$`, p + q - n, G, `sorted(set(len(set(S)&set(T)) ${pairs(n, p, q)} if len(set(S)|set(T))==${n}))==[ANS]`);
    if (type === 'min') return val(`${FG} : plus petite valeur possible de $\\dim(F\\cap G)$`, Math.max(0, p + q - n), `${G}, et $\\dim(F+G)\\leqslant n$ dans $\\R^n$`, `ANS-min(len(set(S)&set(T)) ${pairs(n, p, q)})`);
    return val(`${FG} : plus grande valeur possible de $\\dim(F+G)$`, Math.min(n, p + q), '$F+G$ est un sous-espace de $\\R^n$, et $\\dim(F+G)\\leqslant\\dim F+\\dim G$', `ANS-max(len(set(S)|set(T)) ${pairs(n, p, q)})`);
  } },

  { id: '31.G8', c: 31, l: 2, t: 'Paramètre pour lequel une famille est liée', k: 'Pour quelle(s) valeur(s) du réel $m$ la famille est-elle liée ?', make() {
    const type = pick(['lin', 'sq', 'quad', 'r3', 'r3', 'col', 'col2']);
    // an entry is a number, or [k] standing for m + k
    const tx = e => (Array.isArray(e) ? psum([[1, 'm'], [e[0], '']]) : String(e)), tp = e => (Array.isArray(e) ? `t+(${e[0]})` : String(e));
    const out = (V, roots, h, more = '') => {
      const names = V.length === 2 ? ['u', 'v'] : ['u', 'v', 'w'], M = `Matrix([${V.map(v => `[${v.map(tp)}]`)}])`;
      const q = `$(${names})$ avec ${enumTex(V.map((v, i) => `$${names[i]}=(${v.map(tx)})$`))}`;
      if (roots.length === 1) return { q, a: `$m=${fl(roots[0])}$${more}`, h, chk: { k: 'val', f: `lambda ANS: [sameset([ANS], c31_dep(${M}, t))]` } };
      return { q, a: `$m\\in\\{${roots.map(fl)}\\}$`, h, chk: { k: 'set', f: `lambda ANS: [sameset(ANS, c31_dep(${M}, t))]` } };
    };
    // no "déterminant" here: the word is not in the ECG program, only the criterion ad - bc
    const D2 = 'deux vecteurs $(a,b)$ et $(c,d)$ de $\\R^2$ forment une famille liée si et seulement si $ad-bc=0$', COL = 'deux vecteurs sont liés si et seulement s’ils sont colinéaires : toutes les coordonnées doivent être proportionnelles';
    if (type === 'lin') {
      // one entry of a 2×2 determinant is m + k
      const [e, s, k, m] = until(() => {
        const e = [nz(-4, 6), nz(-4, 6), nz(-4, 6), nz(-4, 6)], s = ri(0, 3), k = pick([0, 0, 0, 1, -1, 2, -2]);
        // u = (e0, e1), v = (e2, e3): e0 e3 = e1 e2
        const val = s === 0 ? fr(e[1] * e[2], e[3]) : s === 1 ? fr(e[0] * e[3], e[2]) : s === 2 ? fr(e[0] * e[3], e[1]) : fr(e[1] * e[2], e[0]);
        return [e, s, k, fr(val[0] - k * val[1], val[1])];
      }, ([e, s, , m]) => m[1] <= 3 && Math.abs(m[0]) <= 12 && m[0] !== 0 && new Set(e.filter((_, i) => i !== s).map(Math.abs)).size > 1);
      const E = e.map((v, i) => (i === s ? [k] : v));
      return out([[E[0], E[1]], [E[2], E[3]]], [m], D2);
    }
    if (type === 'sq') {
      const [b, c, k] = pick([[1, 4, 2], [4, 1, 2], [2, 8, 4], [8, 2, 4], [1, 9, 3], [9, 1, 3], [3, 12, 6], [2, 2, 2], [3, 3, 3], [4, 9, 6], [9, 4, 6], [1, 16, 4], [4, 4, 4], [-1, -4, 2], [-2, -8, 4], [-1, -9, 3], [-2, -2, 2], [-3, -3, 3], [-4, -1, 2], [-9, -4, 6]]);
      const s = ri(-3, 3), V = ri(0, 1) ? [[[s], b], [c, [s]]] : [[b, [s]], [[s], c]];
      return out(V, [fr(-s - k), fr(-s + k)], D2);
    }
    if (type === 'quad') {
      const [r1, r2] = until(() => [nz(-4, 5), nz(-4, 5)], ([x, y]) => x < y && x + y !== 0), N = -r1 * r2;
      const b = pick(range(Math.abs(N)).map(i => i + 1).filter(v => N % v === 0).flatMap(v => [v, -v])), c = N / b, d = -(r1 + r2);
      return out(ri(0, 1) ? [[[0], b], [c, [d]]] : [[[d], b], [c, [0]]], [fr(r1), fr(r2)], D2);
    }
    if (type === 'r3') {
      // u = (1, a, p), v = (0, 1, q), w = (al, be, m), up to the order of the coordinates and of the vectors
      const [V, m] = until(() => {
        const a = pick([0, 0, 1, -1, 2]), p = nz(-2, 3), q = nz(-2, 3), al = nz(-2, 3), be = ri(-2, 3), s = shuffled([0, 1, 2]);
        const V = [[1, a, p], [0, 1, q], [al, be, [0]]].map(v => s.map(i => v[i]));
        return [shuffled(V), al * p + (be - al * a) * q];
      }, ([, m]) => Math.abs(m) <= 12);
      return out(V, [fr(m)], 'les deux vecteurs sans $m$ ne sont pas colinéaires : le troisième doit être combinaison linéaire de ces deux-là');
    }
    if (type === 'col') {
      const [V, m] = until(() => {
        const a = [nz(-3, 3), nz(-3, 3), nz(-3, 3)], [p, q] = pick([[1, 2], [1, 3], [1, -2], [2, 1], [-1, 2], [2, 3], [3, 2], [2, -1], [-2, 3], [3, 1]]), V = [a.map(x => p * x), a.map(x => q * x)];
        const i = ri(0, 1), j = ri(0, 2), m = V[i][j];
        V[i][j] = [0];
        return [V, m, a];
      }, ([V, , a]) => content(a) === 1 && maxAbs(V.map(v => v.filter(Number.isInteger))) <= 9);
      return out(V, [fr(m)], COL);
    }
    // u = (a, m, c), v = (m, l²a, lc): v = l u exactly when m = l a
    const [V, m] = until(() => {
      const a = pick([1, 1, 2, 3, -1, -2]), l = pick([2, -2, 3, -1, -3]), c = nz(-3, 3), s = shuffled([0, 1, 2]);
      return [shuffled([[a, [0], c], [[0], l * l * a, l * c]].map(v => s.map(i => v[i]))), l * a];
    }, ([V]) => maxAbs(V.map(v => v.filter(Number.isInteger))) <= 12);
    return out(V, [fr(m)], COL, ` seulement : pour $m=${-m}$, les coordonnées ne sont pas toutes proportionnelles`);
  } },

  { id: '31.G9', c: 31, l: 2, t: 'Base d’un sous-espace défini par des équations', k: 'Donner une base de ce sous-espace.', make() {
    const type = pick(['plane', 'plane', 'line', 'line', 'line', 'r4', 'r4', 'r4']);
    if (type === 'plane') {
      const c = until(() => [ri(-4, 5), ri(-4, 5), ri(-4, 5)], c => c.filter(Boolean).length >= 2 && content(c) === 1 && c.find(Boolean) > 0);
      // solve for the coordinate with the smallest non-zero coefficient, and give the two others the values (1,0) and (0,1), up to a factor
      const i = [0, 1, 2].filter(j => c[j]).sort((p, q) => Math.abs(c[p]) - Math.abs(c[q]))[0];
      const B = [0, 1, 2].filter(j => j !== i).map(j => { const g = gcd(c[i], c[j]), s = Math.sign(c[i]), v = [0, 0, 0]; v[j] = s * c[i] / g; v[i] = -s * c[j] / g; return v; });
      return { q: `Le plan de $\\R^3$ d’équation $${eq(c)}$`, a: `$\\big(${B.map(vec)}\\big)$, par exemple`, h: 'exprimer une coordonnée en fonction des deux autres, puis donner à celles-ci les valeurs $(1,0)$ et $(0,1)$',
        chk: { k: 'tuples', f: `lambda T: [len(T)-len(Matrix([${J(c)}]).nullspace()), Matrix(T).rank()-len(T)]+[sum(p*q for p,q in zip(${J(c)},v)) for v in T]` } };
    }
    if (type === 'line') {
      // one equation between two coordinates, the other one giving the third coordinate
      const [N, d] = until(() => {
        const [i, j, k] = shuffled([0, 1, 2]), n1 = [0, 0, 0], n2 = [0, 0, 0];
        n1[i] = pick([1, 1, 2, 3]); n1[j] = nz(-3, 3);
        n2[i] = ri(-2, 3); n2[j] = ri(-2, 3); n2[k] = pick([1, 1, -1, 2]);
        return [shuffled([up(n1), up(n2)]), prim(cross(n1, n2)), n1, n2];
      }, ([, d, n1, n2]) => content(n1) === 1 && content(n2) === 1 && n2.filter(Boolean).length >= 2 && maxAbs([d]) <= 7);
      return { q: `La droite de $\\R^3$ d’équations $${eq(N[0])}$ et $${eq(N[1])}$`, a: `le vecteur $${vec(d)}$, ou tout vecteur non nul qui lui est colinéaire`, h: 'un seul vecteur non nul suffit : fixer la valeur d’une coordonnée que les équations n’obligent pas à être nulle, puis en déduire les deux autres',
        chk: { k: 'tuples', f: `lambda T: [len(T)-len(Matrix(${J(N)}).nullspace()), Matrix(T).rank()-len(T)]+list(Matrix(${J(N)})*Matrix(T).T)` } };
    }
    // in R^4: x_k = a x_i + b x_j and x_l = c x_i + d x_j + e x_k, the free coordinates being x_i and x_j
    const [N, B] = until(() => {
      const [i, j, k, l] = shuffled([0, 1, 2, 3]), [a, b, c, d] = [0, 1, 2, 3].map(() => pick([-2, -1, -1, 0, 0, 1, 1, 2])), e = pick([0, 0, 1, -1]);
      const n1 = [0, 0, 0, 0], n2 = [0, 0, 0, 0], v1 = [0, 0, 0, 0], v2 = [0, 0, 0, 0];
      n1[i] = a; n1[j] = b; n1[k] = -1;
      n2[i] = c; n2[j] = d; n2[k] = e; n2[l] = -1;
      v1[i] = 1; v1[k] = a; v1[l] = c + e * a;
      v2[j] = 1; v2[k] = b; v2[l] = d + e * b;
      return [shuffled([up(n1), up(n2)]), [i < j ? v1 : v2, i < j ? v2 : v1]];
    }, ([N, B]) => N.every(n => n.filter(Boolean).length >= 2) && N.flat().filter(Boolean).length >= 5 && maxAbs(B) <= 3);
    return { q: `Le sous-espace des $(x,y,z,t)\\in\\R^4$ tels que $${eq(N[0])}$ et $${eq(N[1])}$`, a: `$\\big(${B.map(vec)}\\big)$, par exemple`,
      h: 'exprimer deux coordonnées en fonction des deux autres, puis donner à celles-ci les valeurs $(1,0)$ et $(0,1)$',
      chk: { k: 'tuples', f: `lambda T: [len(T)-len(Matrix(${J(N)}).nullspace()), Matrix(T).rank()-len(T)]+list(Matrix(${J(N)})*Matrix(T).T)` } };
  } },

  { id: '31.G10', c: 31, l: 1, t: 'Rang d’une famille de polynômes', make() {
    const type = pick(['ech', 'ech', 'ech', 'rel', 'rel', 'same', 'same', 'four', 'four2']);
    const low = () => pick([-2, -1, 0, 0, 1, 1, 2]), pol = (deg, d) => [...range(deg).map(low), pick([1, 1, 1, -1, 2, 3]), ...Array(d - deg).fill(0)];
    const collinear = (p, q) => rank([p, q]) < 2;
    // the second check reads the justification: displayed relations and worded reasons (degrees, collinearity)
    const out = (P, why) => {
      const names = P.map((_, i) => `P_${i + 1}`), val = { k: 'val', f: `lambda ANS: [ANS-Matrix([[Poly(p,X).coeff_monomial(X**k) for k in range(${P[0].length})] for p in [${P.map(c => ppy(c, 'X'))}]]).rank()]` };
      return { q: `${P.map((c, i) => `$${names[i]}=${poly(c, 'X')}$`).join(', ')} : $\\rg(${names})$`, a: `$${rank(P)}$ : ${why}`,
        h: 'des polynômes non nuls de degrés deux à deux distincts forment une famille libre ; sinon, chercher une relation simple ou comparer les différences',
        chk: [val, { k: 'txt', f: `lambda ANS: c31_rels(ANS, ${J(names)}, ${J(P)})` }] };
    };
    const N3 = ['P_1', 'P_2', 'P_3'], N4 = [...N3, 'P_4'];
    if (type === 'ech') {
      const d = pick([2, 3, 3]), degs = d === 2 ? [0, 1, 2] : pick([[0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 3], [0, 2, 3], [1, 2, 3]]);
      const P = until(() => shuffled(degs.map(g => pol(g, d))), P => P.filter(c => c.filter(Boolean).length >= 2).length >= 2);
      return out(P, 'les degrés sont deux à deux distincts, donc la famille est libre');
    }
    if (type === 'rel') {
      const [all, c] = until(() => {
        const P1 = pol(pick([1, 2, 2]), 2), P2 = pol(2, 2), e = pick([1, -1]), S = comb([1, e], [P1, P2]), g = content(S) || 1;
        return [[P1, P2, S.map(v => v / g)], [1, e, -g]];
      }, ([all]) => all.every(nonzero) && [[0, 1], [0, 2], [1, 2]].every(([i, j]) => !collinear(all[i], all[j])) && maxAbs(all) <= 4);
      const [P, pos] = mix(all);
      return out(P, `$${relTex(range(3).map(i => c[[0, 1, 2].find(j => pos(j) === i)]), N3)}$`);
    }
    if (type === 'same') {
      // three polynomials X² + L_i: the rank is 1 + rank(L_2 - L_1, L_3 - L_1)
      const flat = ri(0, 1);
      const P = until(() => {
        if (!flat) return range(3).map(() => [ri(-3, 3), ri(-3, 3), 1]);
        const L = [ri(-2, 2), ri(-2, 2)], D = until(() => [ri(-1, 2), ri(-1, 2)], nonzero), t = shuffled([-2, -1, 0, 1, 2]).slice(0, 3);
        return t.map(k => [L[0] + k * D[0], L[1] + k * D[1], 1]);
      }, P => rank(P) === (flat ? 2 : 3) && distinct(P) && maxAbs(P) <= 4);
      return out(P, `$P_2-P_1$ et $P_3-P_1$ ${flat ? 'sont' : 'ne sont pas'} colinéaires`);
    }
    if (type === 'four') {
      const P = until(() => shuffled([pol(0, 2), pol(1, 2), pol(2, 2), pol(pick([1, 2]), 2)]), P => distinct(P) && [0, 1, 2, 3].every(i => [0, 1, 2, 3].every(j => j <= i || !collinear(P[i], P[j]))));
      return out(P, 'la famille contient des polynômes de degrés $0$, $1$ et $2$, et le rang ne peut pas dépasser la dimension de $\\R_2[X]$');
    }
    // two polynomials with disjoint sets of monomials, and two combinations of them
    const [all, cos] = until(() => {
      const i = ri(0, 2), P1 = [0, 1, 2].map(j => (j === i ? 0 : pick([1, 1, -1, 2]))), P2 = [0, 1, 2].map(j => (j === i ? 1 : 0));
      const cos = shuffled([[1, 1], [1, -1], [1, 2], [-1, 1], [2, 1], [1, -2]]).slice(0, 2);
      return [[P1, P2, ...cos.map(c => comb(c, [P1, P2]))], cos];
    }, ([all]) => maxAbs(all) <= 4);
    const [P, pos] = mix(all);
    return out(P, `${enumTex(cos.map((c, j) => `$${N4[pos(2 + j)]}=${psum(c.map((x, i) => [x, pos(i)]).sort((s, t) => s[1] - t[1]).map(([x, i]) => [x, N4[i]]))}$`))}, et $${N4[Math.min(pos(0), pos(1))]}$, $${N4[Math.max(pos(0), pos(1))]}$ ne sont pas colinéaires`);
  } },
];
