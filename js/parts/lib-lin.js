// Shared by the linear algebra chapters (31 to 35): small exact matrix tools on integers.
import { gcd } from '../gen.js';

export const mul = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((s, v, k) => s + v * B[k][j], 0)));
export const madd = (A, B, k = 1) => A.map((r, i) => r.map((v, j) => v + k * B[i][j]));   // A + kB
export const scal = (k, A) => A.map(r => r.map(v => k * v));
export const transpose = M => M[0].map((_, j) => M.map(r => r[j]));
export const ident = n => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => +(i === j)));
export const diagm = d => d.map((v, i) => d.map((_, j) => (i === j ? v : 0)));
export const trace = M => M.reduce((s, r, i) => s + r[i], 0);
export const det2 = M => M[0][0] * M[1][1] - M[0][1] * M[1][0];
export const det3 = M => M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
export const dot = (u, v) => u.reduce((s, c, i) => s + c * v[i], 0);
export const cross = (u, v) => [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
// rank of an integer matrix (fraction-free elimination)
export function rank(M) {
  M = M.map(r => r.slice());
  let r = 0;
  for (let c = 0; c < M[0].length && r < M.length; c++) {
    const p = M.findIndex((row, i) => i >= r && row[c] !== 0);
    if (p < 0) continue;
    [M[r], M[p]] = [M[p], M[r]];
    for (let i = r + 1; i < M.length; i++) {
      const a = M[i][c], b = M[r][c];
      if (a) { M[i] = M[i].map((v, j) => v * b - a * M[r][j]); const g = M[i].reduce((g, v) => gcd(g, v), 0); if (g > 1) M[i] = M[i].map(v => v / g); }
    }
    r++;
  }
  return r;
}
// an integer vector divided by the gcd of its entries, first non-zero entry positive
export function prim(v) {
  const g = v.reduce((g, x) => gcd(g, x), 0) || 1, s = (v.find(x => x) || 1) < 0 ? -1 : 1;
  return v.map(x => s * x / g);
}
// notation: a vector of R^n in a line "(1,-2,3)", or as a column
export const vec = u => `(${u.join(',')})`;
export const col = u => `\\begin{pmatrix}${u.join('\\\\')}\\end{pmatrix}`;
