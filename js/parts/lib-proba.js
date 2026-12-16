// Shared by the counting and probability chapters (36 to 46): exact rationals [n, d] and the notations.
import { gcd, fr, fl, radd, rmul, rdiv } from '../gen.js';

export const binom = (n, k) => { if (k < 0 || k > n) return 0; let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); };
export const rsub = (p, q) => radd(p, [-q[0], q[1]]);
export const rpow = (p, k) => fr(p[0] ** k, p[1] ** k);
export const rsum = L => L.reduce(radd, [0, 1]);
export const rcmp = (p, q) => p[0] * q[1] - q[0] * p[1];          // sign of p - q
export const rpy = ([n, d]) => `Rational(${n},${d})`;             // for the sympy check
// a rational with a finite decimal expansion, with the French comma: [3, 20] -> "0{,}15". Returns null otherwise.
export function dec([n, d]) {
  [n, d] = fr(n, d);
  let k = 0, m = d;
  while (m % 2 === 0) { m /= 2; k++; }
  let j = 0;
  while (m % 5 === 0) { m /= 5; j++; }
  if (m !== 1) return null;
  const e = Math.max(k, j), u = Math.abs(n) * 10 ** e / d, s = String(Math.round(u)).padStart(e + 1, '0');
  return (n < 0 ? '-' : '') + (e ? `${s.slice(0, -e)}{,}${s.slice(-e)}` : s);
}
// a decimal given as an integer number of hundredths, thousandths...: d2(35) -> [7, 20]
export const cents = (k, unit = 100) => fr(k, unit);
// notations
export const ent = (a, b) => `\\llbracket ${a},${b}\\rrbracket`;   // integer interval
export const LAW = {
  U: (a, b) => `\\mathcal{U}(${ent(a, b)})`,        // uniform on integers a..b
  Ber: p => `\\mathcal{B}(${p})`,                    // Bernoulli
  B: (n, p) => `\\mathcal{B}(${n},${p})`,            // binomial
  G: p => `\\mathcal{G}(${p})`,                      // geometric on N*
  P: l => `\\mathcal{P}(${l})`,                      // Poisson
  Uc: (a, b) => `\\mathcal{U}([${a},${b}])`,         // uniform on a segment
  E: l => `\\mathcal{E}(${l})`,                      // exponential
  N: (m, v) => `\\mathcal{N}(${m},${v})`,            // normal, second parameter = variance
  gam: nu => `\\gamma(${nu})`,                       // gamma
};
// "X follows the law": the macro \suit is ↪ or ∼ according to the user's setting
export const follows = (X, law) => `${X}\\suit${law}`;
export { gcd, fr, fl, radd, rmul, rdiv };
