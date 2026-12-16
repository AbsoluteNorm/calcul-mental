# Helpers of the checks of chapter 35 (js/parts/ch35.js), loaded by tools/verify_gen.py.
# Nothing here knows how the JavaScript built its answer: vectors are read back from the answer and tested on
# the property asked (unit, orthogonal, eigenvector, fixed by the reflection...), extrema are compared with a
# fan of explicit vectors, the identities on norms are checked on two explicit vectors found by bisection.
# `tex` is the LaTeX reader of tools/verify_gen.py, handed over by the checks that need it.
import re as c35_re
import mpmath as c35_mp
from sympy import (Matrix as c35_Mx, eye as c35_eye, sqrt as c35_sqrt, Rational as c35_Q, Integer as c35_Z, Float as c35_Float,
                   simplify as c35_simplify, N as c35_N, cos as c35_cos, sin as c35_sin, pi as c35_pi)


def c35_num(s, tex):
    """The scalar written in front of a vector: '' is 1."""
    s = s.strip()
    return tex(s) if s else c35_Z(1)


def c35_col(body, tex):
    return c35_Mx([tex(c) for c in body.split(',')])


def c35_vec(ans, tex, k=0):
    """The k-th "= scalar(a,b,...)" of an answer (scalar: nothing or one fraction), as an exact column."""
    found = c35_re.findall(r'=((?:\\frac\{[^$=()]*\})?)\(([^()$]*)\)', ans)
    pre, body = found[k]
    return c35_num(pre, tex) * c35_col(body, tex)


def c35_onb(ans, tex, A):
    """35.G6: the vectors given are unit eigenvectors for the announced eigenvalues, pairwise orthogonal, n of them."""
    found = c35_re.findall(r'e_\d=((?:\\frac\{[^$=()]*\})?)\(([^()$]*)\)\$ \(valeur propre \$(-?\d+)\$\)', ans)
    vs = [(c35_num(p, tex) * c35_col(b, tex), int(l)) for p, b, l in found]
    out = [len(vs) == A.rows]
    for v, l in vs:
        out += [A * v - l * v, v.dot(v) - 1]
    out += [vs[i][0].dot(vs[j][0]) for i in range(len(vs)) for j in range(i)]
    return out


def c35_sign(ans, A):
    """35.G7: the sign announced for q(h) = tH A H, against the eigenvalues of the symmetric matrix A (40 digits)."""
    assert A.T == A
    c35_mp.mp.dps = 40
    ev = sorted(c35_mp.eigsy(c35_mp.matrix([[int(v) for v in row] for row in A.tolist()]), eigvals_only=True))
    ev = [c35_mp.mpf(0) if abs(v) < c35_mp.mpf(10) ** -25 else v for v in ev]
    lo, hi = ev[0], ev[-1]
    heads = {'$q(h)>0$ pour tout $h\\neq0$': lo > 0, '$q(h)<0$ pour tout $h\\neq0$': hi < 0, '$q(h)\\geqslant0$ pour tout $h$': lo == 0 and hi > 0,
             '$q(h)\\leqslant0$ pour tout $h$': hi == 0 and lo < 0, '$q$ change de signe': lo < 0 < hi}
    said = [h for h in heads if ans.startswith(h)]
    out = [len(said) == 1] + [heads[h] for h in said]
    out.append(('s’annule en des vecteurs non nuls' in ans) == any('geq' in h or 'leq' in h for h in said))
    m = c35_re.search(r'produit \$ad-b\^2=(-?\d+)', ans)
    if m:
        out.append(A.det() == int(m.group(1)))
    m = c35_re.search(r'somme \$(-?\d+)', ans)
    if m:
        out.append(A.trace() == int(m.group(1)))
    if '$ad-b^2=0$' in ans:
        out.append(A.det() == 0)
    m = c35_re.search(r'valeurs propres de \$A\$ sont (.*)$', ans)
    if m:
        out.append(sorted(int(v) for v in c35_re.findall(r'-?\d+', m.group(1))) == [int(c35_mp.nint(v)) for v in ev])
        out += [abs(v - c35_mp.nint(v)) < c35_mp.mpf(10) ** -25 for v in ev]
    return out


def c35_fan(n, count=60):
    """Unit vectors of R^n in many directions (deterministic)."""
    c35_mp.mp.dps = 30
    out = []
    for k in range(1, count + 1):
        v = [c35_mp.sin(k * (i + 1)) + c35_mp.cos(k * k + 3 * i) for i in range(n)]
        r = c35_mp.sqrt(sum(c * c for c in v))
        out.append([c / r for c in v])
    return out


def c35_maxlin(ans, a, r2, sense=1):
    """35.G5: largest (sense 1) or smallest (-1) value of <a, x> on the sphere |x|^2 = r2: reached at a point of the
    sphere, and never passed on a fan of directions."""
    A, r = c35_Mx(a), c35_sqrt(r2)
    x0 = sense * r * A / A.norm()
    out = [x0.dot(x0) - r2, A.dot(x0) - ans]
    top, rr = c35_mp.mpf(str(c35_N(ans, 30))), c35_mp.sqrt(r2)
    for v in c35_fan(len(a)):
        val = rr * sum(c * w for c, w in zip(a, v))
        out.append(bool(sense * val <= sense * top + c35_mp.mpf(10) ** -15))
    return out


def c35_minsq(ans, a, d):
    """35.G5: smallest value of |x|^2 on the hyperplane <a, x> = d: reached, and the other points are farther."""
    A = c35_Mx(a)
    x0 = c35_Q(d) * A / A.dot(A)
    out = [A.dot(x0) - d, x0.dot(x0) - ans]
    for w in A.T.nullspace():
        for t in (1, -2, c35_Q(1, 3)):
            y = x0 + t * w
            out += [A.dot(y) - d, bool(y.dot(y) > ans)]
    return out


def c35_ext(ans, a, b, what, sense):
    """35.G5: largest (sense 1) or smallest (-1) value of <u,v> ('dot'), |u+v| ('sum') or |u-v| ('diff') when
    |u| = a and |v| = b: over the angles 0, 1, ..., 180 degrees between u and v."""
    c35_mp.mp.dps = 30
    vals = []
    for k in range(181):
        t = c35_mp.pi * k / 180
        v = (b * c35_mp.cos(t), b * c35_mp.sin(t))
        vals.append({'dot': a * v[0], 'sum': c35_mp.hypot(a + v[0], v[1]), 'diff': c35_mp.hypot(a - v[0], v[1])}[what])
    best = max(vals) if sense == 1 else min(vals)
    return [bool(abs(best - c35_mp.mpf(str(c35_N(ans, 30)))) < c35_mp.mpf(10) ** -15)]


def c35_polar(ans, s2, d2):
    """35.G4: <u,v> when |u+v|^2 = s2 and |u-v|^2 = d2, on explicit vectors (u+v and u-v at an arbitrary angle)."""
    p = c35_sqrt(s2) * c35_Mx([1, 0])
    m = c35_sqrt(d2) * c35_Mx([c35_Q(3, 5), c35_Q(4, 5)])
    u, v = (p + m) / 2, (p - m) / 2
    return [(u + v).dot(u + v) - s2, (u - v).dot(u - v) - d2, u.dot(v) - ans]


def c35_ids(ans, what, a2, b2, c2, sign=1):
    """35.G4: |u|^2 = a2, |v|^2 = b2 and |u + sign v|^2 = c2 on two explicit vectors of the plane, whose angle is found
    by bisection (no identity used); then 'dot': <u,v>, 'other': |u - sign v|."""
    c35_mp.mp.dps = 40
    a, b = c35_mp.sqrt(a2), c35_mp.sqrt(b2)
    f = lambda t: (a + sign * b * c35_mp.cos(t)) ** 2 + (b * c35_mp.sin(t)) ** 2 - c2
    lo, hi = c35_mp.mpf(0), c35_mp.pi
    assert f(lo) * f(hi) <= 0, 'no such vectors'
    up = f(lo) > 0
    for _ in range(200):
        mid = (lo + hi) / 2
        if (f(mid) > 0) == up:
            lo = mid
        else:
            hi = mid
    t = (lo + hi) / 2
    v = (b * c35_mp.cos(t), b * c35_mp.sin(t))
    got = a * v[0] if what == 'dot' else c35_mp.hypot(a - sign * v[0], v[1])
    return [bool(abs(got - c35_mp.mpf(str(c35_N(ans, 35)))) < c35_mp.mpf(10) ** -20)]


def c35_orth(ans, tex, M):
    """35.G9: 'Oui : ...' / 'Non : ...' for "is M orthogonal?", with the quantities quoted in the reason."""
    n = M.rows
    G = (M.T * M).applyfunc(c35_simplify)
    yes = G == c35_eye(n)
    out = [ans.startswith('Oui : ') == yes, ans.startswith('Non : ') == (not yes)]
    reasons = 0
    for j, val in c35_re.findall(r'\\\|C_(\d)\\\|\^2=([^$]*?)\\neq1', ans):
        reasons += 1
        out += [c35_simplify(G[int(j) - 1, int(j) - 1] - tex(val)) == 0, G[int(j) - 1, int(j) - 1] != 1]
    for i, j, val in c35_re.findall(r'\\langle C_(\d),C_(\d)\\rangle=([^$]*?)\\neq0', ans):
        reasons += 1
        out += [i != j, c35_simplify(G[int(i) - 1, int(j) - 1] - tex(val)) == 0, G[int(i) - 1, int(j) - 1] != 0]
    out.append(yes or reasons >= 1)
    if 'ses colonnes sont orthogonales' in ans:
        out.append(all(G[i, j] == 0 for i in range(n) for j in range(n) if i != j))
    return out


def c35_plane(ans, tex, M):
    """35.G10: a rotation with its angle in ]-pi, pi], or a reflection with a vector of its axis."""
    d = c35_simplify(M.det())
    if ans.startswith('Rotation d’angle $'):
        th = tex(c35_re.match(r'Rotation d’angle \$(.*?)\$', ans).group(1))
        R = c35_Mx([[c35_cos(th), -c35_sin(th)], [c35_sin(th), c35_cos(th)]])
        return [d == 1, (M - R).applyfunc(c35_simplify), bool(-c35_pi < th), bool(th <= c35_pi)]
    m = c35_re.match(r'Réflexion d’axe \$\\Vect\\big\(\((.*?)\)\\big\)\$', ans)
    v = c35_col(m.group(1), tex)
    return [d == -1, (M.T * M - c35_eye(2)).applyfunc(c35_simplify), (M * v - v).applyfunc(c35_simplify), any(c != 0 for c in v)]


def c35_coord(x, ws, ns):
    """35.G1: the coordinates of x in the basis (w_i / sqrt(n_i)), by solving the system (orthonormality not used)."""
    P = c35_Mx.hstack(*[c35_Mx(w) / c35_sqrt(m) for w, m in zip(ws, ns)])
    return P.LUsolve(c35_Mx(x)).applyfunc(c35_simplify)


C35_E = [c35_Mx([1, 1, 1]) / c35_sqrt(3), c35_Mx([1, -1, 0]) / c35_sqrt(2), c35_Mx([1, 1, -2]) / c35_sqrt(6)]


def c35_abs(cs):
    """The vector c_1 E_1 + c_2 E_2 (+ c_3 E_3) for one explicit orthonormal family (E_i) of R^3 with square roots."""
    out = c35_Mx([0, 0, 0])
    for c, e in zip(cs, C35_E):
        out += c * e
    return out


def c35_perp(vs):
    """A basis of the orthogonal of Vect(vs), as columns."""
    return c35_Mx(vs).nullspace()


def c35_proj(x, us):
    """Orthogonal projection of x on Vect(us), by the normal equations (no orthogonality of the u_i used).
    us: lists or columns."""
    A = c35_Mx.hstack(*[c35_Mx(u) for u in us])
    X = c35_Mx(x)
    return A * (A.T * A).inv() * A.T * X


def c35_inperp(vecs, eqs):
    """35.G2: the vectors read span the orthogonal of F = {x : eqs x = 0} (orthogonal to F, free, enough of them)."""
    E = c35_Mx(eqs)
    F = E.nullspace()
    V = c35_Mx([list(v) for v in vecs])
    return [V.rank() == len(vecs), len(vecs) == E.cols - len(F)] + [c35_Mx(list(v)).dot(f) for v in vecs for f in F]


def c35_eqn(ans, tex, u):
    """35.G2: the equation "… = 0" written in the answer is one of the plane orthogonal to u (R^3) or of the line (R^2)."""
    lhs = c35_re.search(r'\$([^$]*)=0\$', ans).group(1)
    e = tex(lhs)
    d = {str(s): s for s in e.free_symbols}
    names = 'xyz'[:len(u)]
    v = c35_Mx([e.diff(d[k]) if k in d else 0 for k in names])
    lin = sum((v[i] * d[k] for i, k in enumerate(names) if k in d), c35_Z(0))
    return [set(d) <= set(names), c35_simplify(e - lin) == 0, any(c != 0 for c in v), c35_Mx([list(v), list(u)]).rank() == 1]


def c35_rayleigh(lo, hi, A):
    """35.G7: lo and hi are eigenvalues of the symmetric matrix A, and h -> tH A H stays in [lo, hi] on unit vectors."""
    n = A.rows
    out = [A.T == A, (A - lo * c35_eye(n)).det(), (A - hi * c35_eye(n)).det()]
    rows = [[int(v) for v in r] for r in A.tolist()]
    l, h = c35_mp.mpf(str(c35_N(lo, 30))), c35_mp.mpf(str(c35_N(hi, 30)))
    for v in c35_fan(n):
        q = sum(rows[i][j] * v[i] * v[j] for i in range(n) for j in range(n))
        out.append(bool(l - c35_mp.mpf(10) ** -15 <= q <= h + c35_mp.mpf(10) ** -15))
    return out


def c35_order(k, M):
    """35.G10: k is the smallest integer >= 1 with M^k = I_2 (numerically, on the exact matrix)."""
    k = int(k)
    far = lambda P: max(abs(complex(c35_N(v, 30))) for v in (P - c35_eye(2)))
    return [k >= 1, far(M ** k) < 1e-12] + [far(M ** j) > 1e-6 for j in range(1, k)]
