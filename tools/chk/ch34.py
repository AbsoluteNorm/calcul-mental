# Helpers of the checks of chapter 34 (js/parts/ch34.js), loaded by tools/verify_gen.py.
# Nothing here knows how the JavaScript built its answer: diagonalisability and similarity are decided
# from the matrices (ranks of A - l*I and of its powers), the formulas in n are compared with actual
# matrix powers, the minimal polynomial is the first linear relation between I, A, A^2, ...
import re as c34_re
import mpmath as c34_mp
from sympy import (Matrix as c34_Mx, eye as c34_eye, zeros as c34_zeros, diag as c34_dg, Symbol as c34_Sym,
                   expand as c34_expand, sympify as c34_sympify, Float as c34_Float, Integer as c34_Z, Poly as c34_Poly)

c34_X = c34_Sym('X')


def c34_P(n):
    """A fixed invertible matrix of size n (neither triangular nor a permutation)."""
    P = c34_Mx({2: [[1, 2], [1, 3]], 3: [[1, 1, 0], [0, 1, 1], [1, 0, 2]],
                4: [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 2]]}[n])
    assert P.det() != 0
    return P


def c34_conj(D):
    """P D P^{-1} for the fixed P: a matrix similar to D that does not look like D."""
    P = c34_P(D.rows)
    return P * D * P.inv()


def c34_geo(A, l):
    """Dimension of Ker(A - l I)."""
    return A.rows - (A - l * c34_eye(A.rows)).rank()


def c34_ints(s):
    return [int(v) for v in c34_re.findall(r'-?\d+', s)]


def c34_coef(sign, digits):
    """'-', '2' -> the l of "A-2I" (2); '+', '' -> the l of "A+I" (-1)."""
    return (1 if sign == '-' else -1) * int(digits or 1)


def c34_mats(s):
    """Every pmatrix of an answer, entries read as integers."""
    return [c34_Mx([[int(c) for c in row.split('&')] for row in body.split('\\\\')])
            for body in c34_re.findall(r'\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}', s, c34_re.S)]


def c34_isdiag(A):
    """Diagonalisable over R: the minimal polynomial has only simple roots, all of them real (exact: no radicals)."""
    p = c34_Poly(c34_minpoly(A), c34_X)
    return p.gcd(p.diff()).degree() == 0 and p.count_roots() == p.degree()


def c34_diag(ans, A):
    """Answer 'Oui : reason' / 'Non : reason' of 34.G1: the verdict, then every claim of the reason."""
    n, cache = A.rows, {}

    def ev():  # only where the reason speaks of eigenvalues: a symmetric matrix may have ugly ones
        if 'v' not in cache:
            cache['v'] = A.eigenvals()
        return cache['v']
    out = [ans.startswith('Oui : ') == c34_isdiag(A), ans.startswith('Non : ') == (not c34_isdiag(A))]
    reasons = 0
    if 'aucune valeur propre réelle' in ans:
        reasons += 1
        out += ['A^2=-I_%d' % n in ans, A * A == -c34_eye(n), not any(l.is_real for l in ev())]
    for sg, dg, size, r in c34_re.findall(r'\\rg\(A([+-])(\d*)I_(\d)\)=(\d)', ans):
        out += [int(size) == n, (A - c34_coef(sg, dg) * c34_eye(n)).rank() == int(r)]
    for r in c34_re.findall(r'\\rg A=(\d)', ans):
        out.append(A.rank() == int(r))
    dims = c34_re.findall(r'\\dim E_\{(-?\d+)\}\(A\)=(\d)', ans)
    for l, d in dims:
        out.append(c34_geo(A, int(l)) == int(d))
    for t in c34_re.findall(r'\\tr A=(-?\d+)', ans):
        out.append(A.trace() == int(t))
    m = c34_re.search(r'la somme vaut \$(\d)(?:<(\d))?\$', ans)
    if m:
        reasons += 1
        out += [sorted(int(l) for l, _ in dims) == sorted(ev()), sum(int(d) for _, d in dims) == int(m.group(1)),
                (int(m.group(1)) == n) if m.group(2) is None else (int(m.group(2)) == n and int(m.group(1)) < n)]
    m = c34_re.search(r'la seule valeur propre est \$(-?\d+)\$', ans)
    if m:
        reasons += 1
        out += [list(ev()) == [int(m.group(1))], A != int(m.group(1)) * c34_eye(n)]
    m = c34_re.search(r'\$(\d)\$ valeurs propres distinctes, (.*)$', ans)
    if m:
        reasons += 1
        out += [int(m.group(1)) == n, len(ev()) == n, sorted(c34_ints(m.group(2))) == sorted(ev())]
    if 'symétrique réelle' in ans:
        reasons += 1
        out.append(A.T == A)
    if 'déjà diagonale' in ans:
        reasons += 1
        out.append(A.is_diagonal())
    m = c34_re.search(r'\$AC=(-?\d*)C\$', ans)
    if m:
        reasons += 1
        t = int(m.group(1) + '1') if m.group(1) in ('', '-') else int(m.group(1))
        out += [t != 0, c34_geo(A, 0) + c34_geo(A, t) == n] + [A * A[:, j] == t * A[:, j] for j in range(n)]
    if 'A^2=(\\tr A)A=0' in ans:
        out += [A * A == c34_zeros(n, n), A != c34_zeros(n, n)]
    return out + [reasons >= 1]


def c34_similar(A, B):
    """Similar matrices: same characteristic polynomial and same ranks of (M - l I)^k for every eigenvalue."""
    n = A.rows
    if c34_expand(A.charpoly(c34_X).as_expr() - B.charpoly(c34_X).as_expr()) != 0:
        return False
    return all(((A - l * c34_eye(n)) ** k).rank() == ((B - l * c34_eye(n)) ** k).rank()
               for l in A.eigenvals() for k in range(1, n + 1))


def c34_sim(ans, A, B):
    """Answer 'Oui : reason' / 'Non : reason' of 34.G6: the verdict, then the invariants quoted."""
    n, M = A.rows, {'A': A, 'B': B}
    yes = c34_similar(A, B)
    out = [ans.startswith('Oui : ') == yes, ans.startswith('Non : ') == (not yes)]
    reasons = 0
    m = c34_re.search(r'\\tr A=(-?\d+)\\neq\\tr B=(-?\d+)', ans)
    if m:
        reasons += 1
        out += [A.trace() == int(m.group(1)), B.trace() == int(m.group(2)), A.trace() != B.trace()]
    rk = [(name, 0, int(r)) for name, r in c34_re.findall(r'\\rg ([AB])=(\d)', ans)]
    rk += [(name, c34_coef(sg, dg), int(r)) for name, sg, dg, size, r in c34_re.findall(r'\\rg\(([AB])([+-])(\d*)I_(\d)\)=(\d)', ans)
           if int(size) == n]
    if rk:
        reasons += 1
        out += [len(rk) == 2, rk[0][0] != rk[1][0], rk[0][1] == rk[1][1], rk[0][2] != rk[1][2]]
        out += [(M[name] - l * c34_eye(n)).rank() == r for name, l, r in rk]
    sp = c34_re.findall(r'\\Sp\(([AB])\)=\\\{([^}]*)\\\}', ans)
    if sp:
        reasons += 1
        out += [len(sp) == 2, sp[0][0] != sp[1][0], sorted(c34_ints(sp[0][1])) != sorted(c34_ints(sp[1][1]))]
        out += [sorted(c34_ints(vals)) == sorted(M[name].eigenvals()) for name, vals in sp]
    m = c34_re.search(r'la seule matrice semblable à \$(-?\d*)I_(\d)\$', ans)
    if m:
        reasons += 1
        l = int(m.group(1) + '1') if m.group(1) in ('', '-') else int(m.group(1))
        out += [int(m.group(2)) == n, sorted([A == l * c34_eye(n), B == l * c34_eye(n)]) == [False, True]]
    m = c34_re.search(r'les mêmes \$(\d)\$ valeurs propres distinctes, (.*?) :', ans)
    if m:
        reasons += 1
        vals = sorted(c34_ints(m.group(2)))
        out += [int(m.group(1)) == n, len(vals) == n, len(set(vals)) == n, vals == sorted(A.eigenvals()), vals == sorted(B.eigenvals())]
    return out + [reasons == 1]


def c34_lin(expr, names):
    """Coefficients of an expression that must be linear in the symbols of the given names."""
    expr = c34_expand(c34_sympify(expr))
    syms = [c34_Sym(s) for s in names]
    cs = [expr.coeff(s) for s in syms]
    assert c34_expand(expr - sum(c * s for c, s in zip(cs, syms))) == 0, expr
    assert not any(c.has(*syms) for c in cs), expr
    return cs


def c34_cols(ans, lams, order, scal):
    """34.G2: P^{-1} A P when the columns of P are scal[j] * (eigenvector number order[j])."""
    U = c34_P(len(lams))
    A = U * c34_dg(*lams) * U.inv()
    P = c34_Mx.hstack(*[scal[j] * U[:, order[j]] for j in range(len(order))])
    return ans - P.inv() * A * P


def c34_pw(ans, names, lams, coefs, k):
    """34.G3: A^k x for x = sum coefs[i] u_i and A u_i = lams[i] u_i, on an explicit matrix; k = 'n': n = 0 (or 1) to 6."""
    m = len(names)
    U = c34_P(m)
    A = U * c34_dg(*lams) * U.inv()
    x = U * c34_Mx(coefs)
    out = []
    for kk in ([k] if k != 'n' else range(0 if all(lams) else 1, 7)):
        cs = c34_lin(c34_sympify(ans).subs(c34_Sym('n'), kk), names)
        out.append(U * c34_Mx(cs) - A ** kk * x)
    return out


def c34_ann(ans, a, b, p):
    """34.G5: A^n = c1(n) A + c0(n) I on an explicit matrix of size p annihilated by (X-a)(X-b), n = 0..7."""
    I = c34_eye(p)
    M = c34_conj(c34_dg(*([a] + [b] * (p - 1))))
    assert (M - a * I) * (M - b * I) == c34_zeros(p, p) and not M.is_diagonal()
    out = []
    for k in range(0, 8):
        c1, c0 = c34_lin(c34_sympify(ans).subs(c34_Sym('n'), k), ['A', 'I_{%d}' % p])
        out.append(c1 * M + c0 * I - M ** k)
    return out


def c34_annk(ans, a, b, p, k):
    """34.G5 with a number as exponent: A^k = c1 A + c0 I on the same explicit matrix."""
    I = c34_eye(p)
    M = c34_conj(c34_dg(*([a] + [b] * (p - 1))))
    assert (M - a * I) * (M - b * I) == c34_zeros(p, p) and not M.is_diagonal()
    c1, c0 = c34_lin(ans, ['A', 'I_{%d}' % p])
    return c1 * M + c0 * I - M ** k


def c34_ch2(ans, M, k):
    """34.G7: M^k (k = 2, 3 or -1) written c1 A + c0 I_2."""
    c1, c0 = c34_lin(ans, ['A', 'I_{2}'])
    return [c1 * M + c0 * c34_eye(2) - M ** k, c34_Z(0) if not M.is_diagonal() or M[0, 0] != M[1, 1] else c34_Z(1)]


def c34_minpoly(M):
    """Minimal polynomial in X: the first power of M that is a combination of the lower ones."""
    n, pows = M.rows, [c34_eye(M.rows)]
    for d in range(1, n + 1):
        pows.append(pows[-1] * M)
        S = c34_Mx([list(p) for p in pows[:d]]).T
        target = c34_Mx(list(pows[d]))
        if S.row_join(target).rank() == d:
            c = (S.T * S).inv() * S.T * target
            assert S * c == target
            return c34_expand(c34_X ** d - sum(c[k] * c34_X ** k for k in range(d)))
    raise ValueError('no annihilating polynomial of degree <= n')


def c34_expm(M):
    """exp(M) numerically (mpmath, 40 digits), as a sympy matrix."""
    c34_mp.mp.dps = 40
    E = c34_mp.expm(c34_mp.matrix([[c34_mp.mpmathify(str(v.evalf(45))) for v in row] for row in M.tolist()]))
    return c34_Mx(M.rows, M.cols, lambda i, j: c34_Float(c34_mp.nstr(E[i, j], 38), 38))


def c34_tri(roots):
    """A matrix whose characteristic polynomial is the product of the X - r: triangular with ones above the
    diagonal, then conjugated so that nothing can be read on it."""
    n = len(roots)
    T = c34_Mx(n, n, lambda i, j: roots[i] if i == j else 1 if j == i + 1 else 0)
    M = c34_conj(T)
    want = 1
    for r in roots:
        want *= c34_X - r
    assert c34_expand(M.charpoly(c34_X).as_expr() - want) == 0
    return M


def c34_comp(c):
    """The companion matrix of the unitary polynomial of coefficients c (c[k] on X^k)."""
    n = len(c) - 1
    assert c[n] == 1
    M = c34_Mx(n, n, lambda i, j: -c[i] if j == n - 1 else 1 if i == j + 1 else 0)
    assert c34_expand(M.charpoly(c34_X).as_expr() - sum(c[k] * c34_X ** k for k in range(n + 1))) == 0
    return M


def c34_expf(ans, M, t0=None):
    """34.G10: exp(tM) written c1(t) A + c0(t) I_2 for an explicit 2x2 matrix M, compared at t = 7/10."""
    from sympy import Rational
    t0 = Rational(7, 10) if t0 is None else t0
    c1, c0 = c34_lin(ans, ['A', 'I_{2}'])
    t = c34_Sym('t')
    return (c1 * M + c0 * c34_eye(2)).subs(t, t0) - c34_expm(t0 * M)
