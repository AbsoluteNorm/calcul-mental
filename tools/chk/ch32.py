# Helpers of the checks of chapter 32 (js/parts/ch32.js), loaded by tools/verify_gen.py.
# The questions on dimensions are recomputed on explicit matrices (rank, kernel), not by the formulas.


def c32_dim(kind, a, b=1):
    """Dimension of R^a ('R'), R_a[X] ('P') or M_{a,b}(R) ('M'), by counting a basis."""
    from sympy import Symbol, Poly, eye
    if kind == 'R':
        return eye(a).rank()
    if kind == 'P':
        X = Symbol('X')
        return len(Poly(sum(X**k for k in range(a + 1)), X).all_coeffs())
    if kind == 'M':
        return len([(i, j) for i in range(a) for j in range(b)])
    raise ValueError(kind)


def c32_model(p, n, r):
    """A p x n matrix of rank r: r ones on the diagonal, between two invertible triangular matrices."""
    from sympy import Matrix, zeros
    assert 0 <= r <= min(p, n)
    D = zeros(p, n)
    for i in range(r):
        D[i, i] = 1
    return Matrix(p, p, lambda i, j: 1 if i >= j else 0) * D * Matrix(n, n, lambda i, j: 1 if i <= j else 0)


def c32_maps(p, n):
    """One linear map from R^n to R^p of each rank, as matrices."""
    return [c32_model(p, n, r) for r in range(min(p, n) + 1)]


def c32_one(L):
    """The only element of L: the data of the question must determine the answer."""
    L = list(L)
    assert len(L) == 1, L
    return L[0]


def c32_label(M):
    """Injectivity and surjectivity of X -> MX, read on the kernels of M and of its transpose."""
    inj, sur = not M.nullspace(), not M.T.nullspace()
    if inj and sur:
        return 'bijective'
    if inj:
        return 'injective, non surjective'
    if sur:
        return 'surjective, non injective'
    return 'ni injective ni surjective'


def c32_nature(A):
    """Projector, symmetry or neither, by the ranks (A is a projector iff rg A + rg(I - A) = n)."""
    from sympy import eye
    n = A.rows
    if A.rank() + (eye(n) - A).rank() == n:
        return 'projecteur'
    if (A - eye(n)).rank() + (A + eye(n)).rank() == n:
        return 'symétrie'
    return 'ni l’un ni l’autre'


def c32_mats(s):
    """Every pmatrix of integers written in a string."""
    import re
    from sympy import Matrix
    return [Matrix([[int(c) for c in row.split('&')] for row in m.split('\\\\')])
            for m in re.findall(r'\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}', s)]


def c32_coefs(s):
    """The integer written in front of each 'f(' of a string: nothing or '+' is 1, '-' is -1."""
    import re
    return [int(c + '1') if c in ('', '+', '-') else int(c) for c in re.findall(r'([+-]?\d*)f\(', s)]


def c32_lin(s, names):
    """Coefficients on the given names of a combination written like '2u-v' or 'C_1+2C_3' ('0' for none)."""
    import re
    co = dict.fromkeys(names, 0)
    pos = 0
    for m in re.finditer(r'([+-]?)(\d*)(' + '|'.join(re.escape(n) for n in names) + ')', '' if s == '0' else s):
        assert m.start() == pos, s
        pos = m.end()
        co[m.group(3)] += int(m.group(1) + (m.group(2) or '1'))
    assert pos == len('' if s == '0' else s), s
    return [co[n] for n in names]
