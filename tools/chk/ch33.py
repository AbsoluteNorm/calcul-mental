# Helpers of the checks of chapter 33 (js/parts/ch33.js), loaded by tools/verify_gen.py.
# They read what an answer displays (matrices, relations between columns, claims of the explanation)
# so that the checks can compare it with what sympy computes from the matrix of the question.


def c33_mats(s):
    """Every pmatrix of integers written in a string."""
    import re
    from sympy import Matrix
    return [Matrix([[int(c) for c in row.split('&')] for row in m.split('\\\\')])
            for m in re.findall(r'\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}', s)]


def c33_conj(sp):
    """A non-diagonal matrix similar to diag(sp): P diag(sp) P^-1 with P = (lower ones)(upper ones)."""
    from sympy import Matrix, diag
    n = len(sp)
    P = Matrix(n, n, lambda i, j: 1 if i >= j else 0) * Matrix(n, n, lambda i, j: 1 if i <= j else 0)
    return P * diag(*sp) * P.inv()


def c33_lin(s, names):
    """Coefficients on the given names of a combination written like 'C_1+2C_3' or '-C_2+C_3'."""
    import re
    co = dict.fromkeys(names, 0)
    rest = s.replace(' ', '')
    for sign, num, name in re.findall(r'([+-]?)(\d*)(C_\d)', rest):
        co[name] += (-1 if sign == '-' else 1) * (int(num) if num else 1)
    assert re.fullmatch(r'(?:[+-]?\d*C_\d)+', rest), s
    return [co[k] for k in names]


def c33_claims(ans, A):
    """Every claim of the explanation of 33.G8 (row sums, relations between columns, equal rows, a column
    reduced to its diagonal entry, rank, trace, last eigenvalue) is checked on the matrix A.
    Returns booleans; the first one says that at least two claims were recognised."""
    import re
    n, out = A.rows, []
    ev = A.eigenvals()
    m = re.search(r'ligne a pour somme \$(-?\d+)\$', ans)
    if m:
        out.append(all(sum(A.row(i)) == int(m.group(1)) for i in range(n)) and int(m.group(1)) in ev)
    for j, k, i in re.findall(r'C_(\d)=(-?\d*)C_(\d)', ans):
        k = -1 if k == '-' else 1 if k == '' else int(k)
        out.append(A[:, int(j) - 1] == k * A[:, int(i) - 1] and 0 in ev)
    if 'lignes sont égales' in ans:
        out.append(any(A.row(i) == A.row(j) for i in range(n) for j in range(i)) and 0 in ev)
    m = re.search(r'colonne \$C_(\d)\$ montre que \$(-?\d+)\$ est valeur propre', ans)
    if m:
        j, d = int(m.group(1)) - 1, int(m.group(2))
        out.append(all(A[i, j] == (d if i == j else 0) for i in range(n)) and d in ev)
    if 'de rang $1$' in ans:
        out.append(A.rank() == 1 and len(A.nullspace()) == n - 1)
    m = re.search(r'la trace, \$(-?\d+)\$, donne (?:la troisième|la dernière|l’autre)(?: valeur propre)? : \$(-?\d+)\$', ans)
    out.append(bool(m) and A.trace() == int(m.group(1)) and int(m.group(2)) in ev
               and sum(k * v for k, v in ev.items()) == int(m.group(1)))
    return [len(out) >= 2] + out
