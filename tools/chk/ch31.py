# Helpers of the checks of chapter 31 (js/parts/ch31.js), loaded by tools/verify_gen.py.
# Every dimension is recomputed as a number of unknowns minus the rank of explicit linear conditions.
import re as c31_re
from sympy import Matrix as c31_M, Integer as c31_Z, solve as c31_solve


def c31_null(rows, nvars):
    """Dimension of the solution space of a homogeneous linear system in nvars unknowns."""
    return nvars - (c31_M(rows).rank() if rows else 0)


def c31_mat(n, p, cond):
    """dim {A in M_{n,p}(R) : cond}, the n*p coefficients being the unknowns."""
    def row(*terms):
        r = [0] * (n * p)
        for i, j, c in terms:
            r[i * p + j] += c
        return r
    rows = []
    for i in range(n):
        for j in range(p):
            if cond == 'sym' and i < j:
                rows.append(row((i, j, 1), (j, i, -1)))
            if cond == 'anti' and i <= j:
                rows.append(row((i, j, 1), (j, i, 1)))
            if cond == 'sup' and i > j:
                rows.append(row((i, j, 1)))
            if cond == 'inf' and i < j:
                rows.append(row((i, j, 1)))
            if cond == 'ssup' and i >= j:
                rows.append(row((i, j, 1)))
            if cond == 'diag' and i != j:
                rows.append(row((i, j, 1)))
    if cond == 'tr0':
        rows.append(row(*[(i, i, 1) for i in range(n)]))
    if cond not in ('all', 'sym', 'anti', 'sup', 'inf', 'ssup', 'diag', 'tr0'):
        raise ValueError(cond)
    return c31_null(rows, n * p)


def c31_pol(n, conds):
    """dim {P in R_n[X] : conds}, the n+1 coefficients being the unknowns.
    ('val', a): P(a)=0   ('der', a): P'(a)=0   ('even',): P(-x)=P(x)   ('odd',): P(-x)=-P(x)"""
    rows = []
    for c in conds:
        if c[0] == 'val':
            rows.append([c31_Z(c[1]) ** k for k in range(n + 1)])
        elif c[0] == 'der':
            rows.append([k * c31_Z(c[1]) ** (k - 1) if k else 0 for k in range(n + 1)])
        elif c[0] == 'even':   # the identity is imposed at n+1 points, enough for a degree <= n
            rows += [[c31_Z(-x) ** k - c31_Z(x) ** k for k in range(n + 1)] for x in range(1, n + 2)]
        elif c[0] == 'odd':
            rows += [[c31_Z(-x) ** k + c31_Z(x) ** k for k in range(n + 1)] for x in range(0, n + 1)]
        else:
            raise ValueError(c)
    return c31_null(rows, n + 1)


def c31_rec(a, b, N=9):
    """dim of the sequences (u_0..u_{N-1}) with u_{k+2} = a u_{k+1} + b u_k."""
    rows = [[(j == k + 2) - a * (j == k + 1) - b * (j == k) for j in range(N)] for k in range(N - 2)]
    return c31_null(rows, N)


def c31_lin(s, names):
    """'2u-v+w' or 'P_1+2P_3' or '0' -> the integer coefficients on the names."""
    s = s.replace(' ', '')
    coefs = dict.fromkeys(names, 0)
    if s == '0':
        return [0] * len(names)
    pos = 0
    for m in c31_re.finditer(r'([+-]?)(\d*)([A-Za-z](?:_\d)?)', s):
        if m.start() != pos:
            raise ValueError('cannot read ' + s)
        pos = m.end()
        coefs[m.group(3)] += (-1 if m.group(1) == '-' else 1) * int(m.group(2) or 1)
    if pos != len(s) or not s:
        raise ValueError('cannot read ' + s)
    return [coefs[k] for k in names]


def c31_relation(eqn, names, vecs):
    """True when 'lhs=rhs' is a non-trivial linear relation between the vectors named names."""
    lhs, rhs = eqn.split('=')
    c = [p - q for p, q in zip(c31_lin(lhs, names), c31_lin(rhs, names))]
    comb = [sum(ci * v[k] for ci, v in zip(c, vecs)) for k in range(len(vecs[0]))]
    return any(c) and not any(comb)


def c31_eqs(ans, names, vecs):
    """Every relation '$...=...$' displayed in an answer must hold."""
    return [c31_relation(g, names, vecs) for g in c31_re.findall(r'\$(.*?)\$', ans) if '=' in g]


def c31_ech(V):
    """Some order of the vectors and of the coordinates makes the family triangular with non-zero pivots."""
    from itertools import permutations
    k = len(V)
    return any(all(V[pv[i]][pc[i]] != 0 and not any(V[pv[i]][pc[j]] for j in range(i)) for i in range(k))
               for pv in permutations(range(k)) for pc in permutations(range(len(V[0])), k))


def c31_why(ans, names, vecs):
    """The worded reasons of an answer (not collinear, echelon, distinct degrees, ...) must be true of the data.
    For polynomials, vecs are the lists of coefficients, constant term first."""
    V, out = dict(zip(names, vecs)), []
    rk = lambda L: c31_M(L).rank()
    deg = lambda p: max(i for i, c in enumerate(p) if c)
    for m in c31_re.finditer(r'\$(\w+)\$(?:,| et) \$(\w+)\$ ne sont pas colinéaires', ans):
        out.append(rk([V[m.group(1)], V[m.group(2)]]) == 2)
    for m in c31_re.finditer(r'\$\(([^()$]*)\)\$ est échelonnée', ans):
        out.append(c31_ech([V[k] for k in m.group(1).split(',')]))
    if 'la famille est échelonnée' in ans:
        out.append(c31_ech(vecs))
    if 'vecteurs sont colinéaires' in ans:
        out.append(rk(vecs) == 1)
    m = c31_re.search(r'\$(\d)\$ vecteurs dans \$\\R\^(\d)\$, qui est de dimension \$(\d)\$', ans)
    if m:
        out.append([int(g) for g in m.groups()] == [len(vecs), len(vecs[0]), len(vecs[0])] and len(vecs) > len(vecs[0]))
    m = c31_re.search(r'\$(\w)\$ n’est pas combinaison linéaire des deux \(les (\w+) et (\w+) coordonnées imposeraient '
                      r'la combinaison \$(.*?)\$, ce que contredit la (\w+)\)', ans)
    if m:   # the two coordinates force the displayed combination (2x2 system with a unique solution), the third one refutes it
        i, j, k = [['première', 'deuxième', 'troisième'].index(m.group(g)) for g in (2, 3, 5)]
        c, w = c31_lin(m.group(4), names), V[m.group(1)]
        comb = [sum(ci * v[t] for ci, v in zip(c, vecs)) for t in range(3)]
        p, q = [v for nm, v in V.items() if nm != m.group(1)]
        out.append(c[names.index(m.group(1))] == 0 and sorted([i, j, k]) == [0, 1, 2] and p[i] * q[j] != p[j] * q[i]
                   and comb[i] == w[i] and comb[j] == w[j] and comb[k] != w[k])
    if 'degrés sont deux à deux distincts' in ans:
        out.append(len({deg(p) for p in vecs}) == len(vecs))
    if 'degrés $0$, $1$ et $2$' in ans:
        out.append({deg(p) for p in vecs} == {0, 1, 2})
    m = c31_re.search(r'\$P_2-P_1\$ et \$P_3-P_1\$ (sont|ne sont pas) colinéaires', ans)
    if m:   # the argument: P_1 has degree 2, the two differences are non-zero of degree at most 1
        d = [[x - y for x, y in zip(p, vecs[0])] for p in vecs[1:3]]
        out.append(deg(vecs[0]) == 2 and all(any(r) and not r[2] for r in d) and (rk(d) < 2) == (m.group(1) == 'sont'))
    return out


def c31_rels(ans, names, vecs):
    """The justification of a rank: displayed relations and worded reasons, at least one of them."""
    return (c31_eqs(ans, names, vecs) + c31_why(ans, names, vecs)) or [False]


def c31_free(ans, names, vecs, need):
    """An answer 'libre : reason' or 'liée : $relation$' (or the count of vectors): the word is right, the required
    number of relations is displayed, each relation holds and each worded reason is true."""
    free = c31_M(vecs).rank() == len(vecs)
    ans = ans.strip()
    rels, why = c31_eqs(ans, names, vecs), c31_why(ans, names, vecs)
    return [ans.startswith('libre') == free, ans.startswith('liée') == (not free), len(rels) >= need, len(rels) + len(why) > 0] + rels + why


def c31_dep(M, t):
    """Values of t for which the rows of M are linearly dependent: common zeros of the maximal minors."""
    from itertools import combinations
    sols = None
    for cols in combinations(range(M.cols), M.rows):
        d = M[:, list(cols)].det().expand()
        if d == 0:
            continue
        s = set(c31_solve(d, t))
        sols = s if sols is None else sols & s
    if sols is None:
        raise ValueError('always dependent')
    return sorted(sols)
