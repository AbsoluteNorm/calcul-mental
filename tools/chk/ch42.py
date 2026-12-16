# Helpers for the checks of chapter 42 (Couples et sommes de variables discrètes). A joint law is a list
# [((x, y), probability), ...]; a usual law is a tuple as in ch41.py, whose definitions are reused here.
# Everything is computed by listing couples of values, or by summing a law (infinite supports are cut where
# the neglected mass is far below the tolerance).
import os as c42_os
import re as c42_re
from itertools import product as c42_product
from sympy import Rational as c42_Q, N as c42_N, simplify as c42_simplify, exp as c42_exp

c42_m41 = {'__file__': c42_os.path.join(c42_os.path.dirname(__file__), 'ch41.py')}
exec(compile(open(c42_m41['__file__'], encoding='utf8').read(), c42_m41['__file__'], 'exec'), c42_m41)
c42_pmf, c42_support, c42_read = c42_m41['c41_pmf'], c42_m41['c41_support'], c42_m41['c41_read']


def c42_P(J, ev):
    assert c42_simplify(sum(p for _, p in J) - 1) == 0 and all(p >= 0 for _, p in J)
    return sum(p for (x, y), p in J if ev(x, y))


def c42_E(J, g):
    assert c42_simplify(sum(p for _, p in J) - 1) == 0
    return sum(g(x, y) * p for (x, y), p in J)


def c42_cov(J):
    ex, ey = c42_E(J, lambda x, y: x), c42_E(J, lambda x, y: y)
    return c42_E(J, lambda x, y: (x - ex) * (y - ey))


def c42_indep(ans, J):
    """The answer starts with oui or non, in agreement with the table."""
    xs, ys = sorted({x for (x, y), p in J}), sorted({y for (x, y), p in J})
    d = dict(J)
    px = {x: sum(d.get((x, y), 0) for y in ys) for x in xs}
    py = {y: sum(d.get((x, y), 0) for x in xs) for y in ys}
    truth = all(d.get((x, y), 0) == px[x] * py[y] for x in xs for y in ys)
    word = c42_re.match(r'\s*(oui|non)\b', ans)
    return bool(word) and (word.group(1) == 'oui') == truth


def c42_law(law, cut=None):
    """A usual law as a dict value -> probability (cut at `cut` when the support is infinite)."""
    f = c42_pmf(*law)
    return {k: f(k) for k in c42_support(*law) if cut is None or k <= cut}


def c42_ind(*laws, cut=None):
    """Joint law of independent variables with the given usual laws: list of (values, probability)."""
    ds = [c42_law(l, cut) for l in laws]
    out = []
    for u in c42_product(*[sorted(d) for d in ds]):
        w = 1
        for d, k in zip(ds, u):
            w *= d[k]
        out.append((u, w))
    return out


def c42_Pn(J, ev):
    """Probability of an event on a joint law of n-tuples."""
    return sum(p for u, p in J if ev(*u))


def c42_cdf(law, k):
    f = c42_pmf(*law)
    return sum(f(j) for j in c42_support(*law) if j <= k)


def c42_eq(law):
    """P(X = Y) for two independent variables of the same law."""
    f = c42_pmf(*law)
    return sum(f(k) ** 2 for k in c42_support(*law))


def c42_lt(law):
    """P(X < Y) for two independent variables of the same law: sum of P(X = k) P(Y > k)."""
    f = c42_pmf(*law)
    return sum(f(k) * (1 - c42_cdf(law, k)) for k in list(c42_support(*law))[:160])


def c42_gf(law, v):
    """Generating function of a usual law at the point v, as the sum of P(X = k) v^k."""
    f = c42_pmf(*law)
    return sum(f(k) * v ** k for k in c42_support(*law))


C42_PTS = (c42_Q(1, 2), c42_Q(-1, 3), c42_Q(3, 5))


def c42_gfeq(expr, t, law, shift=0):
    """expr (in the symbol t) is the generating function of X + shift, X of the given usual law, at three points."""
    return all(abs(c42_N(expr.subs(t, v) - v ** shift * c42_gf(law, v), 30)) < 1e-15 for v in C42_PTS)


def c42_gfprod(expr, t, laws):
    """expr is the product of the generating functions of the given laws (independent sum), at three points."""
    ok = True
    for v in C42_PTS:
        w = 1
        for law in laws:
            w *= c42_gf(law, v)
        ok = ok and abs(c42_N(expr.subs(t, v) - w, 30)) < 1e-15
    return ok


def c42_gflaw(ans, tex, G):
    """The law announced in the answer has the generating function G (a Python function of t), at three points."""
    law = c42_read(ans, tex, 'X')
    return all(abs(c42_N(G(v) - c42_gf(law, v), 30)) < 1e-15 for v in C42_PTS)


def c42_tails(tails, lo):
    """E(X) for a variable with values lo, lo+1, ... given P(X >= lo+1), P(X >= lo+2), ...: the law is rebuilt by differences."""
    t = [1] + list(tails) + [0]
    assert all(t[i] >= t[i + 1] for i in range(len(t) - 1))
    return sum((lo + i) * (t[i] - t[i + 1]) for i in range(len(t) - 1))


def c42_Emin(law, m=2, sign=1):
    """E(min) (sign=1) or E(max) (sign=-1) of m independent variables of the same law, from the law of the min / max."""
    f = c42_pmf(*law)
    sup = list(c42_support(*law))[:200]
    total, cum = 0, 0
    for k in sup:
        before = cum
        cum += f(k)
        if sign == 1:      # P(min = k) = P(X >= k)^m - P(X > k)^m
            total += k * ((1 - before) ** m - (1 - cum) ** m)
        else:              # P(max = k) = P(X <= k)^m - P(X < k)^m
            total += k * (cum ** m - before ** m)
    return total
