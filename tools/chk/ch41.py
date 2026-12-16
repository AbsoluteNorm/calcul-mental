# Helpers for the checks of chapter 41 (Lois discrètes usuelles): the laws are written here from their
# definition, and every probability or moment is obtained by summing the law, never from the formulaire.
# A law is a tuple: ('U', a, b), ('Ber', p), ('B', n, p), ('G', p) on N*, ('P', lam).
import re as c41_re
from itertools import product as c41_product
from sympy import (Rational as c41_Q, binomial as c41_binom, exp as c41_exp, factorial as c41_fact, simplify as c41_simplify,
                   sympify as c41_S, N as c41_N, nsimplify as c41_ns)


def c41_pmf(kind, *par):
    """k -> P(X = k), zero outside the support."""
    def f(k):
        if kind == 'U':
            a, b = par
            return c41_Q(1, b - a + 1) if a <= k <= b else 0
        if kind == 'Ber':
            return {0: 1 - par[0], 1: par[0]}.get(k, 0)
        if kind == 'B':
            n, p = par
            return c41_binom(n, k) * p ** k * (1 - p) ** (n - k) if 0 <= k <= n else 0
        if kind == 'G':
            return par[0] * (1 - par[0]) ** (k - 1) if k >= 1 else 0
        if kind == 'P':
            return c41_exp(-par[0]) * par[0] ** k / c41_fact(k) if k >= 0 else 0
        raise ValueError(kind)
    return f


def c41_support(kind, *par):
    """The values of the law; an infinite support is cut where the neglected mass is far below the tolerance."""
    if kind == 'U':
        return range(par[0], par[1] + 1)
    if kind == 'Ber':
        return range(2)
    if kind == 'B':
        return range(par[0] + 1)
    if kind == 'G':
        return range(1, 700)
    return range(0, 90)


def c41_E(law, g=lambda k: k):
    f = c41_pmf(*law)
    return sum(g(k) * f(k) for k in c41_support(*law))


def c41_V(law):
    m = c41_E(law)
    return c41_E(law, lambda k: (k - m) ** 2)


def c41_P(law, ev):
    f = c41_pmf(*law)
    return sum(f(k) for k in c41_support(*law) if ev(k))


def c41_split(s):
    """Split at the commas that are not inside braces or brackets."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '{[':
            depth += 1
        if ch in '}]':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    return out + [cur]


def c41_read(ans, tex, name=None):
    """The law announced in the first formula of an answer: "$X\\suit\\mathcal{B}(5,\\frac{1}{6})$ ..." -> ('B', 5, 1/6)."""
    body = c41_re.match(r'\$(.*?)\$', ans, c41_re.S).group(1)
    m = c41_re.fullmatch(r'(.*?)\\suit\\mathcal\{([UBGP])\}\((.*)\)', body, c41_re.S)
    assert m, 'no law in the answer'
    if name is not None:
        assert m.group(1).replace(' ', '') == name.replace(' ', ''), 'law of another variable'
    kind, inner = m.group(2), m.group(3)
    if kind == 'U':
        a, b = c41_re.fullmatch(r'\\llbracket\s*(-?\d+),(-?\d+)\\rrbracket', inner).groups()
        return ('U', int(a), int(b))
    par = [c41_ns(tex(p), rational=True) for p in c41_split(inner)]
    if kind == 'B':
        return ('Ber', par[0]) if len(par) == 1 else ('B', int(par[0]), par[1])
    assert len(par) == 1
    return (kind, par[0])


def c41_same(ans, tex, model, name=None):
    """The announced law gives every value of the model (a dict value -> probability) its probability."""
    law = c41_read(ans, tex, name)
    f = c41_pmf(*law)
    if law[0] in ('Ber', 'B'):
        assert 0 < law[-1] < 1
    if law[0] == 'G':
        assert 0 < law[1] < 1
    if law[0] == 'P':
        assert law[1] > 0
    ok = all(abs(c41_N(f(k) - p, 30)) < 1e-15 for k, p in model.items())
    if c41_simplify(sum(model.values()) - 1) == 0:      # a complete model: the supports must agree too
        ok = ok and all(f(k) == 0 for k in range(min(model) - 3, max(model) + 4) if k not in model)
    return ok


def c41_count(n, p):
    """Law of the number of successes in n independent trials of success probability p, by listing the 2^n outcomes."""
    law = {}
    for u in c41_product((0, 1), repeat=n):
        w = 1
        for s in u:
            w *= p if s else 1 - p
        law[sum(u)] = law.get(sum(u), 0) + w
    return law


def c41_rank(p, K=7):
    """P(first success at rank k) for k <= K, by listing the outcomes of the first K trials."""
    law = {k: 0 for k in range(1, K + 1)}
    for u in c41_product((0, 1), repeat=K):
        if 1 in u:
            w = 1
            for s in u:
                w *= p if s else 1 - p
            law[u.index(1) + 1] += w
    return law


def c41_map(law, g):
    """Law of g(X) (finite laws)."""
    f, out = c41_pmf(*law), {}
    for k in c41_support(*law):
        out[g(k)] = out.get(g(k), 0) + f(k)
    return out


def c41_conv(*laws, cut=9, g=None):
    """Law of the sum (or of g(x1, x2, ...)) of independent variables; values above `cut` are dropped when a support is infinite."""
    fs = [c41_pmf(*l) for l in laws]
    sups = [[k for k in c41_support(*l) if k <= cut] for l in laws]
    infinite = any(l[0] in ('G', 'P') for l in laws)
    out = {}
    for u in c41_product(*sups):
        v = g(*u) if g else sum(u)
        if infinite and v > cut:
            continue
        w = 1
        for f, k in zip(fs, u):
            w *= f(k)
        out[v] = c41_simplify(out.get(v, 0) + w)
    return out


def c41_mode(ans, law):
    """The values k announced ("$k=2$ et $k=3$") are exactly the most probable values of the law."""
    found = sorted(int(v) for v in c41_re.findall(r'k=(\d+)', ans))
    f = c41_pmf(*law)
    sup = [k for k in c41_support(*law) if k <= 60]
    vals = {k: c41_N(f(k), 40) for k in sup}
    best = max(vals.values())
    return found == sorted(k for k in sup if abs(vals[k] - best) < 1e-25)
