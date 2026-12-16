# Helpers for the checks of chapter 43 (Variables à densité): the uniform and exponential laws are written here
# from their density, and every probability or moment is obtained by integrating it, never from the formulaire.
# A law is a tuple: ('U', a, b) on the segment [a, b], ('E', lam) on R+.
import re
from functools import lru_cache
from sympy import Rational, Symbol, exp, integrate, oo, sympify, N

_x, _t = Symbol('x'), Symbol('c43t')
GRID = [Rational(k, 8) for k in (-40, -17, -6, -1, 1, 2, 3, 5, 7, 8, 11, 14, 19, 27, 36, 50, 75)]


def c43_dens(kind, *par):
    """(density as an expression in x, lower end, upper end)."""
    if kind == 'U':
        a, b = par
        return 1 / sympify(b - a), sympify(a), sympify(b)
    if kind == 'E':
        return par[0] * exp(-par[0] * _x), sympify(0), oo
    raise ValueError(kind)


@lru_cache(maxsize=None)
def _primitive(law):
    f, lo, hi = c43_dens(*law)
    return integrate(f, (_x, lo, _t)), lo, hi


def c43_F(law, y):
    """P(X <= y), by integrating the density up to y."""
    law = tuple(sympify(p) if not isinstance(p, str) else p for p in law)
    G, lo, hi = _primitive(law)
    if y == oo:
        return 1
    y = sympify(y)
    if N(y) <= N(lo):
        return 0
    if hi != oo and N(y) >= N(hi):
        return 1
    return G.subs(_t, y)


def c43_P(law, lo, hi):
    """P(lo < X <= hi); the ends may be -oo and oo."""
    return c43_F(law, hi) - (0 if lo == -oo else c43_F(law, lo))


def c43_E(law, g=lambda x: x):
    f, lo, hi = c43_dens(*law)
    return integrate(g(_x) * f, (_x, lo, hi))


def c43_V(law):
    m = c43_E(law)
    return c43_E(law, lambda x: (x - m) ** 2)


def c43_cdf(f, lo, hi):
    """The distribution function y -> P(X <= y) of the density f (expression in x) carried by [lo, hi]."""
    G = integrate(f, (_x, lo, _t))

    def F(y):
        if N(y) <= N(lo):
            return 0
        if hi != oo and N(y) >= N(hi):
            return 1
        return G.subs(_t, y)
    return F


def c43_clip(F, lo, hi):
    """A distribution function given by its expression F (in x) on [lo, hi], completed by 0 and 1."""
    def G(y):
        if N(y) <= N(lo):
            return 0
        if hi != oo and N(y) >= N(hi):
            return 1
        return F.subs(_x, y)
    return G


def c43_read(ans, tex):
    r"""The law announced by the first formula of the answer: "Y\suit\mathcal{E}(6)" -> ('E', 6)."""
    body = re.match(r'\$([^$]*)\$', ans).group(1).strip()
    m = re.fullmatch(r'[A-Za-z]\\suit\\mathcal\{([UE])\}\((.*)\)', body)
    if not m:
        raise ValueError('no law in ' + body)
    if m.group(1) == 'E':
        return ('E', tex(m.group(2)))
    a, b = m.group(2).strip()[1:-1].split(',')
    return ('U', tex(a), tex(b))


def c43_same(ans, tex, cdf):
    """The law read in the answer has the distribution function cdf (compared on a grid of points)."""
    law = c43_read(ans, tex)
    return all(abs(complex(N(c43_F(law, y) - cdf(y), 30))) < 1e-12 for y in GRID)


def c43_sym(ask, given, p):
    """A variable with an even density (uniform on [-L, L]) for which the given probability about a = 1 is p;
    returns the asked probability. given/ask: 'gt' P(X>a), 'le' P(X<=a), 'abs' P(|X|<=a), 'absgt' P(|X|>a),
    'lem' P(X<=-a)."""
    p = sympify(p)
    L = {'gt': lambda: 1 / (1 - 2 * p), 'le': lambda: 1 / (2 * p - 1), 'abs': lambda: 1 / p, 'absgt': lambda: 1 / (1 - p),
         'lem': lambda: 1 / (1 - 2 * p)}[given]()
    assert L > 1
    law = ('U', -L, L)
    return {'gt': lambda: c43_P(law, 1, oo), 'le': lambda: c43_F(law, 1), 'abs': lambda: c43_P(law, -1, 1),
            'absgt': lambda: 1 - c43_P(law, -1, 1), 'lem': lambda: c43_F(law, -1)}[ask]()
