# Helpers for the checks of chapter 40 (Espérance, variance, covariance): every moment is computed from its
# definition on a small explicit law having the data of the statement (two-point laws, a four-point pair
# with a prescribed covariance, the law of a sum of n independent copies, uniform universes).
from sympy import Rational, sqrt, simplify, binomial


def c40_E(law, g=lambda x: x):
    """Expectation of g(X) for a law [(value, probability), ...]."""
    assert sum(p for _, p in law) == 1 and all(p > 0 for _, p in law)
    return simplify(sum(g(x) * p for x, p in law))


def c40_V(law, g=lambda x: x):
    """Variance of g(X) from the definition E((g(X) - m)^2)."""
    m = c40_E(law, g)
    return simplify(c40_E(law, lambda x: (g(x) - m) ** 2))


def c40_two(m, v):
    """A law of mean m and variance v: m - sqrt(v) and m + sqrt(v), probability 1/2 each."""
    assert v > 0
    s = sqrt(v)
    return [(m - s, Rational(1, 2)), (m + s, Rational(1, 2))]


def c40_ind(LX, LY):
    """Joint law of two independent variables of laws LX and LY: values are couples (x, y)."""
    return [((x, y), p * q) for x, p in LX for y, q in LY]


def c40_pair(mx, my, vx, vy, c):
    """A couple (X, Y) with the given means, variances and covariance (which must satisfy c^2 <= vx vy)."""
    c = Rational(c)
    assert vx > 0 and vy > 0 and c * c <= vx * vy
    sx, r = sqrt(vx), sqrt(vy - c * c / vx)
    return [((mx + sx * u, my + c / sx * u + r * w), Rational(1, 4)) for u in (-1, 1) for w in (-1, 1)]


def c40_cov(law, f, g):
    """Cov(f(X,Y), g(X,Y)) from the definition, on a joint law of couples."""
    E = lambda h: c40_E(law, lambda z: h(*z))
    mf, mg = E(f), E(g)
    return simplify(E(lambda x, y: (f(x, y) - mf) * (g(x, y) - mg)))


def c40_sn(m, v, n):
    """Law of the sum of n independent copies of the two-point law of mean m and variance v."""
    s = sqrt(v)
    return [(n * m + s * (2 * k - n), Rational(binomial(n, k), 2 ** n)) for k in range(n + 1)]


def c40_mean(universe, f):
    """Mean of f over a finite universe of equally likely outcomes."""
    universe = list(universe)
    return Rational(sum(f(u) for u in universe), len(universe))


def c40_rho(law, f, g):
    """Coefficient de corrélation linéaire of f(X,Y) and g(X,Y) from the definition."""
    return simplify(c40_cov(law, f, g) / sqrt(c40_cov(law, f, f) * c40_cov(law, g, g)))
