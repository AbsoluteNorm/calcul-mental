# Helpers for the checks of chapter 46 (Estimation). Nothing comes from a formulaire: the moments of a law are
# obtained by summing or integrating it (helpers of chapters 41, 43 and 44), the expectation and the variance of
# an estimator by expanding it on a small sample and using independence, and the level of a confidence
# interval by integrating the normal density numerically.
# A law is a tuple: ('Ber', p), ('B', N, p), ('G', p), ('P', lam), ('U', a, b) on integers, ('Uc', a, b) on a
# segment, ('E', lam), ('N', m, v), ('gam', nu), and ('two', m, s): the values m - s and m + s with probability
# 1/2 each (expectation m, standard deviation s).
import os
import re
from functools import lru_cache
from math import prod
from sympy import Rational, Symbol, symbols, expand, Poly, sympify, limit, oo, N, diff


def _load(name):
    ns = {'__file__': os.path.join(os.path.dirname(__file__), name)}
    exec(compile(open(ns['__file__'], encoding='utf8').read(), ns['__file__'], 'exec'), ns)
    return ns


_m41, _m43, _m44, _m45 = _load('ch41.py'), _load('ch43.py'), _load('ch44.py'), _load('ch45.py')
c46_freq_worst = _m45['c45_freq_worst']
_n, _W = Symbol('n'), Symbol('W')
# values given to the parameters when an answer written with letters is compared with a computation
PTS = {'p': [Rational(3, 10), Rational(3, 5)], 'lambda': [Rational(3, 2), 2], 'theta': [3, Rational(5, 2)],
       'm': [Rational(7, 5), -2], 'nu': [2, 3]}
ALL = {'theta': Rational(5, 2), 'lambda': Rational(3, 2), 'sigma': 2, 'p': Rational(3, 10), 'm': Rational(7, 5)}


@lru_cache(maxsize=None)
def _mom(law, k):
    kind = law[0]
    if kind in ('Ber', 'B', 'G', 'P', 'U'):
        return _m41['c41_E'](law, lambda u: u ** k)
    if kind == 'Uc':
        return _m43['c43_E'](('U', law[1], law[2]), lambda u: u ** k)
    if kind == 'E':
        return _m43['c43_E'](('E', law[1]), lambda u: u ** k)
    if kind == 'N':
        return _m44['c44_EN'](law[1], law[2], lambda u: u ** k)
    if kind == 'gam':
        return _m44['c44_Eg'](law[1], lambda u: u ** k)
    if kind == 'two':
        return ((law[1] - law[2]) ** k + (law[1] + law[2]) ** k) / 2
    raise ValueError(kind)


def c46_mom(law, k=1):
    """E(X^k), by summing or integrating the law."""
    return _mom(tuple(p if isinstance(p, str) else sympify(p) for p in law), k)


def c46_var(law):
    return c46_mom(law, 2) - c46_mom(law, 1) ** 2


def c46_ET(law, T, n):
    """E(T(X_1, ..., X_n)) for a polynomial T of an n-sample of the law: T is expanded and the expectation of
    each monomial is the product of the moments of its factors (independence)."""
    X = symbols(f'X1:{n + 1}')
    P = Poly(expand(sympify(T(list(X)))), *X)
    return sum(c * prod(c46_mom(law, k) for k in mon if k) for mon, c in P.terms())


def c46_VT(law, T, n):
    return c46_ET(law, lambda X: T(X) ** 2, n) - c46_ET(law, T, n) ** 2


def _formulas(ans):
    return [f.strip() for f in re.findall(r'\$(.*?)\$', ans, re.S)]


def _expr(s, tex):
    """A formula of an answer -> sympy: the empirical mean becomes W and an estimator T_n, M_n... its letter."""
    s = s.split('=')[-1].replace(r'\overline{X}_n', ' W ')
    s = re.sub(r'([A-Z])_n(?![A-Za-z])', r' \1 ', s)
    return tex(s)


def _at(e, vals):
    e = sympify(e)
    return e.subs({s: vals[s.name] for s in e.free_symbols if s.name in vals})


def _same(u, v):
    return abs(complex(N(sympify(u) - sympify(v), 30))) < 1e-12


def c46_bias(ans, tex, par, law, T, g):
    """"$E(T_n)=...$ : $T_n$ est sans biais" or "n'est pas sans biais". The expectation written is compared
    with the one computed on samples of size 3 and 5, and the verdict with E(T_n) = g(parameter)."""
    e = _expr(_formulas(ans)[0], tex)
    said = 'sans biais' in ans and 'pas sans biais' not in ans
    unbiased = True
    for v in PTS[par]:
        for n in (3, 5):
            want = c46_ET(law(v), T, n)
            if not _same(_at(e, {par: v, 'n': n}), want):
                return False
            unbiased = unbiased and _same(want, g(v))
    return said == unbiased


def c46_fix(ans, tex, name, ET, target):
    """The corrected estimator U, an affine function of the estimator `name` whose expectation ET is given in
    the statement: by linearity E(U) is U taken at ET, and it must be the target. ET and target are written
    with n, theta, lam, sigma, p, m."""
    U, T = _expr(_formulas(ans)[0], tex), Symbol(name)
    if diff(U, T, 2) != 0 or diff(U, T) == 0:
        return False
    for n in (4, 7):
        loc = dict(ALL, n=n, lam=ALL['lambda'])
        et, tg = sympify(ET, locals=loc), sympify(target, locals=loc)
        if not _same(_at(U, dict(ALL, n=n, **{name: et})), tg):
            return False
    return True


def c46_plug(ans, tex, law, g, pts):
    """The estimator f(mean) of the first formula: f taken at E(X) must give the estimated quantity g."""
    f = _expr(_formulas(ans)[0], tex)
    return f.free_symbols <= {_W} and all(_same(f.subs(_W, c46_mom(law(v))), g(v)) for v in pts)


def c46_var_of(ans, tex, i, par, law, T):
    """The variance written by formula i of the answer, compared with V(T) computed on samples of size 4
    and 6; with par = 'sigma' the law is given by its standard deviation."""
    e = _expr(_formulas(ans)[i], tex)
    pts = [2, Rational(3, 2)] if par == 'sigma' else PTS[par]
    return all(_same(_at(e, {par: v, 'n': n}), c46_VT(law(v), T, n)) for v in pts for n in (4, 6))


def c46_smaller(ans, law, T, U, n=4):
    """"... : $T$ a la plus petite variance": the estimator named last has the smaller variance."""
    name = _formulas(ans)[-1]
    vt, vu = c46_VT(law, T, n), c46_VT(law, U, n)
    return (name == 'T' and vt < vu) or (name == 'U' and vu < vt)


def _lim(e):
    return limit(sympify(e), _n, oo)


def c46_conv(ans, tex, E, V):
    """E(T_n) and V(T_n) are given in the statement (written with n and theta): "Oui : $\\lim E(T_n)=...$ et
    $\\lim V(T_n)=...$". The two limits are recomputed, and Oui means that they are theta and 0."""
    th = Symbol('theta', positive=True)
    loc = {'n': _n, 'theta': th}
    le, lv = _lim(sympify(E, locals=loc)), _lim(sympify(V, locals=loc))
    f = _formulas(ans)
    if not (_same(_at(_expr(f[0], tex), ALL), le.subs(th, ALL['theta'])) and _same(_at(_expr(f[1], tex), ALL), lv.subs(th, ALL['theta']))):
        return False
    return ans.startswith('Oui') == (le == th and lv == 0) and ans.startswith(('Oui', 'Non'))


def c46_conv_T(ans, tex, T):
    """T_n is built on a sample of expectation theta and variance sigma^2: "Oui : $E(T_n)=...$ a pour limite
    $...$ et $V(T_n)=...$ a pour limite $...$". E and V are compared with the computation on samples of size
    3 and 5, the limits with those of the expressions written, and Oui means limits theta and 0."""
    f = [_expr(g, tex) for g in _formulas(ans)[:4]]
    for th, sg in ((Rational(7, 5), 2), (-2, Rational(3, 2))):
        for n in (3, 5):
            vals, law = {'theta': th, 'sigma': sg, 'n': n}, ('two', th, sg)
            if not (_same(_at(f[0], vals), c46_ET(law, T, n)) and _same(_at(f[2], vals), c46_VT(law, T, n))):
                return False
    le, lv = _lim(f[0]), _lim(f[2])
    if not (_same(_at(le - f[1], ALL), 0) and _same(_at(lv - f[3], ALL), 0)):
        return False
    return ans.startswith('Oui') == (_same(_at(le, ALL), ALL['theta']) and _same(_at(lv, ALL), 0)) and ans.startswith(('Oui', 'Non'))


def c46_cover(h, var):
    """P(|Y| <= h) for Y of law N(0, var): the level reached by a half-width h."""
    return _m44['c44_PN'](0, var, -sympify(h), sympify(h))


def c46_ivl(ans, tex):
    r"""(centre, half-width) of the interval written last in the first formula: "\left[0{,}371\,;0{,}469\right]"."""
    s = _formulas(ans)[0].split('=')[-1]
    for u in (r'\left', r'\right', r'\,'):
        s = s.replace(u, '')
    m = re.fullmatch(r'\s*\[(.*);(.*)\]\s*', s)
    lo, hi = tex(m.group(1)), tex(m.group(2))
    return (lo + hi) / 2, (hi - lo) / 2


def c46_nmin(n, f, bound):
    """n is the smallest integer with f(n) <= bound, for a decreasing f (a tolerance far below the gaps met
    covers the numerical integrations)."""
    tol = Rational(1, 10 ** 15)
    return n == int(n) and n >= 2 and bool(N(f(n) - bound, 30) <= tol) and bool(N(f(n - 1) - bound, 30) > tol)
