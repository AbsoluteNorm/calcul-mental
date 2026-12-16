# Helpers for the checks of chapter 44 (Lois normales et gamma). The model side never uses the formulaire:
# probabilities and moments of a normal law are obtained by numerical integration of its density (mpmath, 40
# digits), those of a gamma law by exact integration (sympy). The answer side reads what the student would write:
# an expression in Phi, a value after "≈", or a law N(m, v) / gamma(nu).
import re
from functools import lru_cache
import mpmath as mp
from sympy import Float, Symbol, N, exp, gamma, integrate, oo, sympify

DPS = 40
_t = Symbol('t')


def _mp(v):
    if v == oo:
        return mp.inf
    if v == -oo:
        return -mp.inf
    return mp.mpf(str(N(sympify(v), DPS)))


def _f(v):
    return Float(mp.nstr(v, DPS), DPS)


def _first(ans):
    return re.match(r'\$([^$]*)\$', ans).group(1).strip()


def c44_PN(mu, var, lo, hi):
    """P(lo < X <= hi) for X of law N(mu, var): the density is integrated numerically."""
    with mp.workdps(DPS):
        m, s, a, b = _mp(mu), mp.sqrt(_mp(var)), _mp(lo), _mp(hi)
        pdf = lambda u: mp.exp(-(u - m) ** 2 / (2 * s * s)) / (s * mp.sqrt(2 * mp.pi))
        cuts = sorted({a, b, *[m + k * s for k in (-12, -6, -3, -1, 0, 1, 3, 6, 12) if a < m + k * s < b]})
        return _f(mp.quad(pdf, cuts))


@lru_cache(maxsize=None)
def _moments(mu, var):
    """(E(X), E(X^2)) of N(mu, var), by numerical integration."""
    return c44_EN(mu, var, lambda u: u), c44_EN(mu, var, lambda u: u * u)


def c44_EN(mu, var, g):
    """E(g(X)) for X of law N(mu, var): g times the density, integrated numerically."""
    with mp.workdps(DPS):
        m, s = _mp(mu), mp.sqrt(_mp(var))
        pdf = lambda u: mp.exp(-(u - m) ** 2 / (2 * s * s)) / (s * mp.sqrt(2 * mp.pi))
        return _f(mp.quad(lambda u: g(u) * pdf(u), [m + k * s for k in (-40, -12, -6, -3, -1, 0, 1, 3, 6, 12, 40)]))


def c44_comb(terms, const=0):
    """(mean, variance) of const + sum of c·X over independent normal variables; terms = [(c, mu, var), ...].
    The moments of each variable come from the integration of its density."""
    mean, var = sympify(const), 0
    for c, mu, v in terms:
        e1, e2 = _moments(sympify(mu), sympify(v))
        mean += c * e1
        var += c * c * (e2 - e1 ** 2)
    return mean, var


def c44_phi(ans, tex, positive=True):
    """Value of the last member of the first formula of the answer, an expression in Phi."""
    expr = _first(ans).split('=')[-1].replace(r'\left', '').replace(r'\right', '')
    vals, out, i, names = {}, '', 0, iter('uvw')
    while True:
        j = expr.find(r'\Phi(', i)
        if j < 0:
            out += expr[i:]
            break
        out += expr[i:j]
        k, depth = j + 5, 1
        while depth:
            depth += {'(': 1, ')': -1}.get(expr[k], 0)
            k += 1
        arg = tex(expr[j + 5:k - 1])
        if positive and N(arg) < 0:
            raise ValueError('Phi at a negative point in the final expression')
        name = next(names)
        with mp.workdps(DPS):
            vals[Symbol(name)] = _f(mp.ncdf(_mp(arg)))
        out += ' ' + name + ' '
        i = k
    return tex(out).subs(vals)


def c44_approx(ans, tex):
    r"""The number written after the last \approx of the first formula."""
    return tex(_first(ans).split(r'\approx')[-1])


def _split(s):
    """Split at the commas that are not inside braces."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch == '{':
            depth += 1
        if ch == '}':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    return out + [cur]


def c44_readN(ans, tex):
    r"""(m, v) of the normal law announced by the first formula: "Y\suit\mathcal{N}(5,16)"."""
    m = re.fullmatch(r'.*?\\suit\\mathcal\{N\}\((.*)\)', _first(ans))
    if not m:
        raise ValueError('no normal law in ' + _first(ans))
    a, b = _split(m.group(1).replace(r'\left', '').replace(r'\right', ''))
    return tex(a), tex(b)


def c44_sameN(ans, tex, terms, const=0):
    """The normal law of the answer has the mean and the variance of const + sum c·X (independent normals)."""
    m, v = c44_readN(ans, tex)
    mean, var = c44_comb(terms, const)
    return [m - mean, v - var]


def c44_readG(ans, tex):
    r"""nu of the gamma law announced by the first formula: "S\suit\gamma(5)"."""
    m = re.fullmatch(r'.*?\\suit\\gamma\((.*)\)', _first(ans))
    if not m:
        raise ValueError('no gamma law in ' + _first(ans))
    return tex(m.group(1))


def c44_Eg(nu, g=lambda u: u):
    """E(g(X)) for X of law gamma(nu), density t^(nu-1) e^(-t) / Gamma(nu) on R+."""
    nu = sympify(nu)
    return integrate(g(_t) * _t ** (nu - 1) * exp(-_t), (_t, 0, oo)) / integrate(_t ** (nu - 1) * exp(-_t), (_t, 0, oo))


def c44_densG(nu, f):
    """f (an expression in t) is the density of gamma(nu): compared at a few points, and of integral 1."""
    nu = sympify(nu)
    ref = _t ** (nu - 1) * exp(-_t) / integrate(_t ** (nu - 1) * exp(-_t), (_t, 0, oo))
    pts = [sympify(p) / 4 for p in (1, 3, 5, 9, 17)]
    return all(abs(complex(N((f - ref).subs(_t, p), 30))) < 1e-12 for p in pts)
