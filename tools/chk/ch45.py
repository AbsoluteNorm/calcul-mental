# Helpers for the checks of chapter 45 (Inégalités et théorèmes limites). The discrete laws of ch41.py and the
# normal integration of ch44.py are reused. A bound is checked two ways when a law is named: it is recomputed
# from the moments obtained by summing the law, and the true probability (also summed) must not exceed it.
# For "E and V given" statements, the bound is compared with the probability of an extremal law built here,
# for which the inequality is an equality.
import os
import re
import numpy as np
import mpmath as mp
from sympy import Rational, N, sympify, sqrt, exp, factorial


def _load(name):
    ns = {'__file__': os.path.join(os.path.dirname(__file__), name)}
    exec(compile(open(ns['__file__'], encoding='utf8').read(), ns['__file__'], 'exec'), ns)
    return ns


_m41, _m44 = _load('ch41.py'), _load('ch44.py')
c45_E, c45_V, c45_P, c45_pmf, c45_support = _m41['c41_E'], _m41['c41_V'], _m41['c41_P'], _m41['c41_pmf'], _m41['c41_support']
c45_phi, c45_PN = _m44['c44_phi'], _m44['c44_PN']


def _first(ans):
    return re.match(r'\$([^$]*)\$', ans).group(1).strip()


def c45_approx(ans, tex):
    r"""The expression written after the last \approx of the first formula."""
    return tex(_first(ans).split(r'\approx')[-1])


def c45_markov_ext(m, a):
    """P(X >= a) for the law on {0, a} of mean m: Markov's inequality is an equality for it."""
    m, a = sympify(m), sympify(a)
    law = {0: 1 - m / a, a: m / a}
    assert all(p >= 0 for p in law.values()) and sum(k * p for k, p in law.items()) == m
    return sum(p for k, p in law.items() if k >= a)


def c45_bt_ext(m, v, eps):
    """P(|X - m| >= eps) for the law on {m - eps, m, m + eps} of mean m and variance v: equality in
    Bienaymé-Tchebychev."""
    m, v, eps = sympify(m), sympify(v), sympify(eps)
    law = {m - eps: v / (2 * eps ** 2), m: 1 - v / eps ** 2, m + eps: v / (2 * eps ** 2)}
    assert all(p >= 0 for p in law.values()) and sum(law.values()) == 1
    assert sum(k * p for k, p in law.items()) == m and sum((k - m) ** 2 * p for k, p in law.items()) == v
    return sum(p for k, p in law.items() if abs(k - m) >= eps)


def c45_m2_ext(m2, a, power=2):
    """P(|X| >= a) for the symmetric law on {-a, 0, a} with E(|X|^power) = m2: equality in Markov applied to
    |X|^power."""
    m2, a = sympify(m2), sympify(a)
    q = m2 / a ** power
    law = {-a: q / 2, 0: 1 - q, a: q / 2}
    assert all(p >= 0 for p in law.values()) and sum(abs(k) ** power * p for k, p in law.items()) == m2
    return sum(p for k, p in law.items() if abs(k) >= a)


def c45_freq_worst(n, eps):
    """The largest Bienaymé-Tchebychev bound p(1-p)/(n eps^2) over p in [0, 1] (grid of hundredths)."""
    return max(Rational(k, 100) * (1 - Rational(k, 100)) for k in range(101)) / (n * sympify(eps) ** 2)


def c45_lgn(law, a, le=True, n=4096):
    """P(mean of n independent copies <= a) (or >= a), by an exact convolution carried out with an FFT."""
    f = c45_pmf(*law)
    sup = list(c45_support(*law))[:150]
    lo = sup[0]
    w = np.array([float(N(f(k), 20)) for k in range(lo, sup[-1] + 1)])
    w = w / w.sum()
    L = 1
    while L < n * len(w):
        L *= 2
    law_n = np.fft.irfft(np.fft.rfft(w, L) ** n, L)            # law of the sum, shifted by n·lo
    cut = float(N(sympify(a) * n - n * lo))
    idx = np.arange(L)
    return float(law_n[idx <= cut + 1e-9].sum() if le else law_n[idx >= cut - 1e-9].sum())


def c45_binlim(lam, k, n=10 ** 9):
    """P(X = k) for X of law B(n, lam/n) with a very large n."""
    with mp.workdps(40):
        lam = mp.mpf(str(N(sympify(lam), 40)))
        p = lam / n
        return sympify(mp.nstr(mp.binomial(n, k) * p ** k * (1 - p) ** (n - k), 30))


def c45_pois(lam, k):
    """P(X = k) for a Poisson law, from its definition."""
    lam = sympify(lam)
    return exp(-lam) * lam ** k / factorial(k)


def c45_params(ans, tex, kind):
    r"""Parameters of the first law \mathcal{kind}(...) written in the first formula of the answer."""
    m = re.search(r'\\mathcal\{' + kind + r'\}\((.*)\)', _first(ans))
    if not m:
        raise ValueError('no law ' + kind)
    out, depth, cur = [], 0, ''
    for ch in m.group(1):
        if ch == '{':
            depth += 1
        if ch == '}':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    return [tex(p) for p in out + [cur]]
