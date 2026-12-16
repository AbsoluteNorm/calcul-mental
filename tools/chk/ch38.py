# Helpers of the checks of chapter 38 (js/parts/ch38.js), loaded by tools/verify_gen.py.
# Every probability is recomputed on an explicit finite universe: outcomes listed one by one, or the
# regions ("atoms") of a diagram found by solving the linear system given by the statement.
import re as c38_re
from itertools import product as c38_product
from math import lcm as c38_lcm
from sympy import Rational as c38_Q, Symbol as c38_Symbol, solve as c38_solve, expand as c38_expand


def c38_rat(v):
    """An exact rational from a parsed answer (a decimal is parsed as a float)."""
    return c38_Q(str(v))


def c38_eq(ans, tex, value=None):
    """Every member of the chain of equalities of the first formula of the answer ("$\\frac{6}{36}=\\frac{1}{6}$")
    equals value (or the last member when no value is given)."""
    m = c38_re.match(r'[^$]*\$(.*?)\$', ans, c38_re.S)
    sides = m.group(1).replace('\\,', '').split('=')
    if any(not s.strip() for s in sides):
        raise ValueError('empty member in the answer')
    vals = [tex(s) for s in sides]
    ref = vals[-1] if value is None else value
    return [v - ref for v in vals]


def c38_prob(universe, pred):
    """Probability of pred on a finite universe of equally likely outcomes, listed one by one."""
    n = k = 0
    for u in universe:
        n += 1
        k += 1 if pred(u) else 0
    return c38_Q(k, n)


def c38_ev(s):
    """An event written in LaTeX with A, B, C, \\overline{...}, \\cap, \\cup and brackets -> truth function of (A, B, C).
    Refuses a formula that would rely on a priority between \\cap and \\cup."""
    t = s
    while '\\overline{' in t:
        u = c38_re.sub(r'\\overline\{([^{}]*)\}', r'(not (\1))', t)
        if u == t:
            raise ValueError('bad event ' + s)
        t = u
    t = t.replace('\\cap', ' and ').replace('\\cup', ' or ')
    if c38_re.sub(r'\b(and|or|not|[ABC])\b|[()\s]', '', t):
        raise ValueError('unexpected symbols in the event ' + s)
    ops = [set()]
    for tok in c38_re.findall(r'\(|\)|\band\b|\bor\b', t):
        if tok == '(':
            ops.append(set())
        elif tok == ')':
            ops.pop()
        else:
            ops[-1].add(tok)
            if len(ops[-1]) > 1:
                raise ValueError('ambiguous event ' + s)
    code = compile(t.strip(), 'event', 'eval')
    return lambda A, B=False, C=False: bool(eval(code, {}, {'A': A, 'B': B, 'C': C}))


def c38_space(givens, ask, n=2):
    """P(ask) for events A, B (and C when n = 3) knowing the probabilities of the statement.
    givens: [(event in LaTeX, probability)]. The 2^n regions are the unknowns of a linear system; the data must
    determine P(ask), and the regions must be probabilities whenever the data determine them all."""
    atoms = list(c38_product((True, False), repeat=n))
    p = [c38_Symbol('p%d' % i) for i in range(len(atoms))]
    of = lambda e: sum(q for q, w in zip(p, atoms) if c38_ev(e)(*w))
    sol = c38_solve([sum(p) - 1] + [of(e) - c38_Q(v) for e, v in givens], p, dict=True)
    if len(sol) != 1:
        raise ValueError('inconsistent data')
    sol = sol[0]
    if len(sol) == len(p) and not all(0 <= sol[q] <= 1 for q in p):
        raise ValueError('the data are not those of a probability')
    r = c38_expand(of(ask).subs(sol))
    if r.free_symbols:
        raise ValueError('the data do not determine the probability asked')
    return r


def c38_indep(pa, pb, ask):
    """P(ask) for independent events A, B of probabilities pa, pb: on the uniform universe range(da) x range(db),
    A depends on the first coordinate only and B on the second one only."""
    pa, pb, ev = c38_rat(pa), c38_rat(pb), c38_ev(ask)
    return c38_prob(c38_product(range(pa.q), range(pb.q)), lambda u: ev(u[0] < pa.p, u[1] < pb.p))


def c38_disj(pa, pb, ask):
    """P(ask) for incompatible events A, B of probabilities pa, pb: two disjoint blocks of a uniform universe."""
    pa, pb, ev = c38_rat(pa), c38_rat(pb), c38_ev(ask)
    L = c38_lcm(pa.q, pb.q)
    na, nb = int(pa * L), int(pb * L)
    if na + nb > L:
        raise ValueError('incompatible events with P(A) + P(B) > 1')
    return c38_prob(range(L), lambda k: ev(k < na, na <= k < na + nb))
