# Helpers of the checks of chapter 39 (js/parts/ch39.js), loaded by tools/verify_gen.py.
# Every probability is recomputed on an explicit universe: equiprobable outcomes listed one by one (c39_p), or
# weighted outcomes whose weights are checked to be non-negative and to add up to 1 (c39_pw).
import re as c39_re
from itertools import product as c39_product
from sympy import Rational as c39_R, nsimplify as c39_nsimplify, sympify as c39_sympify, Symbol as c39_Symbol


def c39_q(v):
    """An exact rational from a datum or from a parsed answer (a decimal answer is parsed as a Float)."""
    return c39_nsimplify(c39_sympify(v), rational=True)


def c39_p(U, A, B=None):
    """P_B(A), or P(A) without B, when the outcomes listed in U are equiprobable."""
    cond = [w for w in U if B is None or B(w)]
    if not cond:
        raise ValueError('condition of probability zero')
    return c39_R(sum(1 for w in cond if A(w)), len(cond))


def c39_pw(U, A, B=None):
    """P_B(A), or P(A) without B, for weighted outcomes (outcome, weight)."""
    U = [(w, c39_q(p)) for w, p in U]
    if any(p < 0 for _, p in U) or sum(p for _, p in U) != 1:
        raise ValueError('the weights are not a probability')
    pb = sum(p for w, p in U if B is None or B(w))
    if pb == 0:
        raise ValueError('condition of probability zero')
    return sum(p for w, p in U if (B is None or B(w)) and A(w)) / pb


def c39_eq(ans, tex, value):
    """Every member of the chain of equalities of the first formula of the answer equals value."""
    m = c39_re.search(r'\$(.*?)\$', ans, c39_re.S)
    sides = m.group(1).split('=')
    if any(not s.strip() for s in sides):
        raise ValueError('empty member in the answer')
    return [tex(s) - value for s in sides]


def c39_yes(ans, truth):
    """The answer starts with Oui or Non, and with Oui exactly when truth holds."""
    word = c39_re.match(r'\w+', ans)
    return word is not None and word.group(0) in ('Oui', 'Non') and (word.group(0) == 'Oui') == bool(truth)


def c39_joint(pa, pb, pab):
    """Two events A, B with P(A) = pa, P(B) = pb, P(A and B) = pab: weighted outcomes (A realised, B realised)."""
    pa, pb, pab = c39_q(pa), c39_q(pb), c39_q(pab)
    return [((1, 1), pab), ((1, 0), pa - pab), ((0, 1), pb - pab), ((0, 0), 1 - pa - pb + pab)]


def c39_ind(a, b):
    """Two independent events of probabilities a and b: weighted outcomes (A realised, B realised)."""
    a, b = c39_q(a), c39_q(b)
    return [((x, y), (a if x else 1 - a) * (b if y else 1 - b)) for x in (1, 0) for y in (1, 0)]


def c39_table(T):
    """The individuals of a table of counts, one by one: (row, column)."""
    return [(i, j) for i, row in enumerate(T) for j, v in enumerate(row) for _ in range(v)]


def c39_tree(branches):
    """Two-stage experiment given by its branches (probability of the cause, probability of the effect given the
    cause): weighted outcomes (index of the cause, effect 1 or 0)."""
    return [((i, e), c39_q(p) * (c39_q(q) if e else 1 - c39_q(q))) for i, (p, q) in enumerate(branches) for e in (1, 0)]


def c39_urns(urns):
    """An urn (probability p, r red balls, b blue balls) is chosen, then one of its balls: weighted outcomes
    (index of the urn, colour), ball by ball."""
    return [((i, col), c39_q(p) / (r + b)) for i, (p, r, b) in enumerate(urns) for col in 'R' * r + 'B' * b]


def c39_refill(r, b, c):
    """A ball is drawn among r reds and b blues, put back with c more balls of its colour, then a ball is drawn
    again: the equiprobable pairs (first ball, second ball), by their colours."""
    return [(x, y) for x in 'R' * r + 'B' * b for y in 'R' * (r + (c if x == 'R' else 0)) + 'B' * (b + (c if x == 'B' else 0))]


def c39_move(r1, b1, r2, b2):
    """A ball of the first urn is put into the second one, then a ball of the second urn is drawn: the equiprobable
    pairs (ball moved, ball drawn), by their colours."""
    return [(x, y) for x in 'R' * r1 + 'B' * b1 for y in 'R' * r2 + 'B' * b2 + x]


def c39_coins(n, k):
    """One of n coins (both sides of coin 0 are 'P', the others are fair) is tossed k times: weighted
    outcomes (coin, results)."""
    out = [((0, 'P' * k), c39_R(1, n))]
    for i in range(1, n):
        for t in c39_product('PF', repeat=k):
            out.append(((i, ''.join(t)), c39_R(1, n * 2 ** k)))
    return out


def c39_stages(ps):
    """Eliminatory stages passed with the conditional probabilities ps: weighted outcomes = number of the stage
    that is failed (0 when every stage is passed)."""
    out, reach = [], c39_R(1)
    for i, p in enumerate(ps):
        p = c39_q(p)
        out.append((i + 1, reach * (1 - p)))
        reach *= p
    return out + [(0, reach)]


def c39_chain(a, b, start, steps):
    """Two states 1 and 0 with P(1 -> 1) = a and P(0 -> 1) = b: probability of being in state 1 after `steps`
    steps from the state `start`, path by path."""
    a, b = c39_q(a), c39_q(b)
    total = 0
    for path in c39_product((1, 0), repeat=steps):
        w, cur = c39_R(1), start
        for s in path:
            p1 = a if cur else b
            w *= p1 if s else 1 - p1
            cur = s
        if path[-1] == 1:
            total += w
    return total


def c39_limit(a, b, v):
    """v is the limit of p_{n+1} = a p_n + b (1 - p_n): the iteration, run from both states, ends at v."""
    a, b, v = float(c39_q(a)), float(c39_q(b)), float(c39_q(v))
    for p in (0.0, 1.0):
        for _ in range(3000):
            p = a * p + b * (1 - p)
        if abs(p - v) > 1e-9:
            return False
    return True


def c39_rel(ans, tex, a, b):
    """The answer reads p_{n+1} = ... = ...: every member after the first is equal to a x + b (1 - x), x being p_n."""
    m = c39_re.search(r'\$(.*?)\$', ans, c39_re.S)
    sides = m.group(1).split('=')
    if sides[0].strip() != 'p_{n+1}' or len(sides) < 2:
        raise ValueError('the answer must start with p_{n+1}=')
    a, b, x, out = c39_q(a), c39_q(b), c39_Symbol('x'), []
    for s in sides[1:]:
        e = tex(s.replace('p_n', 'x'))
        out += [e.subs(x, v) - (a * v + b * (1 - v)) for v in (0, 1, c39_R(1, 3), c39_R(5, 7))]
    return out
