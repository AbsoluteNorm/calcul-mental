# Helpers of the checks of chapter 36 (js/parts/ch36.js), loaded by tools/verify_gen.py.
# Every count is obtained by listing the objects one by one, never by a closed formula.
import re as c36_re
from itertools import combinations as c36_comb, permutations as c36_perm, product as c36_prod


def c36_eq(ans, tex, value):
    """Every member of the chain of equalities displayed in the answer ("$8\\times 7\\times 6=336$") equals value."""
    sides = [s for g in c36_re.findall(r'\$(.*?)\$', ans) for s in g.replace('\\,', '').split('=')]
    if not sides or any(not s.strip() for s in sides):
        raise ValueError('no formula in the answer')
    return [tex(s) - value for s in sides]


def c36_n(it):
    """Number of objects produced by an iterator."""
    return sum(1 for _ in it)


def c36_digits(p, pred):
    """Number of natural integers written with exactly p digits whose list of digits satisfies pred."""
    return sum(1 for m in range(10 ** (p + 1)) if len(str(m)) == p and pred([int(d) for d in str(m)]))


def c36_sel(a, b, p, pred):
    """Number of p-subsets of a + b objects (the first a are of the first kind) with pred(number of the first kind)."""
    return sum(1 for S in c36_comb(range(a + b), p) if pred(sum(1 for v in S if v < a)))


def c36_parts(n, pred):
    """Number of subsets S of {1, ..., n} with pred(S)."""
    return sum(1 for bits in c36_prod((0, 1), repeat=n) if pred({i + 1 for i in range(n) if bits[i]}))


def c36_two(N, a, b, c):
    """Explicit sets A, B in a universe of N elements with |A| = a, |B| = b, |A & B| = c:
    sizes of the union, of the outside, of the symmetric difference."""
    A, B, U = set(range(a)), set(range(a - c, a - c + b)), set(range(N))
    if not 0 <= c <= min(a, b) or len(A & B) != c or not (A | B) <= U:
        raise ValueError('inconsistent data')
    return len(A | B), len(U - (A | B)), len(A ^ B)


def c36_paths(start, end, via=None, avoid=None):
    """Number of paths from start to end by unit steps to the right or upwards, listed one by one."""
    dx, dy = end[0] - start[0], end[1] - start[1]
    count = 0
    for steps in c36_prod('DH', repeat=dx + dy):
        if steps.count('D') != dx:
            continue
        x, y = start
        pts = [(x, y)]
        for s in steps:
            x, y = (x + 1, y) if s == 'D' else (x, y + 1)
            pts.append((x, y))
        if via is not None and tuple(via) not in pts:
            continue
        if avoid is not None and tuple(avoid) in pts:
            continue
        count += 1
    return count


def c36_block(s, lo, hi):
    """The persons lo, ..., hi - 1 stand side by side in the row s."""
    pos = [i for i, v in enumerate(s) if lo <= v < hi]
    return max(pos) - min(pos) == len(pos) - 1


def c36_rows(n, pred):
    """Number of rows s of the persons 0, ..., n - 1 (s[i] stands at place i) with pred(s)."""
    return sum(1 for s in c36_perm(range(n)) if pred(s))


def c36_round(n, pred):
    """Number of seatings of n persons around a round table, up to rotation, with pred (invariant by rotation)."""
    seen = set()
    for s in c36_perm(range(n)):
        if pred(s):
            i = s.index(0)
            seen.add(s[i:] + s[:i])
    return len(seen)
