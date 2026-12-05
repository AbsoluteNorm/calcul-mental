#!/usr/bin/env python3
"""Checks the bonus exercises (src/bonusNN.txt) with sympy and mpmath.

Both the statement and the answer are read back from the LaTeX the app displays, then the answer is
recomputed: symbolic differentiation, limits, series expansions, numerical quadrature.

    python3 tools/verify_bonus.py            # all bonus files
    python3 tools/verify_bonus.py 7 13       # some chapters
    python3 tools/verify_bonus.py -v 7       # one line per exercise, with the method used and the time taken

Extra fields understood here and ignored by the build:
    V: <sympy expression>   the expected value, when the statement cannot be read back automatically
    P: a=2, b=5             values given to the parameters of a statement before checking
    M: num                  check a limit numerically (sequences that only make sense on integers)
    D: 0.2 0.5 0.9          points where a derivative is compared
"""
import glob, os, re, signal, sys, time
import mpmath as mp
from sympy import (Symbol, Dummy, E, pi, oo, I, N, Abs, Integral, Sum, Product, Rational, sympify, simplify, expand, diff,
                   limit, series, integrate, lambdify, nsolve, log, exp, sin, cos, tan, atan, asin, acos, sinh,
                   cosh, tanh, sqrt, factorial, binomial, floor, zoo, nan, S)
from sympy.parsing.latex import parse_latex

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
mp.mp.dps = 40
X, T, Nn, H, K = Symbol('x', real=True), Symbol('t', real=True), Symbol('n', positive=True), Symbol('h', real=True), Symbol('k')
REAL = {Symbol('x'): X, Symbol('t'): T, Symbol('n'): Nn, Symbol('h'): H, Symbol('e'): E, Symbol('pi'): pi}


class Timeout(BaseException):
    """BaseException, so that sympy's own "except Exception" blocks cannot swallow it."""


def timed(seconds, fn):
    """fn() under a time limit; limits nest (the inner one never outlives the outer one)."""
    def stop(*_):
        raise Timeout()
    signal.signal(signal.SIGALRM, stop)
    outer = signal.getitimer(signal.ITIMER_REAL)[0]
    t0 = time.monotonic()
    signal.setitimer(signal.ITIMER_REAL, min(seconds, outer) if outer else seconds)
    try:
        return fn()
    finally:
        signal.setitimer(signal.ITIMER_REAL, max(0.01, outer - (time.monotonic() - t0)) if outer else 0)


def read(path):
    """Items of one source file: dicts with id, level, sub and the Q/A/H/V/P/M/D fields."""
    items, cur, sub, last = [], None, '', None
    for raw in open(path, encoding='utf8'):
        line = raw.rstrip()
        if not line.strip() or line.startswith('%'):
            continue
        if line.startswith('## '):
            sub = line[3:].strip()
        elif line.startswith('# '):
            sub = ''
        elif line.startswith('@'):
            ident, lv = [s.strip() for s in line[1:].split('|')]
            cur = {'id': ident, 'l': int(lv), 's': sub, 'c': int(ident.split('.')[0])}
            items.append(cur)
        elif re.match(r'^[QAHVPMD]:', line):
            last = line[0]
            cur[last] = line[2:].strip()
        elif line.startswith('+ '):
            cur[last] += ' ' + line[2:].strip()
    return items


def prep(s):
    s = s.strip()
    for a, b in ((r'\dfrac', r'\frac'), (r'\tfrac', r'\frac'), (r'\left', ''), (r'\right', ''), (r'\,', ' '),
                 (r'\!', ''), (r'\ ', ' '), (r'\quad', ' ')):
        s = s.replace(a, b)
    s = re.sub(r'\\ch(?![A-Za-z])', r'\\cosh', s)
    s = re.sub(r'\\sh(?![A-Za-z])', r'\\sinh', s)
    s = re.sub(r'\\th(?![A-Za-z])', r'\\tanh', s)
    s = re.sub(r'\+\s*o\((?:[^()]|\([^()]*\))*\)\s*$', '', s)       # the o(...) of an expansion
    s = re.sub(r'(?<![\\A-Za-z])([A-Za-z])\s*\(', r'\1\\cdot(', s)  # "x(1-x)" is a product
    s = re.sub(r'\\pi\s*\(', r'\\pi\\cdot(', s)
    return s


def tex(s, params=None):
    """One LaTeX expression -> sympy, on real symbols."""
    s = prep(s)
    if re.fullmatch(r'[+-]?\\infty', s):
        return -oo if s.startswith('-') else oo
    if re.fullmatch(r'-?\d+', s):
        return sympify(int(s))
    e = parse_latex(s)
    e = e.subs(REAL)
    if params:
        e = e.subs(params)
    return e


def maths(s):
    """The $...$ groups of a rich-text field."""
    return re.findall(r'\$(.*?)\$', s, re.S)


def arg_at(s, i):
    """The LaTeX argument starting at s[i]: {...}, a command or one character."""
    if s[i] == '{':
        depth = 0
        for j in range(i, len(s)):
            depth += (s[j] == '{') - (s[j] == '}')
            if depth == 0:
                return s[i + 1:j], j + 1
        raise ValueError('unbalanced braces')
    if s[i] == '\\':
        m = re.match(r'\\[A-Za-z]+', s[i:])
        return m.group(0), i + m.end()
    return s[i], i + 1


def split_integral(body, params=None):
    """\\int_a^b f \\dd v  ->  (a, b, f, v)."""
    body = body.strip()
    assert body.startswith('\\int_'), body
    lo, i = arg_at(body, 5)
    assert body[i] == '^', body
    hi, i = arg_at(body, i + 1)
    rest = body[i:]
    var = re.search(r'\\dd\s*([a-z])', rest).group(1)
    if re.search(r'\{\s*\\dd\s*' + var + r'\s*\}', rest):
        rest = re.sub(r'\{\s*\\dd\s*' + var + r'\s*\}', '{1}', rest)
    else:
        rest = re.sub(r'(\\,)?\s*\\dd\s*' + var, '', rest)
    v = {'x': X, 't': T}[var]
    return tex(lo, params), tex(hi, params), tex(rest, params), v


def num(e, prec=30):
    v = complex(N(e, prec))
    if abs(v.imag) > 1e-9 * max(1, abs(v.real)):
        raise ValueError(f'complex value {v}')
    return v.real


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1, abs(a), abs(b))


def quad(f, v, lo, hi):
    F = lambdify(v, f, 'mpmath')
    g = lambda u: mp.re(F(u))
    a = -mp.inf if lo == -oo else mp.mpf(str(N(lo, 40)))
    b = mp.inf if hi == oo else mp.mpf(str(N(hi, 40)))
    marks = [mp.mpf(0), mp.mpf(1), mp.mpf(-1), mp.mpf(2), mp.pi / 2, mp.pi, 3 * mp.pi / 2, mp.pi / 4, 1 / mp.e, mp.e]
    if mp.isinf(b):
        pts = [a] + [m for m in sorted(set([a + 1, a + 10, a + 100])) ] + [b]
    else:
        inner = [a + (b - a) * j / 4 for j in range(1, 4)] + [m for m in marks if a < m < b]
        pts = [a] + sorted(set(inner)) + [b]
    return float(mp.quad(g, pts))


def numfn(f, v):
    """f as a numerical function of v; finite sums and products are computed term by term."""
    nodes = list(f.atoms(Sum, Product))
    if not nodes:
        return lambdify(v, f, 'mpmath')
    subs, parts = {}, []
    for i, node in enumerate(nodes):
        d = Dummy(f'part{i}')
        k, lo, hi = node.limits[0]
        subs[node] = d
        parts.append((lambdify((v, k), node.function, 'mpmath'), lambdify(v, lo, 'mpmath'), lambdify(v, hi, 'mpmath'),
                      isinstance(node, Product)))
    outer = lambdify((v, *subs.values()), f.xreplace(subs), 'mpmath')

    def value(x):
        vals = []
        for term, lo, hi, prod in parts:
            ks = range(int(round(float(lo(x)))), int(round(float(hi(x)))) + 1)
            vals.append(mp.fprod(term(x, k) for k in ks) if prod else mp.fsum(term(x, k) for k in ks))
        return outer(x, *vals)
    return value


def approach(f, v, pt, side, integer=False):
    """The value of f closest to pt, and two extrapolations (first-order Richardson, Aitken)."""
    fn = numfn(f, v)
    F = lambda val: mp.re(fn(mp.mpf(val.p) / mp.mpf(val.q)))
    if pt in (oo, -oo):
        sgn = 1 if pt == oo else -1
        pts = [sympify(sgn * q) for q in ((1000, 2000, 4000) if (integer or f.has(Sum, Product, factorial)) else (10**4, 2 * 10**4, 4 * 10**4))]
        v1, v2, v3 = [F(q) for q in pts]
        return float(v3), (float(2 * v3 - v2), aitken(v1, v2, v3))
    s = -1 if side == '-' else 1
    hs = [Rational(1, 10**4), Rational(1, 2 * 10**4), Rational(1, 4 * 10**4)]
    v1, v2, v3 = [F(pt + s * q) if pt.is_Rational else mp.re(fn(mp.mpf(str(N(pt, 45))) + s * mp.mpf(q.p) / q.q)) for q in hs]
    return float(v3), (float(2 * v3 - v2), aitken(v1, v2, v3))


def aitken(v1, v2, v3):
    """Limit of a sequence sampled at n, 2n, 4n whose error behaves like a power of n."""
    d = (v3 - v2) - (v2 - v1)
    return float(v3 - (v3 - v2)**2 / d) if abs(d) > mp.mpf(10)**-30 else float(v3)


def lim_value(f, v, pt, side, force_num=False):
    """(value, method) of a limit: sympy first, numerical approach otherwise."""
    if not force_num and not f.has(Sum, Product, factorial):
        try:
            r = timed(12, lambda: limit(f, v, pt, side) if side else limit(f, v, pt))
            if r in (oo, -oo):
                return r, 'sym'
            if r not in (zoo, nan) and r.is_number and not r.has(oo, -oo, zoo, nan) and r.is_finite is not False:
                return num(r), 'sym'
        except (Exception, Timeout):
            pass
    last, rich = timed(40, lambda: approach(f, v, pt, side, integer=force_num or f.has(Sum, Product, factorial)))
    return (last, rich), 'num'


def same_limit(val, method, ans):
    if method == 'sym':
        return close(val, ans)
    last, extra = val
    return any(close(e, ans, 2e-4) for e in (last, *extra))


def parse_point(p):
    p = p.strip()
    side = None
    m = re.match(r'^(.*)\^([+-])$', p)
    if m:
        p, side = m.group(1), m.group(2)
    return tex(p), side


def answers(a, params=None, last_only=False):
    """The answer's expressions: the parts of its first math group separated by '='."""
    parts = [p for p in maths(a)[0].split('=') if p.strip()]
    if last_only:
        parts = parts[-1:]
    return [tex(p, params) for p in parts]


POINTS = [0.37, 0.62, 0.81, 1.23, 1.71, 2.3, -0.4, -0.7, -1.3]


def same_function(f, g, v=X, pts=None, need=3):
    ok = 0
    for p in pts or POINTS:
        try:
            a, b = num(f.subs(v, Rational(str(p)))), num(g.subs(v, Rational(str(p))))
        except Exception:
            continue
        if a != a or b != b or abs(a) > 1e12:
            continue
        if not close(a, b, 1e-8):
            return f'differs at {v}={p}: expected {a:.10g}, answer gives {b:.10g}'
        ok += 1
    return None if ok >= need else f'only {ok} usable comparison points'


def check(it):
    q, a, c, sub = it['Q'], it['A'], it['c'], it['s']
    params = None
    if 'P' in it:
        params = {Symbol(k.strip()): sympify(v) for k, v in (kv.split('=') for kv in it['P'].split(','))}
    ns = dict(x=X, t=T, n=Nn, h=H, k=K, limit=limit, integrate=integrate, diff=diff, series=series, Integral=Integral,
              sin=sin, cos=cos, tan=tan, exp=exp, log=log, sqrt=sqrt, atan=atan, asin=asin, acos=acos, sinh=sinh,
              cosh=cosh, tanh=tanh, pi=pi, E=E, oo=oo, Rational=Rational, factorial=factorial, Abs=Abs)
    if 'V' in it:
        truth = eval(it['V'], ns)
        ans = answers(a, params, last_only=True)[0]
        if getattr(truth, 'free_symbols', None):
            return same_function(truth, ans), 'V'
        return (None if close(num(truth), num(ans)) else f'expected {num(truth):.12g}, answer gives {num(ans):.12g}'), 'V'
    m0 = maths(q)[0]

    # ----- derivatives -----
    if c == 6:
        pts = [float(p) for p in it['D'].split()] if 'D' in it else None
        lo = re.search(r'x>\s*(\d+)', q)
        if lo and not pts:
            pts = [p for p in POINTS + [3.1, 4.7] if p > int(lo.group(1))]
        if m0.startswith('F(x)='):
            a0, b0, f, v = split_integral(m0[5:], params)
            truth = f.subs(v, b0) * diff(b0, X) - f.subs(v, a0) * diff(a0, X)
            return same_function(truth, answers(a, params)[0], pts=pts or [p for p in POINTS if p > 0]), 'leibniz'
        if sub.startswith('Dérivées $n$'):
            f = tex(m0, params)
            start = 2 if 'geqslant 2' in q else 1 if 'geqslant 1' in q else 0
            ans = answers(a, params)[0]
            for k in range(start, start + 4):
                err = same_function(diff(f, X, k), ans.subs(Nn, k), pts=pts)
                if err:
                    return f'n={k}: {err}', 'nth'
            return None, 'nth'
        assert m0.startswith('f(x)='), m0
        f = tex(m0[5:], params)
        inv = re.search(r"\(f\^\{-1\}\)'\((.*?)\)\$", q)
        if inv:
            b = tex(inv.group(1), params)
            x0 = None
            for guess in (1, 0.5, 2, 0, -1, 3):
                try:
                    r = nsolve(f - b, X, guess)
                    if abs(complex(N(f.subs(X, r) - b))) < 1e-12:
                        x0 = r
                        break
                except Exception:
                    continue
            truth = 1 / diff(f, X).subs(X, x0)
            ans = answers(a, params, last_only=True)[0]
            return (None if close(num(truth), num(ans)) else f'expected {num(truth):.12g}, answer gives {num(ans):.12g}'), 'inverse'
        for ans in answers(a, params):
            err = same_function(diff(f, X), ans, pts=pts)
            if err:
                return err, 'diff'
        return None, 'diff'

    # ----- limits -----
    if m0.startswith('\\lim'):
        m = re.match(r'\\lim_\{([a-z])\\to\s*(.*?)\}(.*)$', m0, re.S)
        v = {'x': X, 'n': Nn}[m.group(1)]
        pt, side = parse_point(m.group(2))
        f = tex(m.group(3), params)
        ans = num(answers(a, params)[0])
        val, how = lim_value(f, v, pt, side, force_num=it.get('M') == 'num')
        return (None if same_limit(val, how, ans) else f'expected {val}, answer gives {ans:.12g}'), 'lim-' + how

    # ----- equivalents -----
    if c == 8:
        f = tex(m0, params)
        mpt = re.search(r'en \$(.*?)\$', q)
        v = X if mpt else Nn
        pt, side = parse_point(mpt.group(1)) if mpt else (oo, None)
        ans = answers(a, params)[0]
        val, how = lim_value(f / ans, v, pt, side)
        if how == 'num':  # ratios converge slowly: accept a looser match, the report says so
            last, extra = val
            ok = any(close(e, 1, 3e-3) for e in (last, *extra))
        else:
            ok = close(val, 1)
        return (None if ok else f'ratio tends to {val}, not 1'), 'equiv-' + how

    # ----- expansions -----
    if c == 9:
        f = tex(m0, params)
        asym = re.search(r'précision \$o\\left\(\\dfrac\{1\}\{x(?:\^(\d+))?\}', q)
        if asym:
            k = int(asym.group(1) or 1)
            ans = answers(a, params)[0]
            r = timed(40, lambda: limit((f - ans) * X**k, X, oo))
            return (None if r == 0 else f'(f - answer)·x^{k} tends to {r}'), 'asymptotic'
        order = int(re.search(r"à l'ordre (\d+)", q).group(1))
        mpt = re.search(r'en \$(.*?)\$', q)
        if mpt:
            f = f.subs(X, tex(mpt.group(1)) + H)
            v = H
        else:
            v = X
        ans = answers(a, params)[0]
        truth = timed(60, lambda: series(f, v, 0, order + 1).removeO())
        d = simplify(expand(truth - ans))
        return (None if d == 0 else f'expected {truth}'), 'series'

    # ----- integrals -----
    if m0.startswith('\\int'):
        lo, hi, f, v = split_integral(m0, params)
        truth = quad(f, v, lo, hi)
        ans = num(answers(a, params)[0])
        return (None if close(truth, ans, 1e-7) else f'expected {truth:.12g}, answer gives {ans:.12g}'), 'quad'
    return 'statement not understood', '?'


def main():
    flags = {a for a in sys.argv[1:] if a.startswith('-')}
    want = set(sys.argv[1:]) - flags
    files = sorted(glob.glob(os.path.join(ROOT, 'src', 'bonus*.txt')))
    bad = total = 0
    how_count = {}
    for path in files:
        ch = str(int(re.search(r'bonus(\d+)', path).group(1)))
        if want and ch not in want:
            continue
        for it in read(path):
            total += 1
            t0 = time.monotonic()
            try:
                err, how = timed(120, lambda: check(it))
            except Timeout:
                err, how = 'timeout', '?'
            except Exception as e:
                err, how = f'{type(e).__name__}: {e}', '?'
            how_count[how] = how_count.get(how, 0) + 1
            if '-v' in flags:
                print(f"  {it['id']:7s} {how:12s} {time.monotonic() - t0:5.1f}s {'FAIL' if err else 'ok'}", flush=True)
            if err:
                bad += 1
                print(f"FAIL {it['id']:7s} [{how}] {err}\n       Q: {it['Q']}\n       A: {it['A']}")
    print(f'\n{total} bonus exercises, {bad} failures; methods: ' + ', '.join(f'{k} {v}' for k, v in sorted(how_count.items())))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
