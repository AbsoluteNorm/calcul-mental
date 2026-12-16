#!/usr/bin/env python3
"""Checks the generated families (js/gen.js, js/gen-bases.js, js/parts/) end to end.

For every sample, the answer exactly as the app displays it (LaTeX) is parsed back into a sympy
object and handed to the sample's own check, which recomputes the result from the question's data.
The checks of chapters 31 to 46 call helpers named cNN_..., defined in tools/chk/chNN.py.

    node tools/gen_samples.mjs 200 > /tmp/samples.json && python3 tools/verify_gen.py /tmp/samples.json
"""
import json, math, re, signal, sys, collections, os, itertools
from fractions import Fraction
import mpmath as mp
from sympy import (Matrix, eye, diag, Rational, Integer, rem, expand, Poly, solve, integrate, diff, log, exp, sin, cos, tan,
                   atan, asin, acos, atan2, sinh, cosh, tanh, sqrt, pi, I, E, oo, Symbol, simplify, N, sympify, limit, series,
                   roots, Abs, binomial, factorial, igcd, ilcm, divisor_count, summation, Sum, Interval, Union, FiniteSet,
                   EmptySet, S, solveset, hessian, real_roots, cancel, zeros, ones, floor, ceiling, gamma, erf, Piecewise,
                   GramSchmidt, Min, Max, sign, Eq, symbols, nsimplify, together, factor, degree, Lambda)
from sympy.combinatorics import Permutation
from sympy.parsing.latex import parse_latex

x, X, z, n, A, In, y, t, a, b = [Symbol(s) for s in ('x', 'X', 'z', 'n', 'A', 'In', 'y', 't', 'a', 'b')]
SUBS = {Symbol('e'): E, Symbol('i'): I, Symbol('pi'): pi, Symbol('q'): In}


class Timeout(BaseException):
    pass


def timed(seconds, fn):
    def stop(*_):
        raise Timeout()
    old = signal.signal(signal.SIGALRM, stop)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        return fn()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)


def sameset(got, want):
    """Two lists of numbers describe the same finite set."""
    num = lambda L: [complex(N(v, 30)) for v in L]
    got, ref = num(got), []
    for v in num(want):
        if not any(abs(v - w) < 1e-12 for w in ref):
            ref.append(v)
    return (len(got) == len(ref) and all(any(abs(g - w) < 1e-12 for w in ref) for g in got)
            and all(any(abs(g - w) < 1e-12 for g in got) for w in ref))


def ssum(f, p):
    """Sum of f(k) for k >= p: exactly when sympy finds it, numerically otherwise."""
    try:
        v = timed(8, lambda: summation(f(n), (n, p, oo)))
        if v.is_number and v.is_finite and not v.has(Sum):
            return v
    except (Timeout, Exception):
        pass
    mp.mp.dps = 40
    # nsum extrapolates at a raised working precision: the terms must be exact to that precision
    v = mp.nsum(lambda k: mp.mpmathify(str(N(f(Integer(int(k))), mp.mp.dps + 10))), [p, mp.inf])
    return sympify(mp.nstr(v, 35))


def ints(s):
    """The integers written in an answer, in order."""
    return [int(v) for v in re.findall(r'-?\d+', s.replace('\\,', ''))]


def cyc(s, m):
    """'(1\\ 3\\ 5)(2\\ 4)' -> images of 1..m; None unless the cycles are disjoint and of length >= 2."""
    img, seen = list(range(1, m + 1)), set()
    for g in re.findall(r'\(([^()]*)\)', s):
        c = [int(v) for v in re.findall(r'\d+', g)]
        if len(c) < 2 or len(set(c)) < len(c) or seen & set(c):
            return None
        seen |= set(c)
        for j, v in enumerate(c):
            img[v - 1] = c[(j + 1) % len(c)]
    return img


def pcomp(s, u):
    """s o u for permutations given by their images of 1..m."""
    return [s[v - 1] for v in u]


def ppow(s, k):
    r, e = list(range(1, len(s) + 1)), list(range(1, len(s) + 1))
    order, cur = 1, s
    while cur != e:
        cur, order = pcomp(s, cur), order + 1
    for _ in range(k % order):
        r = pcomp(s, r)
    return r


def bil(p, q, r, s, uu, vv, uv):
    """<pu+qv, ru+sv> from |u|^2, |v|^2 and <u,v>."""
    U, V = Symbol('U'), Symbol('V')
    P = Poly(expand((p * U + q * V) * (r * U + s * V)), U, V)
    return P.coeff_monomial(U**2) * uu + P.coeff_monomial(U * V) * uv + P.coeff_monomial(V**2) * vv


def interval(s):
    """A union of French-style intervals, R, a finite set or the empty set -> sympy set."""
    s = s.strip().strip('$')
    for u, v in (('\\left', ''), ('\\right', ''), ('\\,', ''), (' ', ''), ('\\mathbb{R}', '\\R')):
        s = s.replace(u, v)
    if s == '\\varnothing':
        return EmptySet
    m = re.fullmatch(r'\\R\\setminus\\\{(.*)\\\}', s)
    if m:
        return S.Reals - FiniteSet(*[tex(v) for v in m.group(1).split(',')])
    parts = []
    for piece in s.split('\\cup'):
        if piece == '\\R':
            parts.append(S.Reals)
            continue
        m = re.fullmatch(r'\\\{(.*)\\\}', piece)
        if m:
            parts.append(FiniteSet(*[tex(v) for v in m.group(1).split(',')]))
            continue
        m = re.fullmatch(r'([\[\]])(.*),(.*)([\[\]])', piece)
        end = lambda v: -oo if v == '-\\infty' else oo if v == '+\\infty' else tex(v)
        parts.append(Interval(end(m.group(2)), end(m.group(3)), m.group(1) == ']', m.group(4) == '['))
    return Union(*parts)


def rec1(a, b, u0, k):
    u = sympify(u0)
    for _ in range(k):
        u = a * u + b
    return u


def rec2(s, t, u0, u1, k):
    u, v = sympify(u0), sympify(u1)
    for _ in range(k):
        u, v = v, s * v + t * u
    return u


def recf(step, u0, k):
    u = sympify(u0)
    for j in range(k):
        u = step(u, j)
    return u


def tex(s):
    """One LaTeX expression -> sympy."""
    s = s.strip()
    for u, v in (('{,}', '.'), (r'\dfrac', r'\frac'), (r'\left', ''), (r'\right', ''), (r'\,', ' '), (r'\ ', ' '), ('I_n', 'q'),
                 (r'\times', r'\cdot')):
        s = s.replace(u, v)
    for u, v in (('ch', 'cosh'), ('sh', 'sinh'), ('th', 'tanh')):  # the app's French names
        s = re.sub(r'\\' + u + r'(?![A-Za-z])', lambda _: '\\' + v, s)
    s = re.sub(r'\+\s*o\((?:[^()]|\([^()]*\))*\)\s*$', '', s)  # the o(...) of an expansion
    s = re.sub(r'(?<![\\A-Za-z])([A-Za-z])\s*\(', r'\1\\cdot(', s)  # "n(n-1)" is a product, not a function
    if re.fullmatch(r'-?\d+', s):
        return sympify(int(s))
    return parse_latex(s).subs(SUBS).doit()


def math_of(a):
    """The first $...$ group of a rich-text answer, and what follows it."""
    m = re.match(r'\$(.*?)\$(.*)$', a, re.S)
    if not m:
        raise ValueError('no math in answer')
    return m.group(1), m.group(2)


def parse(kind, a):
    if kind == 'vals':   # every $...$ of the answer, each read after its last "="
        return [tex(g.split('=')[-1]) for g in re.findall(r'\$(.*?)\$', a, re.S)]
    if kind == 'txt':    # the answer as written, for the family's own reader (the size of a bracket is not its concern)
        return re.sub(r'\\(?:left|right)(?![A-Za-z])', '', a)
    if kind == 'tuples':  # every (a,b,...) group of the answer
        return [tuple(tex(t) for t in g.split(',')) for g in re.findall(r'\(([^()]*)\)', a)]
    body, rest = math_of(a)
    if kind == 'mat':
        m = re.fullmatch(r'(.*?)\\begin\{pmatrix\}(.*)\\end\{pmatrix\}', body, re.S)
        M = Matrix([[tex(c) for c in row.split('&')] for row in m.group(2).split(r'\\')])
        pre = m.group(1).strip()
        return (tex(pre) * M) if pre else M
    if kind == 'val':
        return tex(body.split('=')[-1])
    if kind == 'ivl':
        return interval(body)
    if kind == 'set':
        inner = re.search(r'\\\{(.*?)\\(?:right\\)?\}', body.replace(r'\left', '').replace(r'\right', ''), re.S).group(1)
        return [tex(t) for t in inner.split(',') if t.strip()]
    raise ValueError(kind)


def is_zero(v):
    if v is True or v is False:
        return v
    if isinstance(v, bool):
        return v
    v = sympify(v)
    if v.is_Boolean:
        return bool(v)
    if hasattr(v, 'is_Matrix') and v.is_Matrix:
        return all(is_zero(c) for c in v)
    if not v.free_symbols:
        return abs(complex(N(v, 30))) < 1e-12
    if simplify(v) == 0:
        return True
    # numeric fallback at a few points
    pts = [Rational(7, 5), Rational(13, 10), Rational(21, 8)]
    return all(abs(complex(N(v.subs({s: p for s in v.free_symbols}), 30))) < 1e-12 for p in pts)


# helpers of the chapters of js/parts/: tools/chk/chNN.py, loaded for the chapters present in the samples
HELPERS = {}


def load_helpers(chapters):
    here = os.path.dirname(os.path.abspath(__file__))
    for c in sorted(chapters):
        f = os.path.join(here, 'chk', f'ch{c}.py')
        if os.path.exists(f):
            # each file runs in its own namespace; only its cNN_ names are offered to the checks
            mod = {'__file__': f}
            exec(compile(open(f, encoding='utf8').read(), f, 'exec'), mod)
            HELPERS.update({k: v for k, v in mod.items() if re.match(r'c\d+_', k)})


def check(smp):
    """A sample's check, or each of its checks in turn."""
    c = smp['chk']
    for one in (c if isinstance(c, list) else [c]):
        why = check_one(one, smp)
        if why:
            return why
    return None


def check_one(c, smp):
    ans = parse(c['k'], smp['a'])
    ns = dict(Matrix=Matrix, eye=eye, diag=diag, Rational=Rational, rem=rem, expand=expand, Poly=Poly, solve=solve,
              integrate=integrate, diff=diff, log=log, exp=exp, sin=sin, cos=cos, tan=tan, atan=atan, asin=asin,
              sqrt=sqrt, pi=pi, I=I, oo=oo, limit=limit, series=series, roots=roots,
              x=x, X=X, z=z, n=n, A=A, In=In, rec1=rec1, rec2=rec2, recf=recf, sorted=sorted, len=len, set=set,
              list=list, sum=sum, range=range,
              y=y, t=t, a=a, b=b, E=E, N=N, acos=acos, atan2=atan2, sinh=sinh, cosh=cosh, tanh=tanh, Abs=Abs,
              binomial=binomial, factorial=factorial, igcd=igcd, ilcm=ilcm, divisor_count=divisor_count, S=S,
              solveset=solveset, hessian=hessian, real_roots=real_roots, cancel=cancel, Permutation=Permutation,
              prod=math.prod, pow=pow, divmod=divmod, abs=abs, all=all, any=any, int=int, Integer=Integer,
              sameset=sameset, ssum=ssum, ints=ints, cyc=cyc, pcomp=pcomp, ppow=ppow, bil=bil,
              re=re, tex=tex, Fraction=Fraction, product=itertools.product, permutations=itertools.permutations,
              combinations=itertools.combinations, zeros=zeros, ones=ones, floor=floor, ceiling=ceiling, gamma=gamma,
              erf=erf, Piecewise=Piecewise, GramSchmidt=GramSchmidt, Min=Min, Max=Max, sign=sign, Eq=Eq, Symbol=Symbol,
              symbols=symbols, nsimplify=nsimplify, together=together, factor=factor, degree=degree, simplify=simplify,
              summation=summation, Sum=Sum, sympify=sympify, min=min, max=max, tuple=tuple, dict=dict, zip=zip,
              enumerate=enumerate, str=str, float=float, round=round, map=map, filter=filter, bool=bool, **HELPERS)
    if c['k'] == 'mat' and 'n' in c:
        for k in range(c['n'][0], c['n'][1] + 1):
            ns['n'] = k
            if not is_zero(eval(c['f'], ns)(ans.subs(n, k))):
                return f'wrong at n={k}'
        return None
    r = eval(c['f'], ns)(ans)
    vals = r if isinstance(r, (list, tuple)) else [r]
    for j, v in enumerate(vals):
        if not is_zero(v):
            return f'check {j} gives {v}'
    return None


def main():
    data = json.load(open(sys.argv[1]))
    load_helpers({smp['id'].split('.')[0] for smp in data})
    bad, seen = collections.defaultdict(list), collections.Counter()
    cache = {}
    for smp in data:
        seen[smp['id']] += 1
        key = (smp['id'], smp['q'], smp['a'])
        if key not in cache:
            try:
                cache[key] = check(smp)
            except Exception as e:  # a parse failure is a failure of the family
                cache[key] = f'{type(e).__name__}: {e}'
        if cache[key]:
            bad[smp['id']].append((smp['q'], smp['a'], cache[key]))
    for fid in seen:
        distinct = len({k for k in cache if k[0] == fid})
        status = 'FAIL' if fid in bad else 'ok'
        print(f'{fid:7s} {status:4s} {seen[fid]:4d} samples, {distinct:4d} distinct')
        for q, a, why in bad.get(fid, [])[:3]:
            print(f'        {q}\n        -> {a}\n        {why}')
    print(f'\n{len(seen)} families, {len(data)} samples, {sum(len(v) for v in bad.values())} failures in {len(bad)} families')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
