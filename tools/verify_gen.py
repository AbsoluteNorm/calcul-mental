#!/usr/bin/env python3
"""Checks the generated families of js/gen.js end to end.

For every sample, the answer exactly as the app displays it (LaTeX) is parsed back into a sympy
object and handed to the sample's own check, which recomputes the result from the question's data.

    node tools/gen_samples.mjs 200 > /tmp/samples.json && python3 tools/verify_gen.py /tmp/samples.json
"""
import json, re, sys, collections
from sympy import (Matrix, eye, diag, Rational, rem, expand, Poly, solve, integrate, diff, log, exp, sin, cos, tan,
                   atan, asin, sqrt, pi, I, E, oo, Symbol, simplify, N, sympify, limit, series, roots)
from sympy.parsing.latex import parse_latex

x, X, z, n, A, In = [Symbol(s) for s in ('x', 'X', 'z', 'n', 'A', 'In')]
SUBS = {Symbol('e'): E, Symbol('i'): I, Symbol('pi'): pi, Symbol('q'): In}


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
    for a, b in ((r'\dfrac', r'\frac'), (r'\left', ''), (r'\right', ''), (r'\,', ' '), (r'\ ', ' '), ('I_n', 'q')):
        s = s.replace(a, b)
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
    body, rest = math_of(a)
    if kind == 'mat':
        m = re.fullmatch(r'(.*?)\\begin\{pmatrix\}(.*)\\end\{pmatrix\}', body, re.S)
        M = Matrix([[tex(c) for c in row.split('&')] for row in m.group(2).split(r'\\')])
        pre = m.group(1).strip()
        return (tex(pre) * M) if pre else M
    if kind == 'val':
        return tex(body.split('=')[-1])
    if kind == 'set':
        inner = re.search(r'\\\{(.*?)\\(?:right\\)?\}', body.replace(r'\left', '').replace(r'\right', ''), re.S).group(1)
        return [tex(t) for t in inner.split(',') if t.strip()]
    if kind == 'tuples':
        return [tuple(tex(t) for t in g.split(',')) for g in re.findall(r'\(([^()]*)\)', a)]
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


def check(smp):
    c = smp['chk']
    ans = parse(c['k'], smp['a'])
    ns = dict(Matrix=Matrix, eye=eye, diag=diag, Rational=Rational, rem=rem, expand=expand, Poly=Poly, solve=solve,
              integrate=integrate, diff=diff, log=log, exp=exp, sin=sin, cos=cos, tan=tan, atan=atan, asin=asin,
              sqrt=sqrt, pi=pi, I=I, oo=oo, limit=limit, series=series, roots=roots,
              x=x, X=X, z=z, n=n, A=A, In=In, rec1=rec1, rec2=rec2, recf=recf, sorted=sorted, len=len, set=set,
              list=list, sum=sum, range=range)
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
        for q, a, why in bad[fid][:3]:
            print(f'        {q}\n        -> {a}\n        {why}')
    print(f'\n{len(seen)} families, {len(data)} samples, {sum(len(v) for v in bad.values())} failures in {len(bad)} families')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
