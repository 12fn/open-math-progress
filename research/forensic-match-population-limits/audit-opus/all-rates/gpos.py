"""Prove 0 < bound - F (and dF/dN > 0) by positivity of coefficients after q=1/(1+s), D=D0+x."""
import sys, pickle
import flint
from math import comb
ctx = flint.fmpz_mpoly_ctx.get(('q', 'c'), 'degrevlex')
c2 = flint.fmpz_mpoly_ctx.get(('s', 'x'), 'degrevlex'); s, x = c2.gens()
def parse(t):
    q, c = ctx.gens(); return eval(t.replace('^', '**'), {'q': q, 'c': c, '__builtins__': {}}) if len(t) < 200 else fast(t)
def fast(t):
    d = {}
    for m in t.replace(' - ', ' + -').split(' + '):
        sg = 1
        if m[0] == '-': sg, m = -1, m[1:]
        a, i, j = 1, 0, 0
        for f in m.split('*'):
            b, _, e = f.partition('^'); e = int(e or 1)
            if b == 'q': i += e
            elif b == 'c': j += e
            else: a *= int(b)
        d[i, j] = sg*a
    return ctx.from_dict(d)
def shift(P, D0, dq, dc):
    """P(q,c) -> (1+s)^dq D^dc P(1/(1+s), 1/D), D = D0+x"""
    out = {}
    for (i, j), a in P.to_dict().items():
        i, j = int(i), int(j); a = int(a)
        for k in range(dc-j+1):
            b = a*comb(dc-j, k)*D0**(dc-j-k)
            out[i, k] = out.get((i, k), 0)+b
    res = {}
    for (i, k), b in out.items():
        if b:
            for l in range(dq-i+1): res[l, k] = res.get((l, k), 0)+b*comb(dq-i, l)
    return {e: v for e, v in res.items() if v}
def signs(P, D0, what):
    dq, dc = map(int, P.degrees()); r = shift(P, D0, dq, dc)
    p = sum(v > 0 for v in r.values()); n = len(r)-p
    print(' ', what, 'D0', D0, 'terms', len(r), 'positive', p, 'negative', n, flush=True)
    return r, p, n
def prove(num, den, bound, D0, mono=True):
    g = num.gcd(den); num, den = num//g, den//g
    a = signs(den, D0, 'denominator'); b = signs(bound*den-num, D0, 'bound*den-num')
    ok = (a[1] == 0 or a[2] == 0) and (b[1] == 0 or b[2] == 0) and ((a[1] > 0) == (b[1] > 0))
    # strict at x=0 requires a term free of x; at x>0 any term suffices
    ok &= any(e[1] == 0 for e in a[0]) and any(e[1] == 0 for e in b[0])
    print('  => F <', bound, 'for all D >=', D0, ':', ok, flush=True)
    if mono:
        w = num.derivative(1)*den-num*den.derivative(1)      # dF/dc * den^2
        r = signs(w, D0, 'den^2 dF/dc'); print('  => F strictly increasing in N for D >=', D0, ':', r[1] == 0, flush=True)
    return ok
if __name__ == '__main__':
    d = pickle.load(open(sys.argv[1], 'rb')); n, e = map(fast, d['F'])
    for D0 in map(int, sys.argv[3:]): prove(n, e, int(sys.argv[2]), D0)
