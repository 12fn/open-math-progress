"""The worst drawers for shoes drawn left, right, left, ...: the table in README.md. Needs numpy. Usage: shoe_table.py
A drawer has one special colour with share x and n others with share (1-x)/n each (Theorem 1 of shoes-every-n.md says that the
worst drawer has this shape). The first match is followed draw by draw from the definition, on the state (which side has a special
shoe, number a of ordinary colours seen left, number b seen right; before the first match no colour is on both sides).
Floating point: these are numbers, not theorems. That the best x is unique is not proved, so a grid is searched first."""
import sys
if not __debug__: sys.exit("do not use python -O: the checks are assertions")
if len(sys.argv) != 1: sys.exit("usage: shoe_table.py")
import numpy as np

def method1(n, x): return x*x/(x*x+(1-x)**2/n)

def method2(n, x):                     # chance that the first match has the special colour
    y = (1-x)/n
    m = min(n, int(9*n**.5)+9)         # more than m colours on a side before the first match: chance below 1e-12
    a = np.arange(m+1.)[:, None]       # colours on the side that draws
    fresh = np.maximum(n-a-a.T, 0)*y
    none, here, there = (np.zeros((m+1, m+1)) for _ in range(3))   # nobody, this side, the other side has a special shoe
    none[0, 0] = 1; hit = lost = 0.0
    while none.sum()+here.sum()+there.sum() > 1e-14:
        hit += x*there.sum()
        out = []
        for w, special in ((none, 0), (here, x*(none+here)), (there, 0)):
            v = w*a*y+special          # a colour this side has already, or a special shoe
            f = w*fresh
            v[1:] += f[:-1]; lost += f[-1].sum()
            out.append(v.T)            # the sides change places
        none, there, here = out
    assert lost < 1e-12
    return hit

def worst(n):
    f = lambda x: method1(n, x)-method2(n, x)
    g = [k/((n+1)**.5) for k in np.arange(.2, 6, .2)]
    g = [x for x in g if 1/(n+1) <= x < 1]+[1/(n+1), .999]
    g.sort(); v = [f(x) for x in g]; i = int(np.argmax(v))
    lo, hi = g[max(i-1, 0)], g[min(i+1, len(g)-1)]
    r = (5**.5-1)/2; p, q = hi-r*(hi-lo), lo+r*(hi-lo); fp, fq = f(p), f(q)
    while hi-lo > 1e-7:
        if fp < fq: lo, p, fp = p, q, fq; q = lo+r*(hi-lo); fq = f(q)
        else: hi, q, fq = q, p, fp; p = hi-r*(hi-lo); fp = f(p)
    x = (lo+hi)/2
    return "%.5f %.5f %.5f %.5f" % (x, method1(n, x), method2(n, x), f(x))

want = {1: "0.68832 0.82985 0.79119 0.03866", 2: "0.56604 0.77287 0.70588 0.06698", 9: "0.34812 0.71963 0.59734 0.12229",
        99: "0.13489 0.70647 0.53375 0.17271", 999: "0.04692 0.70770 0.51686 0.19085"}
done = 0
print("colours  share x  method1 method2 error (shoes in turn)")
for n in want:
    s = worst(n); print("%7d  %s" % (n+1, s), flush=True)
    assert s == want[n], (n, s, want[n]); done += 1
assert done == 5
print("ALL OK")
