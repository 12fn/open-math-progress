"""Floating-point implementation for examples away from bifurcations.
Inputs are positive weights and B=edge^2/(2*variance). See PROOF.md for exact ties.
No tolerance test here can decide exact transcendental equality in general.
"""
from math import log, log1p, exp, inf, sqrt, isfinite

def bisect(f, a, b, up=True):
    for _ in range(54):
        t = (a+b)/2
        if (f(t) < 0) == up:
            a = t
        else:
            b = t
    return (a+b)/2

def distance(t):
    # t - log(1+t) by series very near the fold
    if abs(t) < 1e-3:
        return t*t*(.5+t*(-1/3+t*(.25+t*(-.2+t/6))))
    return t-log1p(t)

def lower(d):
    # y solves y-1-log(y)=d. For small d, invert in the distance 1-y.
    if d <= 0:
        return 1.
    if d < .15:
        a = sqrt(2*d)
        for _ in range(6):
            a -= (distance(-a)-d)*(1-a)/a
        return 1-a
    y = exp(-d-1)
    if y == 0:
        return y
    for _ in range(8):
        y += (y-1-log(y)-d)*y/(1-y)
    return y

class Branch:
    def __init__(self, w, i):
        self.i = i
        self.d = [log(w[i]/v) for v in w]
        h = -min(self.d)
        self.a = bisect(lambda t: distance(t)-h, 0, 2*h+4) if h else 0.
    def point(self,t):
        h = distance(t)
        return [1+t if j == self.i else lower(h+d) for j,d in enumerate(self.d)]
    def S(self,t):
        return sum(self.point(t))
    def value(self,t,derivative=False):
        p = 0.
        for j,y in enumerate(self.point(t)):
            if self.i != j:
                if y >= 1:
                    return -inf if derivative else inf
                z = t/(1-y)
                p += z*y*((1-z*z) if derivative else 1)
        return p/(1+t)
    def trough(self,left):
        r = max(2.,left+1)
        while self.value(r) >= 1:
            r *= 2
        return bisect(lambda t: self.value(t)-1,left,r,False)

def solve(w,B):
    """Return all predicted locations in unit-width coordinates and extra-mode window."""
    w = list(w)
    if len(w) < 3 or any(v <= 0 or not isfinite(v) for v in w):
        raise ValueError("Supply at least three positive finite weights")
    if not isfinite(B) or B < 0:
        raise ValueError("B must be nonnegative and finite")
    if B == 0:
        return [[0.]*len(w)], None
    W = max(w)
    if not isfinite(W/min(w)):
        raise ValueError("Weight ratios exceed the floating-point range")
    k = w.count(W)
    y = [lower(log(W/v)) for v in w]
    C = sum(y)
    pair_ok = k == 2 and sum(a/(1-a) for a in y if a < 1) <= 4/3
    points = []
    if B < C or (B == C and (k == 1 or pair_ok)):
        def core(d):
            return [lower(d+log(W/v)) for v in w]
        r = 1.
        while sum(core(r)) > B:
            r *= 2
        points.append(core(bisect(lambda d:sum(core(d))-B,0,r,False)) if B<C else y)
    upper = C if k >= 2 and not pair_ok else -inf
    floor = 0.
    for i,v in enumerate(w):
        g = Branch(w,i)
        def add(a,b):
            if B > g.S(a) and (b is None or B < g.S(b)):
                x = bisect(lambda t:g.S(t)-B,a,B if b is None else b)
                points.append(g.point(x))
        if v == W and k == 1:
            peak = bisect(lambda t:g.value(t,True),0.,1.,False)
            if g.value(peak) <= 1:
                add(0.,None)
                continue
            crest = bisect(lambda t:g.value(t)-1,0.,peak)
            upper = g.S(crest)
            add(0.,crest)
            trough = g.trough(peak)
        elif v == W and pair_ok:
            add(0.,None)
            continue
        else:
            trough = g.trough(g.a)
        floor = max(floor,g.S(trough))
        add(trough,None)
    return [[u/sqrt(B) for u in x] for x in points], (floor,upper) if floor < upper else None

if __name__ == '__main__':
    import sys
    B, *w = map(float,sys.argv[1:])
    points,window = solve(w,B)
    print('modes',len(points),'open B interval for q+1 modes',window)
    for row in points:
        print(*('%.9g'%u for u in row))
