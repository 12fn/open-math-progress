"""The integer pentagon on which the two readings differ. Exact arithmetic, all real k > 1.

Written separately from check.py and from the referee's programs.
"""
from fractions import Fraction as F
from itertools import product
from math import floor, gcd

if not __debug__: raise SystemExit('Enable assertions')
P = [(0, 0, 0), (0, 2, 1), (0, 0, 2), (1, 0, 0), (1, 1, 0)]
n = len(P)
def sub(a, b): return tuple(x-y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return sum(x*y for x, y in zip(a, b))
d = [sub(P[(i+1) % n], P[i]) for i in range(n)]
print('edges', d)

# 1. The polygon is skew, no two edges are parallel, and C(P) holds.
assert dot(cross(d[0], d[1]), d[2]) != 0
assert all(any(cross(d[i], d[j])) for i in range(n) for j in range(i))
far = [(i, j) for i in range(n) for j in range(i+2, n) if (i, j) != (0, n-1)]
u = {(i, j): dot(cross(d[i], d[j]), sub(P[j], P[i])) for i, j in far}
assert all(u.values())
print('C(P) holds: signed volumes', u)

# 2. The pattern translations generate k Z^3.
unit = [d[3], sub(d[0], tuple(2*x for x in d[3])), None]
unit[2] = tuple(x+2*y for x, y in zip(d[2], unit[1]))
assert unit == [(0, 1, 0), (0, 0, 1), (1, 0, 0)]

# 3. The rule on p. 260. Lines from edges i, j meet iff u is k times a multiple of g.
bad = set()
for (i, j), v in u.items():
    g = gcd(*(dot(cross(d[i], d[j]), e) for e in d))
    m = abs(v)//g; assert abs(v) % g == 0
    print('edges', (i, j), 'content', m)
    bad |= {F(m, s) for s in range(1, m)}
print('scales that break the rule on p. 260:', *sorted(bad))

# 4. The crossing X_s of L_0 with L_1 + s k (0,1,0), and the scales at which it is a translated vertex.
def crossing(s, k):
    # L_0 = t (0,2,1); L_1 + s k (0,1,0) = {x = 0, y + 2 z = 4 + s k}
    q = tuple(a+s*k*b for a, b in zip(P[1], d[3]))
    N = cross(d[0], d[1]); w = sub(q, P[0])
    t = F(dot(cross(w, d[1]), N))/dot(N, N)
    x = tuple(t*c for c in d[0])
    assert not any(cross(sub(x, q), d[1])) and x == (0, 2+F(s*k)/2, 1+F(s*k)/4)
    return x
def covered(s):
    """All real k > 1 with X_s in p + k Z^3 for some vertex p. With v = 1/k in (0,1) each
    coordinate asks that a v + b be an integer, where X_s - p = a + k b."""
    good, b = set(), (F(0), F(s, 2), F(s, 4))
    for p in P:
        a = sub((0, 2, 1), p)
        if not any(a):
            assert any(x.denominator > 1 for x in b); continue
        c = next(i for i in range(3) if a[i])
        lo, hi = sorted((b[c], b[c]+a[c]))
        for z in range(floor(lo)-1, floor(hi)+2):
            v = (z-b[c])/a[c]
            if 0 < v < 1 and all((x*v+y).denominator == 1 for x, y in zip(a, b)): good.add(1/v)
    return good
one, two = covered(1), covered(2)
print('X_1 is a translated vertex only for k in', *sorted(one))
print('X_2 is a translated vertex only for k in', *sorted(two))
assert one == {F(4, 3), 4} and two == {2} and not one & two
assert one <= bad

# 5. Direct test of the definitions at sample scales, with no use of the formulas above.
def is_vertex(x, k): return any(all((F(c)/k).denominator == 1 for c in sub(x, p)) for p in P)
def breaks_rule(k, R=4):
    for i, j in far:
        N = cross(d[i], d[j]); w = sub(P[j], P[i])
        for g in product(range(-R, R+1), repeat=3):
            if dot(N, tuple(a+k*b for a, b in zip(w, g))) == 0: return True
    return False
tested = sorted({F(a, b) for b in range(1, 7) for a in range(b+1, 8*b+1)})
for k in tested:
    assert breaks_rule(k) == (k in bad)
    assert is_vertex(crossing(1, k), k) == (k in one) and is_vertex(crossing(2, k), k) == (k in two)
    assert not (is_vertex(crossing(1, k), k) and is_vertex(crossing(2, k), k))
print(len(tested), 'rational scales tested directly; no scale passes both tests')
