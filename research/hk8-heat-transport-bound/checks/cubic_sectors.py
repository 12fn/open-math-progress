#!/usr/bin/env python3
"""Which quadratic V cancel the cubic terms of f.grad V, with no symmetry assumed? (proof.md, section 9)
Needs sympy. The answer covers every k > 0: Gaussian elimination over Q(x), x = k^2, uses only pivots
without a root in x > 0. When no such pivot is left, the remaining entries are printed.
sigma and R do not enter, because they multiply only linear terms of the model."""
import sys
from sympy import symbols, Rational as Q, cancel, fraction, Poly, gcd, factor, sqrt, simplify
x = symbols('x'); A, B = x + 1, x + 4
NAMES = 'p11 p01 p12 t11 t02 t12 p03 t04'.split()
# quadratic part of the paper's Eq. (10), divided by k
N = {'p11': {'p01 p12': (x+3)/(2*A), 'p12 p03': -3*(x-5)/(2*A)}, 'p01': {'p11 p12': -Q(3, 4)},
     'p12': {'p11 p01': -x/(2*B), 'p11 p03': 3*(x-8)/(2*B)},
     't11': {'p11 t02': -1, 'p01 t12': -Q(1, 2), 't12 p03': Q(3, 2)}, 't02': {'p11 t11': Q(1, 2)},
     't12': {'p01 t11': Q(1, 2), 'p03 t11': -Q(3, 2), 'p12 t04': 2}, 'p03': {'p11 p12': Q(1, 4)},
     't04': {'p12 t12': -1}}
SIGN = dict(zip(NAMES, [(1,-1), (-1,1), (-1,-1), (1,-1), (1,1), (-1,-1), (-1,1), (1,1)]))

def sector(u, v): return tuple(a*b for a, b in zip(SIGN[u], SIGN[v]))
def never_zero(e):
    """no zero and no pole for x > 0"""
    if e == 0: return False
    return all(Poly(p, x).count_roots(0, None) == (1 if Poly(p, x).eval(0) == 0 else 0) if p.has(x) else True
               for p in fraction(e))

groups = {}
for i, u in enumerate(NAMES):
    for v in NAMES[i:]: groups.setdefault(sector(u, v), []).append((u, v))
bad = 0
for sec, mons in sorted(groups.items(), reverse=True):
    rows = {}
    for col, (u, v) in enumerate(mons):
        for a, b in ((u, v), (v, u)):
            for m, c in N[a].items():
                rows.setdefault(tuple(sorted(m.split() + [b])), [Q(0)]*len(mons))[col] += c
    M = [[cancel(c) for c in r] for r in rows.values()]
    used = []
    while True:
        pick = next(((r, c) for r in range(len(M)) for c in range(len(mons)) if c not in used and never_zero(M[r][c])), None)
        if pick is None: break
        r, c = pick; piv = M.pop(r); used.append(c)
        M = [[cancel(y - row[c]/piv[c]*z) for y, z in zip(row, piv)] for row in M]
    left = [cancel(c) for row in M for c in row if c != 0]
    free = [' '.join(m) for i, m in enumerate(mons) if i not in used]
    if not left:
        print(f"sector {sec}: {len(mons)} coefficients, solution space of dimension {len(free)} for every k > 0")
        bad += len(free) != (4 if sec == (1, 1) else 0) or sec == (-1, 1)   # this sector must show the exception
    else:
        g = 0
        for e in left: g = gcd(g, fraction(e)[0])
        print(f"sector {sec}: {len(mons)} coefficients, dimension 0 unless {factor(g)} = 0, then {len(free)}")
        ok = sec == (-1, 1) and len(free) == 1 and Poly(g, x).monic() == Poly(17*x**2 + 40*x - 4, x).monic()
        ok = ok and Poly(g, x).count_roots(0, None) == 1
        x0 = (-20 + 6*sqrt(13))/17
        ok = ok and simplify(17*x0**2 + 40*x0 - 4) == 0
        print(f"   the only such k > 0 has k^2 = (6 sqrt(13) - 20)/17, k = {float(sqrt(x0)):.5f}")
        bad += not ok
print('failures:', bad); sys.exit(1 if bad else 0)
