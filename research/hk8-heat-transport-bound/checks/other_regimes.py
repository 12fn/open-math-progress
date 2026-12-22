#!/usr/bin/env python3
"""Exact tests of explicit quadratic V in the three regimes outside the main theorem (proof.md, section 8).
Python standard library only, rational arithmetic, no code shared with the other checks.

The model is typed in from Eq. (10) of the paper (arXiv v2, p. 6). S = U - Phi - f.grad V is expanded,
its terms of degree 3 must vanish, and its symmetric 9x9 Gram matrix M must be positive semidefinite.
A real symmetric matrix is positive semidefinite exactly when all coefficients e_1, ..., e_9 of
det(t + M) are nonnegative. They are computed by the Faddeev-LeVerrier recursion."""
import sys
from fractions import Fraction as F
from math import isqrt

NAMES = 'p11 p01 p12 t11 t02 t12 p03 t04'.split()

def model(k, s, R):
    a, b = k*k + 1, k*k + 4
    text = {
      'p11': {'p11': -s*a, 't11': s*k/a, 'p01 p12': k/2*(k*k+3)/a, 'p12 p03': -3*k/2*(k*k-5)/a},
      'p01': {'p01': -s, 'p11 p12': -3*k/4},
      'p12': {'p12': -s*b, 't12': -s*k/b, 'p11 p01': -k**3/b/2, 'p11 p03': 3*k/2*(k*k-8)/b},
      't11': {'t11': -a, 'p11': R*k, 'p11 t02': -k, 'p01 t12': -k/2, 't12 p03': 3*k/2},
      't02': {'t02': F(-4), 'p11 t11': k/2},
      't12': {'t12': -b, 'p12': -R*k, 'p01 t11': k/2, 'p03 t11': -3*k/2, 'p12 t04': 2*k},
      'p03': {'p03': -9*s, 'p11 p12': k/4},
      't04': {'t04': F(-16), 'p12 t12': -k}}
    return {v: {tuple(sorted(m.split())): c for m, c in e.items()} for v, e in text.items()}

def esses(k, s, R, U, V):
    """S as a dictionary from sorted tuples of variable names to coefficients"""
    f = model(k, s, R)
    S = {(): U - 1, ('t02',): -2/R, ('t04',): -4/R}
    for mono, c in V.items():
        names = mono.split()
        for i, v in enumerate(names):
            for m, d in f[v].items():
                key = tuple(sorted(names[:i] + names[i+1:] + list(m)))
                S[key] = S.get(key, F(0)) - c*d
    return {m: c for m, c in S.items() if c}

def certifies(k, s, R, U, V):
    S = esses(k, s, R, U, V)
    if any(len(m) > 2 for m in S): return False
    base = [None] + NAMES
    M = [[F(0)]*9 for _ in range(9)]
    for i, u in enumerate(base):
        for j, v in enumerate(base):
            c = S.get(tuple(sorted(w for w in (u, v) if w)), F(0))
            M[i][j] = c if i == j else c/2
    # e_j = (1/j) sum_i (-1)^(i-1) e_(j-i) trace(M^i), run through the matrix recursion
    N = [[F(i == j) for j in range(9)] for i in range(9)]; e = F(1)
    for j in range(1, 10):
        N = [[sum(M[a][c]*N[c][b] for c in range(9) if M[a][c]) for b in range(9)] for a in range(9)]
        e = sum(N[i][i] for i in range(9))/j
        if e < 0: return False
        N = [[(e if a == b else 0) - N[a][b] for b in range(9)] for a in range(9)]
    return True

def V_of(k, s, c1, c2, c3, c5, c8, c9):
    """the paper's form (40) with the relations (41)"""
    x = k*k; p, q = c3/(x+1), c5/(x+4)
    return {'t02': c1, 't04': c2, 'p11 p11': c3, 'p12 p12': c5, 't11 t11': c8, 't12 t12': c8,
            't02 t02': 2*c8, 't04 t04': 2*c8, 'p01 p03': c9,
            'p01 p01': (c9 + 4*(x+3)*p - 4*x*q)/6, 'p03 p03': F(3, 2)*(c9 + 4*(x-5)*p - 4*(x-8)*q)}

def levels(k): x = k*k; return (x+1)**3/x, (x+4)**3/x
def small_k(k): x = k*k; L1, L2 = levels(k); return (5*x+11)*L1 >= (5*x-4)*L2      # k <= k'

def c3_c5_c9(k, s, c8):
    x = k*k; A, B = x+1, x+4; L1, L2 = levels(k); c3 = A*L1*c8/s
    if small_k(k):                                                               # v = 1
        c5 = B*L2*c8/s
        al = 4*(x+3)*c3/A - 4*x*c5/B; be = 4*(x-5)*c3/A - 4*(x-8)*c5/B
        return c3, c5, 9*(al+be)/32
    c5 = (5*x+11)*B/((5*x-4)*A)*c3                                               # v = 1/(r rho)
    return c3, c5, 108*c5/(B*(5*x+11))

def root(z):
    n, d = isqrt(z.numerator), isqrt(z.denominator)
    return F(n, d) if n*n == z.numerator and d*d == z.denominator else None

bad = 0
def report(text, good):
    global bad
    print(('ok    ' if good else 'FAIL  ') + text); bad += not good

KS = [F(1, 10), F(1, 2), F(3, 4), F(1), F(1003, 1000), F(101, 100), F(5, 4), F(2), F(9, 4), F(4), F(12)]
SIGMAS = [F(1, 20), F(1), F(7), F(300)]

# 1. R < L1: U = 1 is attained (fix F3 of the referee report)
n = small = 0; ok = True; rejected = True
for i, k in enumerate(KS):
    L1, L2 = levels(k)
    for j, part in enumerate((F(1, 100), F(1, 2), F(9, 10), F(999, 1000))):
        s = SIGMAS[(i+j) % 4]; R = part*L1; c8 = 1/(8*R*(L1-R)); c3, c5, c9 = c3_c5_c9(k, s, c8)
        good = V_of(k, s, 1/(2*R), 1/(4*R), c3, c5, c8, c9)
        ok &= certifies(k, s, R, F(1), good); n += 1; small += small_k(k)
        rejected &= not certifies(k, s, R, F(1) - F(1, 10**9), good)
        c3, c5, c9 = c3_c5_c9(k, s, c8*F(999, 1000))
        rejected &= not certifies(k, s, R, F(1), V_of(k, s, 1/(2*R), 1/(4*R), c3, c5, c8*F(999, 1000), c9))
        rejected &= not certifies(k, s, R, F(1), dict(good, **{'p01 p03': 2*good['p01 p03']}))
        rejected &= not certifies(k, s, R, F(1), dict(good, **{'p11 t11': F(1, 10**6)}))
report(f"R < L1: the V of proof.md, 8(e), certifies U = 1 at {n} points ({small} with k <= k')", ok)
report(f"R < L1: four damaged versions fail at every one of the {n} points", rejected)

# 2. R = L1: values above 1 as close as we like, but not 1 with this family
n = 0; ok = True
for i, k in enumerate(KS):
    R = levels(k)[0]; s = SIGMAS[i % 4]
    for j in (4, 8):
        c8 = F(10**j)/R**2; c3, c5, c9 = c3_c5_c9(k, s, c8); V = V_of(k, s, F(0), 1/(4*R), c3, c5, c8, c9)
        U = 1 + 1/(16*R*R*c8); n += 1
        ok &= certifies(k, s, R, U, V) and not certifies(k, s, R, 1 + (U-1)*F(999, 1000), V)
report(f"R = L1: U = 1 + 1/(16 R^2 c8) is certified in {n} cases, with U - 1 down to {float(F(1, 16*10**8)):.1e}", ok)

# 3. L1 < R <= R': U = 3 - 2 L1/R with the coefficients (48) and explicit c5, c9
n = 0; ok = True; rejected = True
for i, k in enumerate(KS):
    x = k*k; L1, L2 = levels(k); s = SIGMAS[i % 4]
    if small_k(k): top = (L1+L2)/2
    else:                                   # rational number just below R'
        z = (5*x+11)*L1*L2/(5*x-4); top = F(isqrt(int(z*10**24)), 10**12) - 15*L1/(2*(5*x-4))
    assert top > L1
    for part in (F(1, 50), F(1, 2), F(1)):
        R = L1 + part*(top-L1); c8 = 1/(8*R*(R-L1)); c3, c5, c9 = c3_c5_c9(k, s, c8)
        ok &= certifies(k, s, R, 3 - 2*L1/R, V_of(k, s, -1/(2*R), 1/(4*R), c3, c5, c8, c9)); n += 1
    R = top*F(1001, 1000); c8 = 1/(8*R*(R-L1)); c3, c5, c9 = c3_c5_c9(k, s, c8)
    rejected &= not certifies(k, s, R, 3 - 2*L1/R, V_of(k, s, -1/(2*R), 1/(4*R), c3, c5, c8, c9))
report(f"L1 < R <= R': U = 3 - 2 L1/R is certified at {n} points, up to R' (within 1e-9 of it when k > k')", ok)
report("  and the same V fails 0.1 percent above R'", rejected)

# 4. k <= k', R > R': the bound (49), at points where its square root is rational
n = 0; ok = True; rejected = True
for i, k in enumerate(q for q in KS if small_k(q)):
    L1, L2 = levels(k); d = L2 - L1; s = SIGMAS[i % 4]
    for t in (F(11, 10), F(2), F(9)):       # P0 + Q0 = d (t^2-1)/(2t) makes 2(P0^2+Q0^2) a square
        R = (L1 + L2 + d*(t*t-1)/(2*t))/2; P0, Q0 = R-L1, R-L2
        rt = root(2*(P0**2 + Q0**2)); assert rt and R > (L1+L2)/2
        c8 = 1/(4*R*rt); U = 1 + (P0 + Q0 + rt)/R; c3, c5, c9 = c3_c5_c9(k, s, c8)
        V = V_of(k, s, -4*P0*c8, -2*Q0*c8, c3, c5, c8, c9); n += 1
        ok &= certifies(k, s, R, U, V)
        rejected &= not certifies(k, s, R, U - F(1, 10**9), V)
report(f"k <= k', R > R': the bound (49) itself is certified at {n} points", ok)
report("  and a value smaller by 1e-9 is not", rejected)
print('failures:', bad); sys.exit(1 if bad else 0)
