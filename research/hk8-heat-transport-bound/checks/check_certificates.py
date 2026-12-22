#!/usr/bin/env python3
"""Standalone exact checker (Python standard library only, rational arithmetic).

For each (k, R, sigma) it checks two things straight from the ODE.
 UPPER: with the listed quadratic V, the polynomial S = U - Phi - f.grad V has degree 2 and its
        9x9 Gram matrix in (1, x) is positive semidefinite. So U is a valid quadratic-V bound.
 LOWER: the listed linear functional L on polynomials of degree <= 3 has L(1) = 1,
        L(f.grad v) = 0 for all 44 monomials v of degree 1 or 2 (no symmetry assumed), and a
        positive semidefinite 9x9 moment matrix. So every quadratic-V bound is >= L(Phi).
Then it compares both with the closed formula (root of the quartic), computed in 80-digit decimals.
Unlisted entries are zero."""
import json, sys
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
getcontext().prec = 80
N = ['p11', 'p01', 'p12', 't11', 't02', 't12', 'p03', 't04']
IX = {n: i for i, n in enumerate(N)}
GAP = F(1, 10**8)

def key(s):
    return () if s == '1' else tuple(sorted(IX[n] for n in s.split('*')))
def field(k, R, sg):
    x = k*k; A = x+1; B = x+4; h = F(1, 2)
    def P(**kw): return {key(a.replace('_', '*')): F(b) for a, b in kw.items()}
    return [
      P(p11=-sg*A, t11=sg*k/A, p01_p12=k*h*(x+3)/A, p12_p03=-3*k*h*(x-5)/A),
      P(p01=-sg, p11_p12=-F(3, 4)*k),
      P(p12=-sg*B, t12=-sg*k/B, p11_p01=-h*k**3/B, p11_p03=3*k*h*(x-8)/B),
      P(t11=-A, p11=R*k, p11_t02=-k, p01_t12=-k*h, t12_p03=3*k*h),
      P(t02=-4, p11_t11=k*h),
      P(t12=-B, p12=-R*k, p01_t11=k*h, p03_t11=-3*k*h, p12_t04=2*k),
      P(p03=-9*sg, p11_p12=k/4),
      P(t04=-16, p12_t12=-k)]
def fgrad(f, V):
    out = {}
    for mo, c in V.items():
        for j in range(len(mo)):
            rest = mo[:j]+mo[j+1:]
            for m2, c2 in f[mo[j]].items():
                t = tuple(sorted(rest+m2)); out[t] = out.get(t, F(0))+c*c2
    return {t: c for t, c in out.items() if c != 0}
def psd(M):
    """Exact test by symmetric elimination."""
    M = [r[:] for r in M]; n = len(M); left = list(range(n))
    while left:
        if any(M[i][i] < 0 for i in left): return False
        p = next((i for i in left if M[i][i] > 0), None)
        if p is None: return all(M[i][j] == 0 for i in left for j in left)
        left.remove(p)
        for i in left:
            if M[i][p] != 0:
                q = M[i][p]/M[p][p]
                for j in left: M[i][j] -= q*M[p][j]
    return True
def matrix(coef, gram):
    M = [[F(0)]*9 for _ in range(9)]
    for i in range(9):
        for j in range(9):
            mo = tuple(sorted(([] if i == 0 else [i-1])+([] if j == 0 else [j-1])))
            c = coef.get(mo, F(0))
            M[i][j] = c/2 if gram and i != j else c
    return M
def formula(k, R):
    d = lambda z: D(z.numerator)/D(z.denominator)
    x = k*k; r = d((5*x-4)/(5*x+11)).sqrt(); L1 = (x+1)**3/x; rho = d(((x+4)/(x+1))**3).sqrt(); l = d(L1/R)
    def q(m): return ((l*rho*(rho+2*r-r*r*rho)-2)*m**4+2*(l*(r*r+2*r*rho-rho*rho)-2*r*r)*m**3
        +(2*(1-r**4)-l*(rho-r)*(r**3+3*r*r*rho+3*r+rho))*m*m+2*r*r*(2-l*(rho*rho+2*r*rho-r*r))*m
        +r*r*(2*r*r-l*(r*r+2*r*rho-1)))
    lo, hi = D(0), D(1)
    if not q(lo) > 0 > q(hi): raise ValueError('outside the regime')
    for _ in range(230):
        mid = (lo+hi)/2
        if q(mid) > 0: lo = mid
        else: hi = mid
    m = lo
    return F(1+2*(1+m)/(1+m*m)*(1+m-l*(r+m*rho)**2/(r*r+m)))
def in_regime(k, R):
    x = k*k
    if not (k > 0 and 30*x**3+144*x**2+90*x-267 > 0): return False
    L1 = (x+1)**3/x; L2 = (x+4)**3/x                     # R + 15 L1/(2(5x-4)) > sqrt(...)
    return R > 0 and (R+F(15, 2)*L1/(5*x-4))**2 > (11+5*x)/(5*x-4)*L1*L2
def check(c):
    """Return (True, upper, lower) or (False, reason, None)."""
    k, R, sg, U = (F(c[n]) for n in ('k', 'R', 'sigma', 'U'))
    if sg <= 0 or not in_regime(k, R): return False, 'parameters', None
    f = field(k, R, sg)
    V = {key(a): F(b) for a, b in c['V'].items()}
    if any(len(m) not in (1, 2) for m in V): return False, 'V degree', None
    S = {t: -v for t, v in fgrad(f, V).items()}
    for mo, v in ((key('1'), U-1), (key('t02'), -2/R), (key('t04'), -4/R)): S[mo] = S.get(mo, F(0))+v
    if any(len(m) > 2 and v != 0 for m, v in S.items()): return False, 'cubic terms', None
    if not psd(matrix(S, True)): return False, 'S not SOS', None
    L = {key(a): F(b) for a, b in c['moments'].items()}
    if L.get((), 0) != 1: return False, 'L(1)', None
    mons = [(i,) for i in range(8)]+[(i, j) for i in range(8) for j in range(i, 8)]
    for mo in mons:
        if sum(v*L.get(t, 0) for t, v in fgrad(f, {mo: F(1)}).items()) != 0: return False, f'L(f.grad v), v={mo}', None
    if not psd(matrix(L, False)): return False, 'moment matrix', None
    low = 1+(2*L.get(key('t02'), 0)+4*L.get(key('t04'), 0))/R
    if not 0 <= U-low <= GAP: return False, f'gap {float(U-low)}', None
    v = formula(k, R)
    if not low-F(1, 10**60) <= v <= U+F(1, 10**60): return False, 'formula outside bracket', None
    return True, U, low
if __name__ == '__main__':
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    paths = sys.argv[1:] or [os.path.join(here, f'certificates-{i}.json') for i in (1, 2)]
    cs = [c for p in paths for c in json.load(open(p))]; worst = F(0); bad = 0
    for c in cs:
        ok, a, b = check(c)
        if ok: worst = max(worst, a-b)
        else: bad += 1; print('REJECTED', c['k'], c['R'], c['sigma'], a)
    print(f"{len(cs)-bad} accepted, {bad} rejected, largest upper-lower gap {float(worst):.2e}")
    c = cs[-1]; ok, a, b = check(c)
    if ok: print(f"last one: k={c['k']} R={c['R']} sigma={c['sigma']}  optimum in [{float(b):.13f}, {float(a):.13f}]")
    sys.exit(1 if bad or not cs else 0)
