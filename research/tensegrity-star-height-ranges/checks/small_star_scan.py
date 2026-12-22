"""Numerical scan for three ranges, all indivisible stars up to a given n, outward offsets.

The number of ranges can only change with g where the discriminant of the sextic of proof.md section 3
vanishes. The program finds those values in high precision and counts roots at one point between each two.
Not a proof: root finding is not certified. Usage: python3 checks/small_star_scan.py [largest n, default 30]"""
import sys
from math import gcd
import sympy as sp
from mpmath import mp, mpf, polyroots, sin, pi, sqrt
mp.dps = 80
K, U, a, b = sp.symbols('K U a b')
d = 1-a
P = sp.Poly(a*(U*(K-1)+2*K*d)*(U*(K+1)+2*K*(K**2-d))-b*(K**2-1)*((U-d*K)**2-a*K**2*(K**2-d)), K)
sextic = [sp.lambdify((a, b, U), z, 'mpmath') for z in P.all_coeffs()]
factors = [f for f, _ in sp.factor_list(sp.discriminant(P, K))[1] if sp.degree(f, U) > 0]
factors = [[sp.lambdify((a, b), z, 'mpmath') for z in sp.Poly(f, U).all_coeffs()] for f in factors]


def positive(coeffs, above):
    while abs(coeffs[0]) < mpf(10)**-60:
        coeffs = coeffs[1:]
    if len(coeffs) < 2:
        return []
    r = polyroots(coeffs, maxsteps=3000, extraprec=600)
    return sorted(z.real for z in r if abs(z.imag) < mpf(10)**-25 and z.real > above)


top = int(sys.argv[1]) if len(sys.argv) > 1 else 30
none = 0
for n in range(3, top+1):
    for v in range(1, n//2+1):
        if gcd(n, v) > 1 or 2*v == n-1:    # the second case has a = b and never a gap
            continue
        A, B = sin(pi*v/n)**2, sin(pi*(n//2)/n)**2
        us = sorted(u for f in factors for u in positive([z(A, B) for z in f], 0))
        between = [us[0]/2]+[(p+q)/2 for p, q in zip(us, us[1:])]+[us[-1]*2]
        count = [len(positive([z(A, B, u) for z in sextic], 1)) for u in between]
        three = [i for i, k in enumerate(count) if k == 4]
        none += not three
        for i in three:
            print('n=%d v=%d: three ranges for %s < g < %s' % (
                n, v, *(mp.nstr(sqrt((1-A)/us[j]), 6) for j in (i, i-1))))
print('OK  scan up to n =', top, '. Stars without three ranges:', none)
