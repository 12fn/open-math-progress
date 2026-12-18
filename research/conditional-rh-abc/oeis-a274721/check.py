#!/usr/bin/env python3
"""Checks for A274721 under explicit abc (not part of the Lean proof).
1. The integer facts used: 8*5^14 <= 7*17^8, 10*7^18 <= 8^18, 8*17^8 <= 10^11, 18*5000011 <= 105000001.
2. Size of the admissible constant: log10 of (17^8/5^14)^n / (8*17^8) at n = 105000001.
3. Direct check of the conjecture for small n (2..NS): a(n) in {r(n), 5^n - r(n)}.
4. Known abc triples of highest quality: smallest K with c^5 < K rad^8, i.e. the hypothesis ABC85 K
   is not refuted by them for K >= 5; kappa = c / rad^(8/5).
"""
from fractions import Fraction
import math
print("1.", 8*5**14 <= 7*17**8, 10*7**18 <= 8**18, 8*17**8 <= 10**11, 18*5000011 <= 105000001)
n = 105000001
print("2. log10 K_max(n=105000001) = %.1f ; K=10^5000000 allowed: %s" %
      (n*(8*math.log10(17)-14*math.log10(5)) - math.log10(8*17**8),
       n*(8*math.log10(17)-14*math.log10(5)) - math.log10(8*17**8) > 5000000))
def maxexp(m):
    best = 0; d = 2
    while d*d <= m:
        e = 0
        while m % d == 0: m //= d; e += 1
        best = max(best, e); d += 1 if d == 2 else 2
    if m > 1: best = max(best, 1)
    return best
NS = 6
for nn in range(2, NS+1):
    r = next(k for k in range(5**nn) if (k*k+1) % 5**nn == 0)
    a = next(k for k in range(5**nn+1) if maxexp(k*k+1) == nn)
    print("3. n=%d r=%d 5^n-r=%d a=%d ok=%s" % (nn, r, 5**nn-r, a, a in (r, 5**nn-r)))
def rad(m):
    r = 1; d = 2
    while d*d <= m:
        if m % d == 0:
            r *= d
            while m % d == 0: m //= d
        d += 1
    return r*m if m > 1 else r
triples = [(2, 3**10*109, 23**5), (11**2, 3**2*5**6*7**3, 2**21*23), (19*1307, 7*29**2*31**8, 2**8*3**22*5**4),
           (283, 5**11*13**2, 2**8*3**8*17**3), (1, 2*3**7, 5**4*7)]
for a,b,c in triples:
    assert a+b == c and math.gcd(a,b) == 1
    R = rad(a)*rad(b)*rad(c)
    print("4. c=%d rad=%d quality=%.4f kappa=c/rad^1.6=%.3f  min K=%d" %
          (c, R, math.log(c)/math.log(R), c/R**1.6, c**5//R**8 + 1))
