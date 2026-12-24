"""The finite numerical facts in the proof of Theorem H: one server at centre i (proof.md, section 10.6) and 40 or more
servers (section 10.8).  Exact fractions, except for the last comparison with an exponential, which has a wide margin."""
import sys
from fractions import Fraction as F
from math import exp
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
# --- one server: e = 0, b = 2..11
SQRT2 = F(141, 100); assert SQRT2**2 < 2
low = 9; high = 0
for b in range(2, 12):
    om = [F(1)]
    for i in range(1, b): om.append(om[-1] * F(b - i, b))          # omega_0..omega_{b-1}
    P1 = sum(om[j] / 2**j for j in range(1, b)); W1 = sum(om[1:]); eta = F(b, b + 1)
    Q = 1 + sum((i + 2) * om[i] / F(2**(i + 1)) for i in range(1, b))
    assert Q >= b * (1 - P1) / 2, ("Q", b)
    left = (1 - P1) * (2 + eta + W1) / 2; right = (1 + SQRT2) * eta; assert left < right, ("X_0", b)
    low = min(low, Q - b * (1 - P1) / 2); high = max(high, left / right)
print("one server, b = 2 to 11: smallest Q - d(1-P) = %.4f, largest X_0/((1+sqrt 2) eta) = %.4f" % (low, high))
assert low == F(5, 8) and F(739, 1000) < high < F(740, 1000)
# --- 40 or more servers, d = 2..60: xi = (d-3/2)/(5/4), and lam(a+1)/b < 41/78
BETA = F(41, 78); assert BETA == F(41, 2 * 39)
m1 = m2 = 9
for d in range(2, 61):
    xi = (F(d) - F(3, 2)) / F(5, 4)
    below = F(0); t = F(1)
    for i in range(d): t *= (d - i) / xi; below += t
    k = 0; t = F(1); above1 = above0 = F(0); r = min(xi / d, BETA)
    while True:                                                     # until the ratio is constant, then the exact tail
        k += 1; q = max(xi / (d + k), r); assert k < 200
        if q == r:                                                  # ratio r from term k on: sum_{l>=1} (k-1+l) t r^l
            above0 += t * r / (1 - r); above1 += t * ((k - 1) * r / (1 - r) + r / (1 - r)**2); break
        t *= q; above0 += t; above1 += k * t
        t = F(t.numerator * 2**200 // t.denominator + 1, 2**200)    # rounded up, keeps the numbers short
    assert below > above1, ("P1", d, float(below), float(above1)); m1 = min(m1, float(below / above1))
    prob = float(below / (below + 1 + above0)); a = max(40., float(xi) / 1.591)
    need = exp(-.9876 * (.9125 - .2988 * float(xi) / a))
    assert prob > need + .01, ("probability", d, prob, need); m2 = min(m2, prob - need)
# --- d >= 60: lower bound of the first 14 terms below d
t = F(1); tot = F(0)
for i in range(14): t *= F(5, 4) if i < 2 else F(5, 4) * F(60 - i) / (60 - F(3, 2)); tot += t
assert tot > 20
print("40 or more servers: d = 2 to 60, smallest ratio below/above %.4f, smallest margin of the probability %.4f" % (m1, m2))
print("                    d >= 60, the first 14 terms below d add up to at least %.2f" % tot)
assert 4.16 < m1 < 4.17 and .39 < m2 < .40 and 55 < tot < 56
# --- the constants of 10.8 that are printed there
assert F(41, 78) < F(5257, 10000) and BETA / (1 - BETA)**2 < F(234, 100) and 1 / BETA > F(19, 10)
assert 1 / (1 - F(5, 4) * BETA) < F(2917, 1000) and BETA * F(2917, 1000) < F(15333, 10000) and F(15333, 10000) * F(83, 80) < F(1591, 1000)
assert 1 - F(7, 80) == F(9125, 10000) and F(1, 4) + F(2, 41) < F(2988, 10000) and F(40) / F(81, 2) > F(9876, 10000)
assert F(2988, 10000) * F(1591, 1000) < F(4754, 10000) and exp(-.9876 * (.9125 - .4754)) < .65
assert BETA / (1 - BETA) < F(111, 100) and 1 + 1 / BETA > F(29, 10) and F(29, 10) / F(401, 100) > F(72, 100)
print("CHECK PASSED")
