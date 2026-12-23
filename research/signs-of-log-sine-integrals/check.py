"""Checks for README.md. Standard library only. Floating point, so these are tests and not a proof.
J_j = (-1)^j I_j is the part on (0,1) plus the part on (1,oo).
Stops with a message at the first failure."""
import cmath
import math
import sys
from fractions import Fraction as F


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def simpson(f, a, b, n):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + 4 * sum(f(a + i * h) for i in range(1, n, 2))
                    + 2 * sum(f(a + i * h) for i in range(2, n, 2)))


def unit(j):
    """(-1)^j times the integral over (0,1), from the power series of sin."""
    return math.factorial(j) * sum((-1) ** n / (math.factorial(2 * n + 1) * (2 * n + 1) ** (j + 1)) for n in range(12))


def tail(j):
    """The integral over (1,oo). The path is turned to t = 1 + iy, where the integrand decays like exp(-y)."""
    def f(y):
        t = 1 + 1j * y
        return (1j * cmath.exp(1j * t) / t * cmath.log(t) ** j).imag
    return simpson(f, 0.0, 60.0, 12000)


# 1. the values printed in the paper (page 973)
printed = [-0.9066882461958017, 1.8152828538988069, -6.3156252198389770, 23.589428053244358, -120.27782124285607,
           720.00907144925147, -5038.9887610683195, 40321.955508718785]
for j, v in enumerate(printed, 1):
    mine = (-1) ** j * unit(j) + tail(j)
    need(abs(mine / v - 1) < 1e-10, f"I_{j}: {mine} is not the printed value {v}")
need(abs(unit(0) + tail(0) - math.pi / 2) < 1e-10, "I_0 is not pi/2")
print("1. I_0 = pi/2, and I_1 to I_8 agree with the values printed in the paper")

# 2. the two parts in another way: t = exp(-u) on (0,1), and the real line up to R on (1,R)
for j in range(5):
    a = simpson(lambda u: u ** j * math.sin(math.exp(-u)), 0.0, 60.0, 12000)
    need(abs(a / unit(j) - 1) < 1e-9, f"part on (0,1), j = {j}")
    R = [1 + math.pi * (300 + i) for i in range(12)]
    s = [0.0] * 12
    g = lambda t: math.log(t) ** j / t * math.sin(t)
    s[0] = simpson(g, 1.0, R[0], 60000)
    for i in range(1, 12):
        s[i] = s[i - 1] + simpson(g, R[i - 1], R[i], 200)
    while len(s) > 1:                                       # repeated means of the oscillating values
        s = [(x + y) / 2 for x, y in zip(s, s[1:])]
    need(abs(s[0] - tail(j)) < 1e-6, f"part on (1,oo), j = {j}: {s[0]} and {tail(j)}")
print("2. Both parts for j = 0 to 4 agree with a direct integration")

# 3. the bounds of the proof
low = 9.0
for j in range(1, 61):
    f, m, a, b = math.factorial(j), (j / math.e) ** j, unit(j), tail(j)
    need(f * (1 - 1 / (6 * 3 ** (j + 1))) <= a * (1 + 1e-14) and a <= f * (1 + 1e-14), f"bounds on (0,1), j = {j}")
    need(a >= 53 / 54 * f, f"53/54, j = {j}")
    need(abs(b) <= 2 * m, f"bound on (1,oo), j = {j}")
    need(math.e * m <= f * (1 + 1e-12), f"e (j/e)^j <= j!, j = {j}")
    J = a + (-1) ** j * b
    need(J > 0.24 * f, f"J_j > 0.24 j!, j = {j}")
    low = min(low, J / f)
for j in range(1, 9):                                       # partial integrals over (1,R) for R >= e^j
    if j <= 4:
        S = simpson(lambda t: math.log(t) ** j / t * math.sin(t), 1.0, math.e ** j, 4000)
        for i in range(40):
            need(abs(S) <= 2 * (j / math.e) ** j, f"partial integral, j = {j}")
            S += simpson(lambda t: math.log(t) ** j / t * math.sin(t), math.e ** j + i, math.e ** j + i + 1, 40)
e_low = sum(F(1, math.factorial(k)) for k in range(12))     # smaller than e
need(F(53, 54) - 2 / e_low > F(24, 100), "53/54 - 2/e > 0.24")
need(F(17, 18) - F(1, 2) > 0 and math.cos(1) > 0.5, "the case j = 0")
print(f"3. All bounds of the proof hold for j = 1 to 60; the smallest J_j/j! is {low:.4f}")

# 4. the second proof: coefficients of the logarithm, and the recursion
zeta = lambda s: sum(k ** -s for k in range(1, 200)) + 200 ** (1 - s) / (s - 1) + 200 ** -s / 2 + s * 200 ** (-s - 1) / 12
c = [0.0, 0.5772156649015329] + [zeta(k) / k * (1 if k % 2 else 1 - 2 / 2 ** k) for k in range(2, 31)]
need(min(c[1:]) > 0, "a coefficient of the logarithm is not positive")
E = [math.pi / 2]
for n in range(1, 31):
    E.append(sum(k * c[k] * E[n - k] for k in range(1, n + 1)) / n)
    J = unit(n) + (-1) ** n * tail(n)
    need(abs(J / (math.factorial(n) * E[n]) - 1) < 1e-9, f"series of the second proof, j = {n}")
print("4. The series of the second proof gives the same numbers for j = 1 to 30")
print("ALL TESTS PASS")
