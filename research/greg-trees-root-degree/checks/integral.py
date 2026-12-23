"""Steps 2 to 4 of the bound, in floating-point numbers.

Integration by parts turns the integral of Step 2 into  a_m = (1/(pi m)) int_0^pi x(h)^(-m) dh.
Standard library only."""
from math import comb, cos, exp, factorial, log, pi, sin

r = 2 * exp(-0.5) - 1
g = [0, 1]
h2 = [0, 0]
for m in range(2, 61):
    h2.append(sum(comb(m, j) * g[j] * g[m - j] for j in range(1, m)))
    g.append(h2[m] + (m - 1) * h2[m - 1] - (m - 3) * g[m - 1])

def ell(t):                       # log(t/sin t) + 1 - t cot t
    if t < 1e-3:
        return t * t / 2          # leading term
    return log(t / sin(t)) + 1 - t * cos(t) / sin(t)

n, worst = 4000, 0.0
for m in range(1, 61):
    total = 0.5 * r**-m           # t = 0; the end t = pi contributes 0
    for i in range(1, n):
        L = ell(pi * i / n)
        if L < 600:
            total += ((1 + r) * exp(L) - 1)**-m
    a = total / (n * m)
    worst = max(worst, abs(a * factorial(m) / g[m] - 1))
assert worst < 1e-6, worst
print(f"integral for a_m against the exact numbers, m <= 60: relative difference below {worst:.0e}")

least = 9.0
for i in range(1, 2000):          # Step 3: h s'(h) >= 2 (1 - e^(-s)) and s sigma'/sigma <= (1+s)/2
    t = pi * i / 2000
    L = ell(t)
    if L > 600:
        break
    dl = 1 / t - 2 * cos(t) / sin(t) + t / sin(t)**2
    if t > 0.01:
        assert t * dl >= 2 * L * (1 - 1e-9)
    E = ((1 + r) * exp(L) - 1) / r
    s, hs = log(E), (1 + r) / r * exp(L) * t * dl / E
    if t > 0.01:
        assert hs >= 2 * (1 - 1 / E) - 1e-9 and s / hs <= (1 + s) / 2 + 1e-9
        least = min(least, (1 + s) / 2 - s / hs)
assert least > 0
print(f"growth bound of Step 3 on a grid: holds, least margin {least:.4f}")
