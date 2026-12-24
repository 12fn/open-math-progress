"""Orbits, as a test of the statements. No proof depends on them. Decimals with 40 digits, exact fractions for the examples."""
import random
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F

from recurrence import NINE, f, rand

getcontext().prec = 40
r = random.Random(3)
d = lambda q: Dec(F(q).numerator) / Dec(F(q).denominator)


def lyapunov(p):
    """V of Theorem 1 (beta = 0) and of Cases I and IV (beta > 0), on the region where it is used; None in Cases II and III."""
    al, be, ga, A, B, C = p
    if be == 0:
        return lambda x, y: B * x * y + C * (x + y) + al * (1 / x + 1 / y) + (A - ga) * (x * y).ln()
    al, b, ga, A, C = al / B, be / B, ga / B, A / B, C / B
    a, c = al - b * A, ga - b * C
    if a < 0 or (a == 0 and c <= 0):
        return None
    if c >= 0:
        G = lambda s: C * s + A * s.ln() - c * (s - b).ln() + a / b * (s / (s - b)).ln()
        return lambda x, y: x * y + G(x) + G(y) if min(x, y) > b else None
    g, y0 = -c, a / -c
    k, sigma = C + A / y0, (b * y0).sqrt()
    low = lambda s: C * s + A * s.ln() - c * (s - b).ln() + a / b * (s / (s - b)).ln() - k * s
    high = lambda s: -g / b * s + al / s + A * s.ln() - a / b * (b / y0 * s.ln() + (1 - b / y0) * (y0 - s).ln())
    jump = low(sigma) - high(sigma) if y0 > b else 0
    G = lambda s: low(s) if s <= sigma else high(s) + jump
    return lambda x, y: (x + k) * (y + k) + G(x) + G(y) if b < min(x, y) and max(x, y) < y0 else None


print("Conjecture, equation: orbits, all with 12 consecutive terms within 10^-6 at the end (relative to max(1, terms)); steps with V compared, V never rises")
for name, (number, make) in NINE.items():
    runs, compared, slowest = 80, 0, 0
    for _ in range(runs):
        p = tuple(d(q) for q in make(rand(r, 0, (1, 1, 2)), rand(r, 0, (1, 1, 2)), rand(r, 0, (1, 1, 2))))
        V = lyapunov(p)
        y, x = d(rand(r, 0, (1,))), d(rand(r, 0, (1,)))
        old, n = None, 0
        while True:
            z = f(p, x, y)
            if V and n < 400 and n > 3 and abs(z - y) > Dec("1e-12"):
                v0, v1 = V(x, y), V(z, x)
                if v0 is not None and v1 is not None:
                    assert v1 < v0, (name, p, x, y)
                    compared += 1
            y, x, n = x, z, n + 1
            if n % 500 == 0:
                last = []
                for _ in range(12):
                    y, x = x, f(p, x, y)
                    last.append(x)
                if max(last) - min(last) < Dec("1e-6") * max(1, max(last)):
                    break
                assert n < 20000, ("not settled", name, p)
        L = x
        al, be, ga, A, B, C = p
        assert abs(L * (A + B * L * L + C * L) - (al + be * L * L + ga * L)) < Dec("1e-4") * (al + be * L * L + ga * L + A * L + Dec("1e-3"))
        slowest = max(slowest, n)
    print(f"  {name:>4}, #{number}: {runs} orbits, at most {slowest} steps; {compared} steps with V")

p = (F(12), 0, F(1), F(1), F(1), F(1))
V = lambda x, y: x * y + x + y + 12 / x + 12 / y
s = [F(3), F(2)]
for _ in range(4):
    s.append(f(p, s[-1], s[-2]))
print("README example:", ", ".join(map(str, s)), "; V =", ", ".join(str(V(s[i + 1], s[i])) for i in range(4)), "; at rest", V(F(2), F(2)))
assert all(V(s[i + 2], s[i + 1]) - V(s[i + 1], s[i]) == -(s[i + 2] / s[i] - 1) ** 2 / (s[i + 2] / s[i]) for i in range(4))

p = (F(6, 11), F(17, 11), F(0), F(1), F(1, 11), F(1))
assert [e for e in range(1, 50) if f(p, F(e), F(e)) == e] == [1, 2, 3]
print("#24 with alpha = 6/11, beta = 17/11, B = 1/11: equilibria 1, 2, 3")
p = tuple(map(d, p))
for y, x in ((1, F(3, 2)), (3, F(5, 2)), (F(1, 10), 40)):
    y0, x0 = y, x
    y, x = d(y), d(x)
    for _ in range(3000):
        y, x = x, f(p, x, y)
    print(f"  start {y0}, {x0}: tends to {x:.6f}")

p = (F(0), F(1), F(3), F(1), F(1), F(1))
s = [F(0), F(2)]
for _ in range(4):
    s.append(f(p, s[-1], s[-2]))
assert s == [0, 2, 0, 2, 0, 2]
print("#26 with beta = B = 1, gamma = 3, one starting value 0:", ", ".join(map(str, s)), ", ...")
p = (F(0), 0, F(2), F(1), F(1), F(0))
assert f(p, F(1, 2), F(2)) == 2 and f(p, F(2), F(1, 2)) == F(1, 2)
print("alpha = beta = C = 0, gamma = 2, A = B = 1: 2, 1/2 repeats")

p = tuple(map(Dec, (10 ** 6, 1, 0, 0, 1, 1)))
assert f(p, Dec(100), Dec(100)) == 100
y, x, out = Dec(100), Dec(101), []
for n in range(1, 4001):
    y, x = x, f(p, x, y)
    if n % 1000 < 12:
        out.append(abs(x - 100))
    if n % 1000 == 11:
        print(f"#13 with alpha = 10^6, A = 1, start 100, 101: about step {n - 11}, largest distance to 100 in 12 terms = {max(out):.1e}" if n > 11 else "", end="\n" if n > 11 else "")
        out = []
print("ORBITS AGREE")
