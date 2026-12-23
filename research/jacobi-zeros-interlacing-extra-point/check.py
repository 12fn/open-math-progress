"""Tests for the page on zeros of Jacobi polynomials. Standard library only, everything exact (fractions).

Zeros are counted with Sturm chains and located by bisection, so no rounding is involved.
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import random
import sys
from fractions import Fraction as F


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# ---------- polynomials: lists of coefficients, lowest first ----------
def value(p, x):
    s = F(0)
    for c in reversed(p):
        s = s * x + c
    return s


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def derivative(p):
    return [k * c for k, c in enumerate(p)][1:]


def times(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def rest(p, q):
    p = trim(p)
    while len(p) >= len(q):
        f, k = p[-1] / q[-1], len(p) - len(q)
        p = trim([c - (f * q[i - k] if i >= k else 0) for i, c in enumerate(p)][:-1])
    return p


def chain(p):
    out = [p, derivative(p)]
    while len(out[-1]) > 1:
        r = rest(out[-2], out[-1])
        if not r:
            break
        size = max(abs(c) for c in r)
        out.append([-c / size for c in r])
    return out


def changes(ch, x):
    s = [v for v in (value(p, x) for p in ch) if v != 0]
    return sum(1 for a, b in zip(s, s[1:]) if a * b < 0)


def count(ch, a, b):
    """Number of zeros in the interval a < x <= b."""
    return changes(ch, a) - changes(ch, b)


def jacobi(n, a, b):
    """P_n^(a,b)(x) divided by its value at x = 1, from the hypergeometric series in (1-x)/2."""
    out, power, c = [F(0)] * (n + 1), [F(1)], F(1)
    for k in range(n + 1):
        for i, d in enumerate(power):
            out[i] += c * d
        c = c * (k - n) * (n + a + b + 1 + k) / ((a + 1 + k) * (k + 1))
        power = times(power, [F(1, 2), F(-1, 2)])
    return out


def places(n, a, b, t):
    """For each zero of P_{n-1}^(a+t,b) and for the extra point: the number of zeros of P_{n+1}^(a,b) below it.
    None if the two polynomials have a common zero."""
    big, small = jacobi(n + 1, a, b), jacobi(n - 1, a + t, b)
    cb, cs = chain(big), chain(small)
    need(len(cb[-1]) == 1 and len(cs[-1]) == 1, "zeros are simple")
    need(count(cb, F(-1), F(1)) == n + 1 and count(cs, F(-1), F(1)) == n - 1, "all zeros lie in (-1, 1)")
    p, q = big, small                               # common zero?
    while len(q) > 1:
        r = rest(p, q)
        if not r:
            return None
        p, q = q, r
    out, todo = [], [(F(-1), F(1))]
    while todo:
        lo, hi = todo.pop()
        k = count(cs, lo, hi)
        if k == 0:
            continue
        if k == 1 and count(cb, lo, hi) == 0:       # one zero of the small one, none of the big one in between
            out.append(count(cb, F(-1), lo))
            continue
        mid = (lo + hi) / 2
        todo += [(lo, mid), (mid, hi)]
    e = extra(n, a, b, t)
    return sorted(out), count(cb, F(-1), e) if value(big, e) != 0 else None


def extra(n, a, b, t):
    return (b * b - a * a + t * (b - a + 2 * n * (n + b + 1))) / ((2 * n + a + b + t) * (2 * n + a + b + 2))


def separated(low, n):
    """The zeros lie in different gaps between the n+1 zeros of the big polynomial, none outside."""
    return len(set(low)) == n - 1 and min(low) >= 1 and max(low) <= n


# ---------- Part 1: the example n = 2, alpha = 0, beta = 3/2, t = 1/2 ----------
n, a, b, t = 2, F(0), F(3, 2), F(1, 2)
cubic = [F(73), F(-231), F(-429), F(715)]
need([128 * c for c in jacobi(3, a, b)] == cubic, "P_3 is the cubic divided by 128")
need(value(jacobi(1, a + t, b), F(1, 4)) == 0, "zero of P_1")
need(extra(n, a, b, t) == F(4, 15), "extra point")
points = [F(-1), F(0), F(1, 4), F(4, 15), F(1)]
values = [value(cubic, x) for x in points]
need(values == [-840, 73, F(-25, 64), F(-3745, 675), 128], "values of the cubic")
need(places(n, a, b, t) == ([2], 2), "the zero 1/4 and the point 4/15 lie between the second and the third zero")
print("example: values of the cubic at", ", ".join(map(str, points)), "are", ", ".join(map(str, values)))
print("   so its zeros lie in (-1, 0), (0, 1/4), (4/15, 1), and 1/4 and 4/15 lie in the same gap")

# ---------- Part 2: how often does the extra point fail? ----------
par = [F(-1, 2), F(0), F(1, 2), F(1), F(3, 2), F(2), F(3), F(5)]
total = bad = common = 0
for n in range(2, 5):
    for a in par:
        for b in par:
            for t in (F(1, 4), F(1, 2), F(3, 4), F(5, 4), F(3, 2), F(7, 4)):
                r = places(n, a, b, t)
                if r is None:
                    common += 1
                    continue
                total += 1
                need(separated(r[0], n), "different gaps, all parameters of part 2")
                bad += not (r[1] is not None and 1 <= r[1] <= n and r[1] not in r[0])
need(0 < bad < total, "part 2: some failures, but not only failures")
print("table: %d parameter sets with 0 < t < 2: the extra point fails in %d (%d more with a common zero)" % (total, bad, common))
for n in range(2, 5):                               # t = 0, 1, 2: the cases proved in the source
    for a in par:
        for b in par:
            for t in (F(0), F(1), F(2)):
                r = places(n, a, b, t)
                need(r is None or (separated(r[0], n) and r[1] is not None and 1 <= r[1] <= n and r[1] not in r[0]),
                     "the extra point is right for t = 0, 1, 2")
print("t = 0, 1, 2: the extra point is right for all these parameters")

# ---------- Part 3: the differential equation and the difference of the two functions Q ----------
rng = random.Random(6)


def Q(N, a, b, x):
    return ((1 - a * a) / (4 * (1 - x) ** 2) + (1 - b * b) / (4 * (1 + x) ** 2)
            + (N * (N + a + b + 1) + (a + 1) * (b + 1) / 2) / (1 - x * x))


for _ in range(300):
    n = rng.randint(2, 6)
    a, b, t = F(rng.randint(-9, 60), 10), F(rng.randint(-9, 60), 10), F(rng.randint(1, 40), 10)
    x = F(rng.randint(-99, 99), 100)
    for N, A in ((n + 1, a), (n - 1, a + t)):
        p = jacobi(N, A, b)
        k, m = (A + 1) / 2, (b + 1) / 2             # u = (1-x)^k (1+x)^m P, and u'' + Q u = 0
        g = -k / (1 - x) + m / (1 + x)              # derivative of the logarithm of the factor
        dg = -k / (1 - x) ** 2 - m / (1 + x) ** 2
        need(value(derivative(derivative(p)), x) + 2 * g * value(derivative(p), x)
             + (g * g + dg + Q(N, A, b, x)) * value(p, x) == 0, "differential equation")
    C = n * (4 - t) + 2 * (a + b + 1) + t * (1 - b) / 2
    need(Q(n + 1, a, b, x) - Q(n - 1, a + t, b, x) == t * (2 * a + t) / (4 * (1 - x) ** 2) + C / (1 - x * x), "difference of Q")
    need(a < -t / 2 or C > 0, "C is positive")
print("differential equation and Q1 - Q2: 300 random points agree")

# ---------- Part 4: the theorem, random parameters ----------
done = {True: 0, False: 0}
while done[True] < 250 or done[False] < 250:
    n = rng.randint(2, 6)
    a, b, t = F(rng.randint(-19, 100), 20), F(rng.randint(-19, 100), 20), F(rng.randint(1, 80), 20)
    if done[False] < 250 and rng.random() < 0.5:
        a = F(rng.randint(-19, -1), 20)
    inside = a >= -t / 2
    if done[inside] >= 250:
        continue
    r = places(n, a, b, t)
    if r is None:
        continue
    need(separated(r[0], n), "different gaps" + (" (theorem)" if inside else " (open range)"))
    done[inside] += 1
print("theorem (alpha >= -t/2): 250 random parameter sets agree")
print("open range (-1 < alpha < -t/2): 250 random parameter sets, the zeros lie in different gaps in all of them")
