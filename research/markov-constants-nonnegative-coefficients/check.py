"""Checks for the page on Markov constants of polynomials with nonnegative coefficients.
Standard Python 3.9 or later only. Run: python3 check.py
Exact fractions where the gamma function gives rational quotients (s = 1, 2, 1/2). Elsewhere every logarithm of a gamma
quotient is enclosed between two numbers by the series of Stirling, whose error is at most the first omitted term.
The theorem is proved in PROOF.md and in lean/. This program only tests it."""
import random
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import factorial

getcontext().prec = 40
PAD = Decimal(10) ** -30


def need(condition, text):
    if not condition:
        raise SystemExit("WRONG: " + text)


def dec(q):
    q = F(q)
    return Decimal(q.numerator) / Decimal(q.denominator)


def lg(x):
    """Lower and upper bound of log Gamma(x) - log(2 pi)/2 for a rational x > 0."""
    need(x > 0, "argument of the gamma function")
    shift = Decimal(0)
    x = F(x)
    while x < 40:
        shift += dec(x).ln()
        x += 1
    d = dec(x)
    low = (d - Decimal("0.5")) * d.ln() - d + 1 / (12 * d) - 1 / (360 * d ** 3) - shift
    return low - PAD, low + 1 / (1260 * d ** 5) + PAD


def log_h(k, al, s):
    """Bounds of log H_k(alpha; s), H_k = (k^2/4) Gamma((alpha+k-1)/s) / Gamma((alpha+k+1)/s)."""
    a, b = lg((al + k - 1) / F(s)), lg((al + k + 1) / F(s))
    c = 2 * dec(F(k, 2)).ln()
    return c + a[0] - b[1] - PAD, c + a[1] - b[0] + PAD


def moments(al, s, top):
    """Moments up to a common factor: s = 1 or 1/2 with an integer alpha >= 0; Gamma((alpha+i+1)/s)."""
    r = int(1 / F(s))
    return [factorial(r * (al + i + 1) - 1) for i in range(top + 1)]


def quotient(a, m):
    n = len(a) - 1
    up = sum(j * k * a[j] * a[k] * m[j + k - 2] for j in range(1, n + 1) for k in range(1, n + 1))
    return F(up, 1) / sum(a[j] * a[k] * m[j + k] for j in range(n + 1) for k in range(n + 1))


def h_exact(k, m):
    return F(k * k * m[k - 2], 4 * m[k])


print("1. The example by hand, s = 1/2, alpha = 4: values of x, x^2, x^3")
m = moments(4, F(1, 2), 6)
v = [quotient([0] * j + [1], m) for j in (1, 2, 3)]
need(v == [F(1, 17160), F(1, 14280), F(1, 15960)], "example")
print("   ", *v)
P = [0, 0, 10 ** 6, 1]
need(quotient(P, m) > F(1, 15960) > F(1, 17160), "polynomial of exact degree 3")
print("    10^6 x^2 + x^3 gives 1 /", round(float(1 / quotient(P, m)), 1), "- larger than both values of the formula")
need(max(h_exact(k, m) for k in range(2, 7)) == F(1, 14280), "largest H_k")
print("    the largest H_k for k = 2, ..., 6 is 1/14280, so this is the best constant for n = 3")

print("2. The known cases s = 1 and s = 2 agree with the formula")
for n in range(1, 13):
    for al in range(0, 8):
        m = moments(al, 1, 2 * n)
        known = max(F(1, (al + 1) * (al + 2)), F(n * n, (2 * n + al) * (2 * n + al - 1)))
        need(max(h_exact(2, m), h_exact(2 * n, m)) == known, "s = 1")
    for i in range(1, 60):  # s = 2: H_k = k^2 / (2 (alpha+k-1))
        al = F(i, 15) - 1
        h2, h2n = 2 / (al + 1), F(2 * n * n) / (2 * n + al - 1)
        need((al <= -F(n - 1, n + 1)) == (h2 >= h2n) or n == 1, "s = 2")
print("    n = 1, ..., 12")

print("3. The key inequality D^2 < 2 E for finite sums, exact")
least, cases = None, 0
for iu in (1, 3, 10, 40, 200, 2000):
    for ic in range(1, 21):
        u, c = F(iu, 10), F(ic, 10)
        D = E = F(0)
        for j in range(12):
            D += 1 / (u + j) - 1 / (u + c + j)
            E += 1 / (u + j) ** 2 - 1 / (u + c + j) ** 2
            need(D * D < 2 * E, "key inequality")
            need(1 / u + 3 / (u + c) - 3 / (u + 1) - 1 / (u + 1 + c) > 0, "step")
            cases += 1
print("   ", cases, "cases")

print("4. Random polynomials with nonnegative integer coefficients, exact")
random.seed(1986)
cases = 0
for s, top in ((F(1), 1), (F(1, 2), 0)):
    for n in range(1, 9):
        for al in (0, 1, 3, 4):
            m = moments(al, s, 2 * n)
            bound = max(h_exact(2, m), h_exact(2 * n, m)) if top else max(h_exact(k, m) for k in range(2, 2 * n + 1, 2))
            for _ in range(60):
                a = [random.choice((0, 0, 1, 1, 7, 1000)) * random.randint(1, 9) * 2 ** random.randint(0, 40)
                     for _ in range(n)] + [1]
                need(quotient(a, m) <= bound, "upper bound")
                cases += 1
print("   ", cases, "polynomials; s = 1 with the two ends, s = 1/2 with the largest of H_2, H_4, ..., H_2n")

print("5. s >= 1: no H_k with 2 < k < 2n is above both ends (enclosures)")
cases = 0
for s in (F(1), F(11, 10), F(3, 2), F(5, 2), F(4), F(10), F(50)):
    for al in (F(-99, 100), F(-9, 10), F(-1, 2), F(0), F(1, 2), F(3), F(20), F(300)):
        logs = [None, None] + [log_h(k, al, s) for k in range(2, 41)]
        for n in (2, 3, 5, 10, 20):
            end = max(logs[2][0], logs[2 * n][0])
            for k in range(3, 2 * n):
                need(logs[k][1] < end, f"H_{k}, s={s}, alpha={al}, n={n}")
                cases += 1
print("   ", cases, "cases")


def threshold(n, s):
    """An interval of length 10^-6 that contains alpha_n(s): there H_2 - H_2n changes from + to -."""
    lo, hi = -10 ** 6 + 1, 10 ** 7
    while hi - lo > 1:
        mid = (lo + hi) // 2
        a, b = log_h(2, F(mid, 10 ** 6), s), log_h(2 * n, F(mid, 10 ** 6), s)
        if a[0] > b[1]:
            lo = mid
        elif a[1] < b[0]:
            hi = mid
        else:
            return None, mid
    return lo, hi


print("6. The threshold alpha_n(s), cut after six decimal places (its sign change is enclosed)")
print("       n " + "".join(f"  s = {str(s):8}" for s in (1, F(3, 2), 2, 3, 4)))
table = {}
for n in (2, 3, 5, 10, 100):
    row = []
    for s in (F(1), F(3, 2), F(2), F(3), F(4)):
        lo, hi = threshold(n, s)
        if lo is None:
            # exact roots: s = 2, and s = 2n-2, where Gamma(u+1) = u Gamma(u) gives alpha_n = 2/(n^2-1) - 1
            need(F(hi, 10 ** 6) in ([-F(n - 1, n + 1)] if s == 2 else []) + ([F(2, n * n - 1) - 1] if s == 2 * n - 2 else []),
                 "undecided only at an exact root")
            cut = hi
        else:
            cut = lo if lo >= 0 else hi
        table[n, s] = cut / 10 ** 6
        row.append(f"{cut / 10 ** 6:12.6f}  ")
    print(f"    {n:4} " + "".join(row))
for n in (2, 3, 5, 10, 100):
    need(abs(table[n, F(1)] - ((17 * n * n + 2 * n + 1) ** 0.5 - 3 * n + 1) / (2 * n + 2)) < 2e-6, "root for s = 1")
    need(abs(table[n, F(2)] + (n - 1) / (n + 1)) < 2e-6, "root for s = 2")

print("7. s < 1: some x^m is better than x and x^n (enclosures)")
for s, al, mm, n in ((F(1, 2), F(4), 2, 3), (F(3, 4), F(5), 6, 30), (F(9, 10), F(3), 11, 200), (F(1, 10), F(40), 2, 4)):
    a, b, c = log_h(2, al, s), log_h(2 * mm, al, s), log_h(2 * n, al, s)
    need(b[0] > a[1] and b[0] > c[1], f"s = {s}")
    print(f"    s = {str(s):5} alpha = {al}, n = {n}: x^{mm} is above x by the factor {float((b[0] - a[1]).exp()):.4f}"
          f" and above x^{n} by {float((b[0] - c[1]).exp()):.4f}")

print("8. Planted errors must be noticed")
u, c, D, E = F(1000), F(3), F(0), F(0)
for j in range(20000):
    D += F(int(10 ** 25 * (1 / (u + j) - 1 / (u + c + j))), 10 ** 25)
    E += F(int(10 ** 25 * (1 / (u + j) ** 2 - 1 / (u + c + j) ** 2)) + 1, 10 ** 25)
need(D * D > 2 * E, "the key inequality fails for c = 3")
m = moments(4, F(1, 2), 6)
need(not all(quotient(a, m) <= max(h_exact(2, m), h_exact(6, m)) for a in ([0, 1, 0, 1], [0, 0, 1, 0])), "two ends for s = 1/2")
need(not log_h(4, F(4), F(1, 2))[1] < max(log_h(2, F(4), F(1, 2))[0], log_h(6, F(4), F(1, 2))[0]), "part 5 with s = 1/2")
need(quotient([0, 1, 1], moments(0, 1, 4)) != quotient([0, 1, 2], moments(0, 1, 4)), "quotient depends on the polynomial")
print("    4 false statements recognised")
print("ALL CHECKS PASS")
