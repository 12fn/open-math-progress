"""Checks for PROOF.md with exact fractions. Standard Python only (3.9 or later), about one second.
Run: python3 check.py > new.out ; compare with check.out. The numbers printed with a decimal point are rounded for reading only."""
from fractions import Fraction as F
from math import sqrt
import random


def series(num, den, N):
    """Taylor coefficients 0..N of num/den (lists of coefficients, constant term first)"""
    q = []
    for k in range(N + 1):
        a = F(num[k]) if k < len(num) else F(0)
        q.append((a - sum(F(den[i]) * q[k - i] for i in range(1, min(k, len(den) - 1) + 1))) / den[0])
    return q


def mul(a, b, N):
    return [sum(a[i] * b[k - i] for i in range(k + 1) if i < len(a) and k - i < len(b)) for k in range(N + 1)]


def abs2(p, x, y):
    """|p(x + iy)|^2, exactly"""
    re, im = F(0), F(0)
    for a in reversed(p):
        re, im = re * x - im * y + a, re * y + im * x
    return re * re + im * im


def u(n, t):
    return 1 + 2 * t - t**n - t**(n + 1)


def upper(n, s):
    """an upper bound for u(n, .) on [0, 1]: u is concave, so it lies below its tangent at s"""
    d = 2 - n * s**(n - 1) - (n + 1) * s**n
    return u(n, s) + max(d * (1 - s), -d * s)


def cn(n):
    """the maximum c_n in floating point, by bisection on the derivative"""
    a, b = 0.0, 1.0
    for _ in range(60):
        m = (a + b) / 2
        a, b = (m, b) if 2 - n * m**(n - 1) - (n + 1) * m**n > 0 else (a, m)
    return u(n, a)


def corr(a):
    return [sum(a[i] * a[i + k] for i in range(len(a) - k)) for k in range(len(a))]


def is_golay(a, b):
    L = len(a)
    return len(b) == L and all(x in (1, -1) for x in a + b) and \
        [x + y for x, y in zip(corr(a), corr(b))] == [2 * L] + [0] * (L - 1)


def bounded(num, den):
    """|den|^2 - |num|^2 = 12 (1 - |z|^2)(1 + |z|^2 - x) ? Both sides have degree at most 4 in x and in y: 5 x 5 points are enough"""
    return all(abs2(den, x, y) - abs2(num, x, y) == 12 * (1 - x * x - y * y) * (1 + x * x + y * y - x)
               for x in range(5) for y in range(5))


print("1. The function (2 - 3z + 4z^2)/(4 - 3z + 2z^2)")
num, den = [2, -3, 4], [4, -3, 2]
assert bounded(num, den)
print("   |4 - 3z + 2z^2|^2 - |2 - 3z + 4z^2|^2 = 12 (1 - |z|^2)(1 + |z|^2 - Re z): yes")
phi = series(num, den, 40)
S = [sum(abs(x) for x in phi[:n + 1]) for n in range(41)]
print("   coefficients 0 to 12:", ", ".join(map(str, phi[:13])))

print("2. The example for n = 3")
f = [1, 1, -1, 1]
g = mul(phi, f, 3)
assert g[3] == S[3] == F(241, 128)
assert upper(3, F(3, 5)) == F(1173, 625) < F(241, 128)
print(f"   f = 1 + z - z^2 + z^3, b_3 = {g[3]} = {float(g[3])}, conjectured bound c_3 = {cn(3):.5f} <= 1173/625 = {1173 / 625}")

print("3. The sums S_n of the absolute values, and tangents for the conjectured constants")
rows = [(3, 3, F(3, 5)), (4, 4, F(9, 14)), (5, 5, F(2, 3)), (6, 9, F(13, 17)), (10, 17, F(21, 25)), (12, 18, F(11, 13))]
covered = set()
for a, b, s in rows:
    assert upper(b, s) < S[a]
    covered |= set(range(a, b + 1))
    print(f"   n = {a}..{b}: S_{a} = {S[a]} = {float(S[a]):.5f} > {float(upper(b, s)):.5f} >= c_{b} (tangent at {s})")
assert covered == set(range(3, 19))

print("4. Golay pairs")
A = [1, 1, -1, 1, -1, 1, -1, -1, 1, 1]
B = [1, 1, -1, 1, 1, 1, 1, 1, -1, -1]
assert is_golay(A, B)
print("   length 10: sums for the shifts 0 to 9 are", corr(A), "and", corr(B))
a, b = A, B
for _ in range(3):
    a, b = a + b, a + [-x for x in b]
    assert is_golay(a, b)
    print(f"   length {len(a)}: a pair. S_{len(a) - 1} = sqrt({len(a) // 2}) = {sqrt(len(a) / 2):.4f}")
assert 20 // 2 > 9  # sqrt(10) > 3 > c_n
a, b = [1], [1]
for m in range(9):
    assert is_golay(a, b)
    a, b = a + b, a + [-x for x in b]
print("   lengths 1, 2, 4, ..., 256: pairs")

print("5. The upper bound |b_n|^2 <= |a_0|^2 + ... + |a_n|^2, tested with random functions")
rnd = random.Random(1)


def blaschke(N, zeros):
    p = [F(1)]
    for r in zeros:
        p = mul(p, series([-r, 1], [1, -r], N), N)
    return p


N, tests, best = 9, 0, 0.0
for _ in range(150):
    ph = blaschke(N, [F(rnd.randint(-9, 9), 10) for _ in range(rnd.randint(0, 3))])
    w = mul([F(0), F(1)], blaschke(N, [F(rnd.randint(-9, 9), 10) for _ in range(rnd.randint(0, 2))]), N)
    fa = [F(rnd.randint(-5, 5)) for _ in range(N + 1)]
    comp, power = [F(0)] * (N + 1), [F(1)] + [F(0)] * N
    for k in range(N + 1):
        comp = [x + fa[k] * y for x, y in zip(comp, power)]
        power = mul(power, w, N)
    gb = mul(ph, comp, N)
    for n in range(N + 1):
        t = sum(x * x for x in fa[:n + 1])
        assert gb[n]**2 <= t
        tests += 1
        if t:
            best = max(best, float(gb[n]**2 / t))
print(f"   {tests} coefficients, no violation, largest quotient {best:.4f}")

print("6. The printed formula with t^(n-1) in place of t^(n+1)")
t2 = (sqrt(7) - 1) / 3
print(f"   n = 1: the maximum of t is 1, but the proved value is 5/4 = max(1 + t - t^2). n = 2: 5/4 against {u(2, t2):.6f} = 7(1 + 2 sqrt 7)/27 = {7 * (1 + 2 * sqrt(7)) / 27:.6f}")
assert u(1, F(1, 2)) == F(5, 4) and all(cn(n - 1) < cn(n) for n in range(2, 60))

print("7. The table: c_n, the proved lower bound for U_n from the examples, sqrt(n+1)")
G = {16: 8, 20: 10, 26: 13, 32: 16, 40: 20}
A26 = [1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1]
B26 = [1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1]
assert is_golay(A26, B26)
for n in list(range(1, 13)) + [15, 18, 19, 20, 25, 31, 39]:
    low = max([float(S[n])] + [sqrt(h) for L, h in G.items() if L <= n + 1])
    print(f"   n = {n:2d}  c_n = {cn(n):.4f}  U_n >= {low:.4f}  sqrt(n+1) = {sqrt(n + 1):.4f}" + ("" if n < 3 or low > cn(n) else "  FAILS"))
    assert n < 3 or low > cn(n)

print("8. Planted errors (each must be recognised)")
bad = [not bounded([2, -3, 5], den), not bounded([2, 3, 4], den), not is_golay(A, A), not is_golay(A[:-1] + [-1], B),
       not S[3] > cn(4), not upper(4, F(9, 14)) < S[3], not float(S[24]) > cn(24)]
assert all(bad)
print(f"   {len(bad)} of {len(bad)} recognised")
print("ALL CHECKS PASS")
