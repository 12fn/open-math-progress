"""Audit step 3 (numerical stress of the analytic input, §§2-3 / Lean 'ExactBound').

Exactly (over Z, no modulus) compute
  H = q^{1/12} f1^62 / f2^30 = sum b(s) q^{s/12},
  D(m,n) = sum_{t | (m,n)} t^15 b(mn/t^2),
  P_j = q^{j/12} f1^{64-2j} f2^{2j-32},
fit G_m = sum_{j<=48, j==m (12)} c_j P_j from the first 4 coefficients, and check the
identity for every n <= NCOL. Also checks c_j == 0 mod 64 and b == a mod 64.
Uses q-series f1 = Euler pentagonal; powers via the J.C.P. Miller recurrence.
"""
import sys
from math import gcd

NCOL = int(sys.argv[1]) if len(sys.argv) > 1 else 240
MS = [7, 11, 19, 23, 31, 35, 43, 47, 59, 71, 83, 95, 107, 119, 131, 143, 155]
MAXM = max(MS)
T = MAXM * NCOL // 12 + 2  # need q-powers up to (mn-1)/12


def euler(M, step=1):
    """prod (1-q^{step*s}) up to q^M, exact."""
    e = [0] * (M + 1)
    l = 0
    while True:
        done = True
        for ll in (l, -l) if l else (0,):
            x = step * ll * (3 * ll - 1) // 2
            if x <= M:
                e[x] = -1 if ll % 2 else 1
                done = False
        if done and l > 0:
            break
        l += 1
    return e


def power(h, alpha, M):
    """h^alpha up to q^M, h[0]=1, exact rational-free (integers) via Miller."""
    nz = [(k, h[k]) for k in range(1, M + 1) if h[k]]
    g = [0] * (M + 1)
    g[0] = 1
    for n in range(1, M + 1):
        s = 0
        for k, hk in nz:
            if k > n:
                break
            s += ((alpha + 1) * k - n) * hk * g[n - k]
        assert s % n == 0
        g[n] = s // n
    return g


def mul(a, b, M):
    c = [0] * (M + 1)
    for i, x in enumerate(a[:M + 1]):
        if x:
            for j in range(0, M + 1 - i):
                c[i + j] += x * b[j]
    return c


def main():
    f1 = euler(T)
    f2 = euler(T, 2)
    # H/q^{1/12} = f1^62 * f2^-30
    Hs = mul(power(f1, 62, T), power(f2, -30, T), T)
    b = {12 * t + 1: Hs[t] for t in range(T + 1)}
    # a(12t+1) = A(t) = coefficient of f2^2/f1^2
    As = mul(power(f2, 2, T), power(f1, -2, T), T)
    assert all((Hs[t] - As[t]) % 64 == 0 for t in range(T + 1)), 'b != a mod 64'
    print(f'(2) b == a mod 64 checked for {T+1} coefficients')

    def bb(s):
        return b.get(s, 0) if s % 12 == 1 else 0

    def D(m, n):
        return sum(t ** 15 * bb(m * n // (t * t)) for t in range(1, min(m, n) + 1)
                   if m % t == 0 and n % t == 0)

    Pcache = {}

    def P(j):
        if j not in Pcache:
            M = (NCOL - j) // 12 + 1
            Pcache[j] = mul(power(f1[:M + 1], 64 - 2 * j, M), power(f2[:M + 1], 2 * j - 32, M), M)
        return Pcache[j]

    allok = True
    for m in MS:
        js = [j for j in range(1, 49) if j % 12 == m % 12]
        c = {}
        for j in js:  # triangular solve
            val = D(m, j) - sum(c[i] * P(i)[(j - i) // 12] for i in c)
            c[j] = val  # leading coefficient 1
        bad = []
        for n in range(1, NCOL + 1):
            lhs = D(m, n)
            rhs = sum(c[j] * P(j)[(n - j) // 12] for j in js if n >= j and (n - j) % 12 == 0)
            if lhs != rhs:
                bad.append(n)
        c64 = all(x % 64 == 0 for x in c.values())
        rowmod = all(D(m, n) % 64 == 0 for n in range(1, NCOL + 1))
        print(f'm={m:4d}: exact G_m = sum c_j P_j for all n<={NCOL}: '
              f'{"OK" if not bad else "FAIL " + str(bad[:5])}; c_j==0 mod 64: {c64}; '
              f'row C(m,n)==0 mod 64 n<={NCOL}: {rowmod}')
        allok &= (not bad) and c64 and rowmod
    # control: wrong weight (d^13 instead of d^15) must break the exact identity
    m = 35
    def Dw(n):
        return sum(t ** 13 * bb(m * n // (t * t)) for t in range(1, min(m, n) + 1)
                   if m % t == 0 and n % t == 0)
    js = [j for j in range(1, 49) if j % 12 == m % 12]
    c = {}
    for j in js:
        c[j] = Dw(j) - sum(c[i] * P(i)[(j - i) // 12] for i in c)
    badw = [n for n in range(1, NCOL + 1)
            if Dw(n) != sum(c[j] * P(j)[(n - j) // 12] for j in js if n >= j and (n - j) % 12 == 0)]
    print(f'CONTROL m=35 with d^13: identity fails at {len(badw)} columns (expected >0)')
    print('ALL OK' if allok and badw else 'PROBLEM')


main()
