"""Exact checks for the page on Fibonacci periods. Standard library only, a few seconds.

k(n) = period of the Fibonacci numbers modulo n, Q(n) = k(n)/n, U = { n : Q(n) < 1 }."""
from fractions import Fraction as F
from math import gcd


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)


def period(n):
    """directly from the definition"""
    if n == 1:
        return 1
    a, b, i = 0, 1, 0
    while True:
        a, b = b, (a + b) % n
        i += 1
        if a == 0 and b == 1:
            return i


def fib_pair(m, n):
    """(F(m), F(m+1)) modulo n"""
    a, b = 0, 1
    for bit in bin(m)[2:]:
        a, b = a * (2 * b - a) % n, (a * a + b * b) % n
        if bit == "1":
            a, b = b, (a + b) % n
    return a % n, b % n


def primes_of(n):
    out = []
    while n > 1:
        p = spf[n] if n < len(spf) else next((p for p in range(2, int(n**.5) + 1) if n % p == 0), n)
        q = 1
        while n % p == 0:
            n //= p
            q *= p
        out.append((p, q))
    return out


# 1. The example
for n in (2, 5, 29, 29**2, 58, 145, 8410):
    print(f"k({n}) = {period(n)}")
need((period(58), period(145), period(8410)) == (42, 140, 12180) and 12180 > 58 * 145, "the example")
for b in range(1, 6):
    m, n = 58, 29 * 5**b
    need(period(n) == 28 * 5**b < n and period(m * n) == 2436 * 5**b > m * n, "the infinite family")
print("58 and 29*5^b are in U, the product is not: checked for b = 1..5")

# 2. Periods of all n up to N. Prime powers by the divisor rule, compared with the definition below 6000
N = 182000
BOUND = 2_000_000
spf = list(range(N + 1))
for p in range(2, int(N**.5) + 1):
    if spf[p] == p:
        for q in range(p * p, N + 1, p):
            if spf[q] == q:
                spf[q] = p
cache = {}


def k_prime_power(p, q):
    """the least divisor d of the known multiple of k(q) with F(d) = 0 and F(d+1) = 1 modulo q"""
    if q not in cache:
        d = q // p * (3 if p == 2 else 20 if p == 5 else p - 1 if p % 10 in (1, 9) else 2 * (p + 1))
        need(fib_pair(d, q) == (0, 1 % q), "the known multiple of the period")
        for r, _ in primes_of(d):
            while d % r == 0 and fib_pair(d // r, q) == (0, 1 % q):
                d //= r
        cache[q] = d
    return cache[q]


K = [0, 1] + [0] * (N - 1)
for n in range(2, N + 1):
    p, m = spf[n], n
    q = 1
    while m % p == 0:
        m //= p
        q *= p
    if m == 1:
        K[n] = k_prime_power(p, q)
    else:
        K[n] = K[q] * K[m] // gcd(K[q], K[m])
need(all(K[n] == period(n) for n in range(1, 6000)), "divisor rule against the definition")


# 3. The values of Q
def power_of_five(n):
    while n % 5 == 0:
        n //= 5
    return n == 1


for n in range(1, N + 1):
    if K[n] == 6 * n:
        need(n % 2 == 0 and n > 2 and power_of_five(n // 2), "Q = 6")
    elif K[n] == 4 * n:
        need((n > 1 and power_of_five(n)) or (n % 6 == 0 and power_of_five(n // 6)), "Q = 4")
    else:
        need(7 * K[n] <= 24 * n, "Q <= 24/7 otherwise")
print(f"n <= {N}: Q(n) = 6 for", *[n for n in range(1, N + 1) if K[n] == 6 * n])
print(f"n <= {N}: Q(n) = 4 for", *[n for n in range(1, N + 1) if K[n] == 4 * n])
vals = sorted({F(K[n], n) for n in range(1, N + 1) if K[n] > 3 * n}, reverse=True)
print("largest values of Q:", *vals[:8])
need(vals[:3] == [6, 4, F(24, 7)] and F(K[14], 14) == F(24, 7), "24/7 is attained at 14")


# 4. All pairs m <= n in U with m*n <= BOUND
def k_product(m, n):
    r = 1
    exps = {}
    for p, q in primes_of(m) + primes_of(n):
        exps[p] = exps.get(p, 1) * q
    for p, q in exps.items():
        v = k_prime_power(p, q)
        r = r * v // gcd(r, v)
    return r


U = [n for n in range(2, N + 1) if K[n] < n]
need(BOUND // U[0] <= N, "all pairs are covered")
print("smallest elements of U:", *U[:12])
bad, pairs = [], 0
for i, m in enumerate(U):
    if m * m > BOUND:
        break
    for n in U[i:]:
        if m * n > BOUND:
            break
        pairs += 1
        if gcd(m, n) > 1 and k_product(m, n) >= m * n:   # coprime pairs: Corollary 4.7 of the paper
            bad.append((m * n, m, n))
print(f"pairs m <= n in U with mn <= {BOUND}: {pairs}, product not in U:")
for t, m, n in sorted(bad):
    need(period(t) == k_product(m, n), "period of the product, directly")
    print(f"   {m} * {n} = {t}, k = {k_product(m, n)}")
need(min(bad)[1:] == (58, 145), "58 * 145 is the smallest")
print("ALL CHECKS PASS")
