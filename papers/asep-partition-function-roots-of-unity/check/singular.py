"""The singular line alpha beta = q^(N-1) gamma delta, N = n + 2r, and the recurrence. Weights from the list of all tableaux.

Rational numbers for generic q and q = -1, residues modulo a prime p = 1 mod L for q of order L.
"""
import random
from tableaux import weight, words

random.seed(2412)


def prime(L):                                # a prime 1 mod L near 10^9
    p = 10**9 // L * L + 1
    while any(p % d == 0 for d in range(2, int(p**.5) + 1)):
        p += L
    return p


def order(q, p, L):
    return pow(q, L, p) == 1 and all(pow(q, k, p) != 1 for k in range(1, L))


def binom(m, k, q, p):
    if k < 0 or k > m:
        return 0
    return 1 if k in (0, m) else (binom(m - 1, k - 1, q, p) + pow(q, k, p) * binom(m - 1, k, q, p)) % p


def poch(x, q, n, p):
    y = 1
    for i in range(n):
        y = y * (1 - x * pow(q, i, p)) % p
    return y


def check(p, q, n, r, i):
    """ab = q^(-i) if i is given; returns (all weights 0, total 0)."""
    N = n + 2 * r
    inv = lambda x: pow(x, -1, p)
    while True:
        a, b, c = (random.randrange(2, p - 1) for _ in range(3))
        if i is not None:
            b = inv(a * pow(q, i, p))
        d = inv(a * b * c * pow(q, N - 1, p))
        if p - 1 not in (b, d):
            break
    al, be = (1 - q) * inv((1 + a) * (1 + c)) % p, (1 - q) * inv((1 + b) * (1 + d)) % p
    ga, de = -a * c * al % p, -b * d * be % p
    assert (al * be - ga * de * pow(q, N - 1, p)) % p == 0
    v = {w: weight(w, al, be, ga, de, q, p) for w in words(n, r)}
    first = v["E" * n + "A" * r]
    Qr = pow(q, r, p)
    assert first == pow(al * be * c * inv(1 - q), n, p) * poch(a * b * Qr, q, n, p) * poch(a * d * Qr, q, n, p) % p
    zeros = {x == 0 for x in v.values()}
    assert len(zeros) == 1                                  # all or none
    xi = random.randrange(2, p)
    z = first * binom(n + r, r, q, p) % p
    for k in range(r, r + n):
        z = z * (1 + xi * al * inv(ga * pow(q, k, p))) % p
    assert z == sum(x * pow(xi, w.count("D"), p) for w, x in v.items()) % p
    total = sum(v.values()) % p
    return zeros.pop(), total == 0


sizes = [(n, r) for r in range(5) for n in range(1, 5) if n + r <= 5]
for L in (0, 2, 3, 4, 5, 6):
    p = prime(L or 1)
    q = 0
    while not (order(q, p, L) if L else q > 1):
        q = random.randrange(2, p)
        if L:
            q = pow(q, (p - 1) // L, p)
    n0 = n1 = n2 = 0
    for n, r in sizes:
        for i in [None] + list(range(r, r + n)):
            w, t = check(p, q, n, r, i)
            n0 += 1
            n1 += w
            n2 += t and not w
            assert w == (i is not None)
            if i is None:
                assert t == (L > 0 and (n + r) % L < r % L)
    print("q %s: %d points on the singular line, all weights 0 at %d, total 0 but no weight 0 at %d; product formulas hold"
          % ("of order %d" % L if L else "generic", n0, n1, n2))
