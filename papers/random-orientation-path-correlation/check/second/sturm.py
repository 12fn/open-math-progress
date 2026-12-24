"""Second program for n <= 10: exact polynomials, with another recursion for g_n (vertex by vertex), and Sturm's theorem. Only the standard library.
The recursion is that of the first author of the notes; the first program is based on the referee's, which was written without looking at this one.
Polynomials in y are integers, at y = 2^BITS."""
from fractions import Fraction as R
from math import comb, gcd

BITS, N = 600, 10
Y = 1 << BITS
y = lambda e: 1 << (BITS * e)
Z = [(2 * Y - 1) ** e for e in range(N * N + 1)]           # powers of 1-p = 2y-1

d = [None, 1]
for k in range(2, N + 1):
    d.append(1 - sum(comb(k - 1, i - 1) * d[i] * y(i * (k - i)) for i in range(1, k)))
f = [None, None] + [sum(comb(n - 2, k - 1) * d[k] * y(k * (n - k)) for k in range(1, n)) for n in range(2, N + 1)]

# j = size of the strong component of s, a = number of the other vertices reached from s, b = number of the other vertices that reach s, r = the rest
total, G = [0] * (N + 1), [0] * (N + 1)                    # G[n] = (n-1)(n-2) g_n
for j in range(1, N + 1):
    rest, W = N - j, {(0, 0): 1 - total[j]}
    for a in range(rest + 1):
        if a:
            W[a, 0] = W[0, a]
        for b in range(1, rest - a + 1):   # remove one vertex that reaches s; i = number of vertices that then reach s no longer
            W[a, b] = sum(comb(b - 1, i - 1) * W[a, b - i] * d[i] * y(i * a) * (y(j) - y(b - i) * Z[j]) * Z[(i - 1) * j] * y((i - 1) * (b - i)) for i in range(1, b + 1))
    for (a, b), w in W.items():
        for r in range(rest - a - b + 1):
            n = j + a + b + r
            m = comb(n - 1, j - 1) * comb(n - j, a) * comb(n - j - a, b) * w * Z[r * j] * y(r * (a + b))
            if n > j:
                total[n] += m
            if n >= 3:
                G[n] += m * (a * b + a * r + r * b + r * (r - 1))


def poly(v):
    out = []
    while v:
        c = v % Y
        if 2 * c >= Y:
            c -= Y
        if abs(c) >= 1 << (BITS - 8):
            raise SystemExit("coefficient too large")
        out.append(c)
        v = (v - c) // Y
    return out


def value(p, x):
    r = R(0)
    for c in reversed(p):
        r = r * x + c
    return r


def zeros_between(p, a, b):                # number of different zeros in (a, b], by a Sturm sequence of integer polynomials; p(a) p(b) is not 0
    q = [i * c for i, c in enumerate(p)][1:]
    chain = [p, q]
    while len(chain[-1]) > 1:
        r, q = list(chain[-2]), chain[-1]
        while len(r) >= len(q):            # r becomes a positive multiple of the remainder
            lead, s = r[-1], len(r) - len(q)
            r = [c * abs(q[-1]) for c in r]
            for i, c in enumerate(q):
                r[s + i] -= c * lead * (1 if q[-1] > 0 else -1)
            if r[-1]:
                raise SystemExit("division")
            while r and r[-1] == 0:
                r.pop()
        if not r:
            break
        g = 0
        for c in r:
            g = gcd(g, c)
        chain.append([-c // g for c in r])
    count = []
    for x in (a, b):
        signs = [v > 0 for v in (value(c, x) for c in chain) if v]
        count.append(sum(u != v for u, v in zip(signs, signs[1:])))
    if value(p, a) == 0 or value(p, b) == 0:
        raise SystemExit("zero at an end")
    return count[0] - count[1]


ok = True
for n in range(3, N + 1):
    m = (n - 1) * (n - 2)
    D, C = poly(4 * Y * G[n] - 3 * m * f[n] ** 2), poly(G[n] - m * f[n] ** 2)
    zeros = zeros_between(D, R(1, 2), R(1))
    pos = value(C, R(1, 2)) > 0 and value(C, R(3, 4)) > 0 and zeros_between(C, R(1, 2), R(3, 4)) == 0
    print("n=%-2d  covariance at p=1/2: %.6f, at p=1: %.6f;  > 0 on 1/2 <= p <= 1: %-5s  zeros of 4y g - 3f^2 for 0 <= p <= 1: %d, value at p=1: %.3e"
          % (n, value(C, R(3, 4)) / m, value(C, R(1, 2)) / m, pos, zeros, value(D, R(1, 2)) / m), flush=True)
    ok = ok and pos == (n >= 6) and (zeros == 0 and value(D, R(1)) > 0) == (n >= 8)
if not ok:
    raise SystemExit("NOT VERIFIED")
print("VERIFIED: Conjecture 6.4 for n = 8, 9, 10; it fails for n = 3..7; the covariance is positive for n = 6..10 and all p >= 1/2")
