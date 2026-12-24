"""Exact polynomials with integer coefficients, for n <= 75. Only the standard library. Based on a program of the referee of the notes.
  python3 exact.py small      f_n, g_n, t_n for n <= 11: brute force for n = 3, 4, 5, and every statement of the paper about n <= 11
  python3 exact.py 11 75      4y t_n - 3 f_n^2 > 0 for n = 11..75 and all y in [1/2, 1]"""
import sys
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from math import comb, factorial, lcm


def need(ok, what):
    if not ok:
        raise SystemExit("NOT VERIFIED: " + what)


# ---- polynomials: lists of integers, constant term first
def mul(a, b):
    """long factors are packed into one big integer each"""
    if not a or not b:
        return []
    if min(len(a), len(b)) < 6:
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, z in enumerate(b):
                r[i + j] += x * z
        return r
    size = (max(map(abs, a)).bit_length() + max(map(abs, b)).bit_length() + min(len(a), len(b)).bit_length() + 9) // 8

    def pack(v):
        return int.from_bytes(b"".join(max(x, 0).to_bytes(size, "little") for x in v), "little") - int.from_bytes(b"".join(max(-x, 0).to_bytes(size, "little") for x in v), "little")
    c = pack(a) * pack(b)
    sign, c, n = (-1 if c < 0 else 1), abs(c), len(a) + len(b) - 1
    raw, out, carry, full = c.to_bytes(size * (n + 1), "little"), [], 0, 1 << (8 * size)
    for i in range(n):
        x = int.from_bytes(raw[i * size:(i + 1) * size], "little") + carry
        carry = int(2 * x >= full)
        out.append(sign * (x - full * carry))
    return out


def add(a, b, c=1):
    r = a + [0] * (len(b) - len(a))
    for i, x in enumerate(b):
        r[i] += c * x
    return r


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def value(a, x):
    r = Q(0)
    for c in reversed(a):
        r = r * x + c
    return r


def shift(a):                              # a(v + 1), by partial sums
    r, out = a[::-1], []
    while r:
        r = list(accumulate(r))
        out.append(r.pop())
    return out


def on(a, lo, hi):                         # a positive multiple of a(lo + (hi-lo) v), with integer coefficients
    lo, h, r = Q(lo), Q(hi) - Q(lo), []
    for c in reversed(a):
        r = add(add([lo * z for z in r], [Q(0)] + [h * z for z in r]), [Q(c)])
    m = lcm(*(z.denominator for z in r))
    return [int(z * m) for z in r]


def positive(q):
    """number of pieces of a proof of q > 0 on [0,1], or None. On a piece, v = 1/(1+w): if (1+w)^N q(1/(1+w)) has no negative
    coefficient and q is positive at both ends, then q > 0 there. Otherwise the piece is halved."""
    N, todo, pieces = len(q) - 1, [(q, 0)], 0
    while todo:
        q, depth = todo.pop()
        if q[0] <= 0 or sum(q) <= 0 or depth > 40:
            return None
        if min(shift(q[::-1])) >= 0:
            pieces += 1
            continue
        h = [c << (N - i) for i, c in enumerate(q)]
        todo += [(shift(h), depth + 1), (h, depth + 1)]
    return pieces


# ---- percolation, polynomials in y = 1 - p/2
def percolation(N):
    d = [None, [1]]                        # d[k]: K_k is connected
    for k in range(2, N + 1):
        s = [1]
        for i in range(1, k):
            s = add(s, [0] * (i * (k - i)) + [comb(k - 1, i - 1) * c for c in d[i]], -1)
        d.append(trim(s))
    f = [None, None]                       # f[n]: a, s are in different components
    for n in range(2, N + 1):
        s = []
        for k in range(1, n):
            s = add(s, [0] * (k * (n - k)) + d[k], comb(n - 2, k - 1))
        f.append(trim(s))
    return d, f


def three(d, f, n):                        # t_n: a, s, b are in three different components
    s = []
    for k in range(1, n - 1):
        s = add(s, [0] * (k * (n - k)) + mul(d[k], f[n - k]), comb(n - 3, k - 1))
    return trim(s)


# ---- the oriented model, polynomials in u = p/2
def oriented(N):
    """g_n and f_n. I = the strong component of s, J = the other vertices reached from s, K = the other vertices that reach s, R = the rest.
    T[i,j] = P(no arc from J to I, and every vertex of J is reached from I), S[i] = P(strongly connected)."""
    Y, Z = [[1]], [[1]]                    # y^e and (1-p)^e
    for _ in range(N * N):
        Y.append(add(Y[-1], [0] + Y[-1], -1))
        Z.append(add(Z[-1], [0] + Z[-1], -2))
    T, S, G, F = {}, {}, {}, {}
    for i in range(1, N + 1):
        for j in range(N + 1 - i):
            s = Y[i * j]
            for l in range(j):
                s = add(s, mul(mul(T[i, l], Z[i * (j - l)]), Y[l * (j - l)]), -comb(j, l))
            T[i, j] = trim(list(s))

    def choose(m, *parts):
        if min(parts) < 0:
            return 0
        r = factorial(m)
        for z in parts:
            r //= factorial(z)
        return r
    for n in range(1, N + 1):
        s, g, f = [1], [], []
        for i in range(1, n):
            for j in range(n - i + 1):
                for k in range(n - i - j + 1):
                    r = n - i - j - k
                    c = mul(mul(mul(S[i], mul(T[i, j], T[i, k])), Y[j * k + r * (j + k)]), Z[r * i])
                    s = add(s, c, -choose(n - 1, i - 1, j, k, r))
                    if n > 2:              # a is not in I or K, b is not in I or J
                        m = choose(n - 3, i - 1, j - 1, k - 1, r) + choose(n - 3, i - 1, j - 1, k, r - 1) + choose(n - 3, i - 1, j, k - 1, r - 1) + choose(n - 3, i - 1, j, k, r - 2)
                        g = add(g, c, m)
                        f = add(f, c, choose(n - 2, i - 1, j - 1, k, r) + choose(n - 2, i - 1, j, k, r - 1))
        S[n], G[n], F[n] = trim(s), trim(g), trim(f)
    return G, F


def brute(n):
    """all 3^(n(n-1)/2) oriented graphs: the polynomials of a-/->s and s-/->b; of a-/->s; of a-/->s, s-/->b and a-/->b"""
    pairs, count = list(combinations(range(n), 2)), {}
    a, s, b = 0, 1, 2
    for state in product((0, 1, 2), repeat=len(pairs)):
        out = [1 << i for i in range(n)]
        for (i, j), z in zip(pairs, state):
            if z:
                out[(i, j)[z - 1]] |= 1 << (j, i)[z - 1]

        def reach(v):
            seen, new = 1 << v, 1 << v
            while new:
                more = 0
                for w in range(n):
                    if new >> w & 1:
                        more |= out[w]
                new, seen = more & ~seen, seen | more
            return seen
        ra, rs = reach(a), reach(s)
        key = (len(pairs) - state.count(0), not ra >> s & 1, not rs >> b & 1, not ra >> b & 1)
        count[key] = count.get(key, 0) + 1
    res = []
    for want in (lambda A, B, C: A and B, lambda A, B, C: A, lambda A, B, C: A and B and C):
        s = []
        for (m, *e), c in count.items():
            if want(*e):
                q = [1]
                for _ in range(len(pairs) - m):
                    q = mul(q, [1, -2])
                s = add(s, [0] * m + q, c)
        res.append(trim(s))
    return res


def in_u(P):                               # from y to u = 1 - y
    r = []
    for c in reversed(P):
        r = add(mul(r, [1, -1]), [c])
    return trim(r)


def small():
    d, f = percolation(11)
    G, F = oriented(11)
    for n in (3, 4, 5):
        g, f1, t = brute(n)
        need(g == G[n] and f1 == F[n] and t == in_u(three(d, f, n)), "brute force")
        print("n=%d: g, f and t agree with all %d oriented graphs" % (n, 3 ** (n * (n - 1) // 2)))
    print("\ncovariance and relative covariance at p = 1/2")
    X, C = {}, {}
    for n in range(3, 12):
        need(F[n] == in_u(f[n]), "McDiarmid's lemma")
        ff = mul(F[n], F[n])
        X[n], C[n] = add(mul([4, -4], G[n]), ff, -3), add(G[n], ff, -1)
        g, c = value(G[n], Q(1, 4)), value(C[n], Q(1, 4))
        print("n=%-2d  covariance %s = %.6f   relative %.6f" % (n, c if n < 6 else "...", c, c / g))
    print("\ncovariance at p = 1:", ", ".join("n=%d: %s" % (n, value(C[n], Q(1, 2))) for n in range(3, 7)))
    print("\n4y g - 3f^2 as a function of p (the sign of: relative covariance minus (2p-1)/3)")
    grid, h = 10000, Q(1, 20000)           # p = k/10000, u = k/20000
    for n in range(3, 12):
        sign = [value(X[n], Q(k, 100)) > 0 for k in range(51)]
        cuts = [k for k in range(50) if sign[k] != sign[k + 1]]
        edges, text = [0], []
        for k in cuts:                     # narrow the change of sign to 1/10000
            lo, hi = 200 * k, 200 * (k + 1)
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (mid, hi) if (value(X[n], mid * h) > 0) == sign[k] else (lo, mid)
            edges += [lo, hi]
        edges.append(grid)
        for i in range(0, len(edges), 2):
            lo, hi, plus = edges[i], edges[i + 1], i % 4 == 0
            pieces = positive(on([c if plus else -c for c in X[n]], lo * h, hi * h))
            need(pieces, "sign on a whole interval")
            text.append("%s for %.4f <= p <= %.4f" % ("> 0" if plus else "< 0", lo / grid, hi / grid))
        print("n=%-2d  %s" % (n, "; ".join(text)))
    need(all(positive(on(X[n], 0, Q(1, 2))) for n in (8, 9, 10, 11)), "Conjecture 6.4 for n = 8..11")
    print("\ncovariance > 0 for all 1/2 <= p <= 1: n =", ", ".join(str(n) for n in range(3, 12) if positive(on(C[n], Q(1, 4), Q(1, 2)))))
    bad = [n for n in range(3, 12) if positive(on(add(mul([4, -4], in_u(three(d, f, n))), mul(F[n], F[n]), -3), 0, Q(1, 2))) is None]
    print("4y t - 3f^2 > 0 for all p fails for n =", ", ".join(map(str, bad)))
    p = Q(71, 100)
    r = value(C[7], p / 2) / value(G[7], p / 2)
    print("n=7, p=0.71: relative covariance %.6f, (2p-1)/3 = %.6f" % (r, (2 * p - 1) / 3))


def large(lo, hi):
    d, f = percolation(hi)
    for n in range(lo, hi + 1):
        D = trim(add(mul([0, 4], three(d, f, n)), mul(f[n], f[n]), -3))
        m = 3 * n - 6
        need(not any(D[:m]) and D[m] == 24 * (n - 3), "4y t - 3f^2 = y^(3n-6) (24(n-3) + ...)")
        H = D[m:]
        N = len(H) - 1
        need(N == n * n - 4 * n + 6 and sum(H) == 1, "degree and value at y = 1")
        pieces = positive(shift([c << (N - i) for i, c in enumerate(H)]))        # y = (1+v)/2
        need(pieces, "n = %d" % n)
        print("n=%d: H_n > 0 on [1/2,1], degree %d, pieces %d, H_n(1/2) = %.4f, 6n-25 = %d" % (n, N, pieces, value(H, Q(1, 2)), 6 * n - 25), flush=True)
    print("VERIFIED for n = %d..%d" % (lo, hi))


if __name__ == "__main__":
    if sys.argv[1] == "small":
        small()
    else:
        large(int(sys.argv[1]), int(sys.argv[2]))
