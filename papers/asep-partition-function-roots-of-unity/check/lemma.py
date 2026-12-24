"""The lemma on the numbers c_s, by residues only: c_0 = ... = c_n = 0 if and only if the closed rule (a) or (b) holds.

L is the order of q, tau = q^(-i) or no power of q, tau sigma = q^(-e). No field arithmetic is needed.
"""
import sys


def all_zero(L, r, n, i, e):
    for s in range(n + 1):
        if r % L + s % L >= L:                                              # [r+s choose s] = 0
            continue
        if i is not None and any((r + t - i) % L == 0 for t in range(s)):   # (tau q^r; q)_s = 0
            continue
        if any((2 * r + t - e) % L == 0 for t in range(s, n)):              # (tau sigma q^(2r+s); q)_(n-s) = 0
            continue
        return False
    return True


def rule_a(L, r, n, i, j):
    p, t = (i - r) % L, (j - r) % L
    return n >= p + t + 1 - (L if p + t + r % L >= 2 * L - 1 else 0)


def rule_b(L, r, n, e):
    R = r % L
    return R >= 1 and (1 + e - R) % L <= (n + r) % L <= R - 1


LA, LB = (int(x) for x in (sys.argv[1:3] or (8, 10)))
c = v = 0
for L in range(2, LA + 1):
    for r in range(2 * L):
        for i in range(L):
            for j in range(L):
                for n in range(1, 2 * L + 2):
                    z = all_zero(L, r, n, i, i + j)
                    assert z == rule_a(L, r, n, i, j), (L, r, n, i, j)
                    c, v = c + 1, v + z
print("(a) orders 2..%d, r < 2L, all i, j, n <= 2L + 1: %d cases, all c_s = 0 in %d, no mismatch" % (LA, c, v))
c = v = 0
for L in range(2, LB + 1):
    for r in range(3 * L):
        for e in range(L):
            for n in range(1, 4 * L + 1):
                z = all_zero(L, r, n, None, e)
                assert z == rule_b(L, r, n, e), (L, r, n, e)
                c, v = c + 1, v + z
print("(b) orders 2..%d, r < 3L, all e, n <= 4L: %d cases, all c_s = 0 in %d, no mismatch" % (LB, c, v))
