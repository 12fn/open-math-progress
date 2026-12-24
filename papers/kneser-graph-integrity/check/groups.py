"""Section 5: the proof of Theorem 2 with the exact numbers of one pair (n, k). All decisions in integers and fractions.
Suppose |F| - c_1 = alpha. m = number of k-sets missing in the best star, s = m + c_1 = number of kept sets outside it.
Part 1: for every c_1 = 1..alpha a bound for m from the spectral step.
Part 2: for every s and the largest m that part 1 allows, a contradiction from Kruskal-Katona and grouping.
Usage: groups.py          k = 3, n = 13..16 and k = 4, n = 18..31, and two false cases that must stay open
       groups.py k5       k = 5, n = 23..39"""
import sys
from fractions import Fraction as Q
from math import comb, isqrt

D = 10**9


def up(x):                                              # rational upper bound of the square root of x >= 0
    return Q(isqrt(x.numerator * D * D // x.denominator) + 1, D)


def missing(n, k):
    """for c_1 = 1..alpha: the largest possible m, or -1 if c_1 is impossible"""
    N, al = comb(n, k), comb(n - 1, k - 1)
    l1, l2, l3 = (Q(comb(n - k - j, k - j), comb(n - k, k)) for j in (1, 2, 3))
    w = Q(k * (n - k), n * (n - 1))
    c4 = -Q(2 * k * (k - 1) * (n - k) * (n - k - 1), (n - 1) * (n - 2)**2 * (n - 3))
    B = 2 * (1 - Q(n - 1, k * (n - k))) * (1 + Q(4 * n * n - 13 * n + 12, (n - 3) * (n - 2)**2)) + c4 / (n * w * w)
    root = up(B)                                        # E g_2^2 <= B W_1^2, from s_4 >= A^2/n
    theta = Q((n - 2 * k) * (n - 1), (n - k) * (n - 2))
    out = []
    for c in range(1, al + 1):
        mu, g = Q(al + c, N), Q(c, N)
        T = mu - mu * mu
        U = mu * (g * (1 - l2) + l2)
        w0 = (mu * mu - U - l3 * T) / (l1 - l3)         # W_1 >= w0 + r W_2
        r = (l2 + l3) / (l1 - l3)
        if w0 > T:
            out.append(-1)
            continue
        if w0 <= 0:
            out.append(al)
            continue
        # least value of (w0 + r x^2)/mu - root x for 0 <= x <= sqrt((T-w0)/(1+r))
        x = min(up((T - w0) / (1 + r)), root * mu / (2 * r))
        d = mu + ((w0 + r * x * x) / mu - root * x - mu) / theta
        out.append(min(al, int((1 - d) * al)) if d <= 1 else -1)
    return out


def shadow(x, a, b):
    """Kruskal-Katona: least number of b-sets in the shadow of x sets of size a >= b"""
    r = 0
    while x > 0 and b >= 0:
        y = a
        while comb(y + 1, a) <= x:
            y += 1
        r += comb(y, b)
        x -= comb(y, a)
        a, b = a - 1, b - 1
    return r


def run(n, k):
    al = comb(n - 1, k - 1)
    top = min(2 * al, comb(n - 1, k))                   # s <= 2 alpha
    KK = [0] + [shadow(x, n - 1 - k, k - 1) for x in range(1, top + 1)]
    assert all(KK[i] <= KK[i + 1] for i in range(top))
    M, reach = {}, 0                                    # s -> largest m = s - c, from the least c with s <= c + m(c)
    for c, m in enumerate(missing(n, k), 1):
        for s in range(max(reach + 1, c), min(c + m, top) + 1):
            M[s] = s - c
        reach = max(reach, c + m)
    sizes, t = [], 1
    while t <= top:
        sizes.append(t)
        t += 1 if t < 20 else t // 20
    left = 0
    for s, m in M.items():
        lo, hi = 0, s                                   # f = largest size of a part: KK(f) + f <= s
        while lo < hi:
            x = (lo + hi + 1) // 2
            lo, hi = (x, hi) if KK[x] + x <= s else (lo, x - 1)
        f = lo
        # groups of size at least t, each smaller than t + f, and less than t sets left over
        for t in sizes if f else []:
            if t > s:
                left += 1
                break
            r = -(-(s - t + 1) // (t + f - 1))
            if r * KK[t] > al + (r - 1) * m:
                break
        else:
            left += f > 0                               # f = 0 is impossible, so it needs no group
    print(f"k={k} n={n}: alpha={al}, {len(M)} values of s, unresolved {left}", "PROVED" if not left else "not decided")
    sys.stdout.flush()
    return not left


if len(sys.argv) > 1 and sys.argv[1] == "k5":
    assert all([run(n, 5) for n in range(23, 40)])
else:
    assert all([run(n, 3) for n in range(13, 17)])
    assert all([run(n, 4) for n in range(18, 32)])
    assert not run(10, 4) and not run(12, 5)            # the conjecture is false there
    run(17, 4)
