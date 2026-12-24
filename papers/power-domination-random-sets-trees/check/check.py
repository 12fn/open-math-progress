"""Tests every statement of the paper on small or medium trees. Standard library only, one process, about ten seconds.
These are tests. The proofs in the paper do not use them. "planted" lines put an error in on purpose; it must be noticed."""
import os
import random
import sys
from fractions import Fraction as Q
from math import comb, erf, exp, floor, log, pi, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from power_trees import (counts, criterion, lam, law, least, missing, neighbours, observed, size, threshold, tree)  # noqa: E402

bad = 0


def ok(test, text):
    global bad
    bad += not test
    print(("ok   " if test else "FAIL ") + text)


def planted(noticed, text):
    ok(noticed, f"planted: {text}: noticed")


# ---- 1. all subsets of small trees, from the definition

def wins(ch, ht, S):
    """The game of Section 5, by brute force: can A win?"""
    def breaker(v):                                             # token at v
        if S >> v & 1:
            return False
        if not ch[v]:
            return True
        return (all if ht[v] % 2 == 0 else any)(breaker(c) for c in ch[v])
    for v in range(len(ch)):
        if ht[v] % 2 and not S >> v & 1 and sum(breaker(c) for c in ch[v]) >= 2:
            return False
    return not (ht[0] % 2 == 0 and breaker(0))


cases = [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 2), (3, 2), (2, 3)]
same = game = rec = True
three = noroot = False
for m, h in cases:
    ch, ht = tree(m, h)
    nb, n = neighbours(m, h), size(m, h)
    a = [0] * (n + 1)
    for S in range(1 << n):
        pd = observed(nb, S) == (1 << n) - 1
        a[n - bin(S).count("1")] += pd
        same &= pd == criterion(ch, ht, S)
        game &= pd == wins(ch, ht, S)
        three |= pd != criterion(ch, ht, S, need=3)
        noroot |= pd != criterion(ch, ht, S, root=False)
    rec &= a == counts(m, h)
    if (m, h) == (2, 2):
        ok(sum(a) == 94 and a[3] == 33, "7 vertices: 94 of 128 sets work, 33 of the 35 sets of size 4 (Example 1 of the source)")
        planted(counts(2, 2, plant=1) != a, "factor m left out in the recursion")
ok(same, f"Lemma 1 against the definition, all subsets, (m,h) = {cases}")
ok(game, "the game of Section 5, all these subsets")
ok(rec, "Proposition 1 gives the counts of all sizes for these trees")
planted(three, "three children instead of two in 'bad'")
planted(noroot, "the condition on the root left out")
rnd = random.Random(1)
good = total = 0
fine = True
for m, h in [(2, 4), (2, 5), (3, 3), (4, 2), (5, 2), (4, 3)]:
    ch, ht = tree(m, h)
    nb, n = neighbours(m, h), size(m, h)
    for _ in range(300):
        q = rnd.choice([0.03, 0.08, 0.15, 0.25])
        S = sum(1 << v for v in range(n) if rnd.random() > q)
        pd = observed(nb, S) == (1 << n) - 1
        fine &= pd == criterion(ch, ht, S)
        good += pd
        total += 1
ok(fine, f"Lemma 1 for random sets in larger trees: {total} sets, {good} work")
ok([sum(counts(2, h)) for h in range(5)] == [1, 7, 94, 19192, 736100224], "totals 1, 7, 94, 19192 as printed in the source, then 736100224")

# ---- 2. the remarks

trees = [(2, h) for h in range(1, 8)] + [(3, h) for h in range(1, 6)] + [(4, h) for h in range(1, 5)] + [(5, 1), (5, 2), (5, 3)]
lit = opt = True
for m, h in trees:
    n, M = size(m, h), m ** (h - 1)
    a = counts(m, h)
    lit &= all(a[u] == comb(n, u) for u in range(3)) and a[3] == comb(n, 3) - M * comb(m, 2)
    opt &= max(u for u in range(n + 1) if a[u]) == n - M and a[n - M] == least(m, h) and (m == 2 or a[n - M] == 1)
ok(lit, f"all sets of size n - 2 work, and m^(h-1) C(m,2) sets of size n - 3 fail: {len(trees)} trees")
ok(opt, "least size m^(h-1); number of optimal placements: 1 for m >= 3, the short recursion for m = 2")
ok([least(2, h) for h in range(1, 6)] == [3, 5, 65, 2625, 15290625], "3, 5, 65, 2625, 15290625 optimal placements for m = 2")

# ---- 3. Lemma 2: the number Y of bad clusters

def series_power(g, e, top):
    r = [1] + [0] * top
    while e:
        if e & 1:
            r = [sum(g[i] * r[k - i] for i in range(min(k, len(g) - 1) + 1)) for k in range(top + 1)]
        e >>= 1
        if e:
            g = [sum(g[i] * g[k - i] for i in range(max(0, k - len(g) + 1), min(k, len(g) - 1) + 1))
                 for k in range(min(top, 2 * len(g) - 2) + 1)]
    return r


def beta(m, n, u):
    """Probability that a given cluster is bad, by direct counting."""
    return Q(sum(comb(m, i) * comb(n - m - 1, u - 1 - i) for i in range(2, m + 1) if u - 1 - i >= 0), comb(n, u))


worst, pois, tail, drop = {}, 0, 0, 0
for m, h in [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2), (5, 3)]:
    n, M = size(m, h), m ** (h - 1)
    a = counts(m, h)
    for t in (Q(0), Q(1, 2)):
        g = [Q(comb(m + 1, j)) - (1 - t) * (comb(m, j - 1) if j >= 3 else 0) for j in range(m + 2)]
        if t:
            g = [int(2 * x) for x in g]                         # clear the denominators
        else:
            g = [int(x) for x in g]
        free = [comb(n - (m + 1) * M, j) for j in range(n - (m + 1) * M + 1)]
        w = series_power(g, M, n)
        for u in range(1, n + 1):
            p = Q(sum(free[i] * w[u - i] for i in range(min(u, len(free) - 1) + 1)), comb(n, u)) / (2 ** M if t else 1)
            l1 = M * beta(m, n, u)
            e = abs(float(p) - exp(-float(l1) * float(1 - t))) * n * n / (u * u)
            if t:
                pois = max(pois, e)
            else:
                worst[m] = max(worst.get(m, 0), e)
                tail = max(tail, float((p - Q(a[u], comb(n, u))) * Q(n, u) ** (11 if h >= 3 else 5) / n))
                drop |= p < Q(a[u], comb(n, u))
ok(max(worst.values()) < 2 and pois < 2, "Lemma 2: |P(Y = 0) - exp(-lambda')| n^2/u^2, largest value over all u: "
   + ", ".join(f"m = {m}: {x:.2f}" for m, x in sorted(worst.items())) + f"; with t = 1/2: {pois:.2f}")
ok(not drop and tail < 1, "large obstructions: p <= P(Y = 0), and the difference is at most n (u/n)^11 for h >= 3 in these trees")
planted(max(abs(float(Q(counts(2, 7)[u], comb(255, u))) - exp(-2 * lam(2, 255, u))) for u in range(1, 256)) > 0.1,
        "lambda twice as large")

# ---- 4. Theorem 1

print("     n - k_alpha exactly, and the main terms of (3):")
alphas = [(99, 100), (9, 10), (1, 2), (1, 10)]
near, worst = True, {}
for m, h in [(2, 8), (2, 10), (2, 11), (3, 5), (3, 6), (3, 7), (4, 4), (4, 5), (4, 6), (5, 4), (5, 5)]:
    n = size(m, h)
    top = floor(3 * n ** (2 / 3))
    a = counts(m, h, top)
    p = [a[u] / comb(n, u) for u in range(top + 1)]
    e2 = max(abs(p[u] - law(m, n, u)) for u in range(top + 1)) * n ** (2 / 3)
    e1 = max(abs(p[u] - law(m, n, u, 0)) for u in range(top + 1))
    worst.setdefault(m, []).append((n, e2, e1))
    row = [(threshold(a, n, x), missing(m, n, x[0] / x[1])) for x in alphas]
    near &= all(abs(s - t) < 3 for s, t in row)
    print(f"     m = {m}, n = {n:5d}:  " + "   ".join(f"alpha = {x[0] / x[1]:g}: {s}, {t:.1f}" for x, (s, t) in zip(alphas, row)))
ok(near, "formula (3): the difference is less than 3 in all these cases")
ok(all(e < 2.1 for r in worst.values() for _, e, _ in r), "Theorem 1: n^(2/3) times the largest error of (2) for u <= 3 n^(2/3): "
   + "; ".join(f"m = {m}: " + ", ".join(f"{e:.2f}" for _, e, _ in r) for m, r in worst.items()))
ok(all(0.2 < e1 * n ** (1 / 3) < 0.7 for m in (3, 4, 5) for n, _, e1 in worst[m]),
   "without the second term the error is of order n^(-1/3) for m = 3, 4, 5: "
   + "; ".join(f"m = {m}: " + ", ".join(f"{e1 * n ** (1 / 3):.2f}" for n, _, e1 in worst[m]) for m in (3, 4, 5)))
n = size(5, 5)
a = counts(5, 5, floor(3 * n ** (2 / 3)))
planted(max(abs(a[u] / comb(n, u) - law(5, n, u, 1 / 3)) for u in range(len(a))) * n ** (2 / 3) > 4, "1/3 instead of 2/3 in (2)")
planted(max(abs(threshold(a, n, x) - missing(5, n, x[0] / x[1], 1 / 9)) for x in alphas) > 5, "1/9 instead of 2/9 in (3)")
n = 2047
a = counts(2, 10, 300)
ok(threshold(a, n, (1, 2)) == 226 and least(2, 10) > 0, f"n = 2047: k_(1/2) = {n - 226}, share {a[226] / comb(n, 226):.4f}, formula {law(2, n, 226):.4f}; "
   f"next size down {a[227] / comb(n, 227):.4f}; k_(99/100) = {n - threshold(a, n, (99, 100))}; best placement {2 ** 9}")

# ---- 5. product formula and limit theorems

def product(m, h, x):
    n, q = size(m, h), 1 / (1 + x)
    s, N, t = q, (1 + x) ** n, None
    for j in range(1, h + 1):
        if j % 2:
            one = m * s * (1 - s) ** (m - 1)
            rho = 1 - q + q * ((1 - s) ** m + one)
            N *= rho ** (m ** (h - j))
            t = q * one / rho
        else:
            s = q * t ** m
    return N * (1 - s) if h % 2 == 0 else N


fine = True
for m, h in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 2)]:
    a, n = counts(m, h), size(m, h)
    for x in (Q(1), Q(1, 3), Q(5, 2)):
        fine &= sum(c * x ** (n - u) for u, c in enumerate(a)) == product(m, h, x)
ok(fine, "product formula (4), exact fractions, 8 trees, 3 values of x")


def law_of_K(a, x):
    """Mean, variance and distribution of the size K, weights x^k (in floating point, from exact counts)."""
    n = len(a) - 1
    w = [(log(a[n - k]) + k * log(x) if a[n - k] else None) for k in range(n + 1)]
    top = max(v for v in w if v is not None)
    w = [exp(v - top) if v is not None else 0.0 for v in w]
    s = sum(w)
    mu = sum(k * v for k, v in enumerate(w)) / s
    return mu, sum((k - mu) ** 2 * v for k, v in enumerate(w)) / s, [v / s for v in w], top + log(s)


var = True
loc, kol, dens = {}, {}, {}
for m, hs in [(2, (7, 8, 9, 10)), (3, (4, 5, 6)), (4, (4, 5))]:
    for h in hs:
        a, n = counts(m, h), size(m, h)
        for x in (0.5, 1, 3):
            mu, V, P, _ = law_of_K(a, x)
            p = x / (1 + x)
            var &= V >= p * p * (1 - p) * m ** h
            r = sqrt(2 * pi * V)
            e = max(abs(r * P[k] - exp(-(k - mu) ** 2 / (2 * V))) for k in range(n + 1))
            loc.setdefault(m, []).append(e * sqrt(n))
            c = d = 0
            for k in range(n + 1):
                f0, f1 = ((1 + erf((k + s - mu) / sqrt(2 * V))) / 2 for s in (0, 1))
                c += P[k]
                d = max(d, abs(c - f0), abs(c - f1))
            kol.setdefault(m, []).append(d * sqrt(n))
        for share in (0.4, 0.6, 0.9):
            k = round(share * n)
            lo, hi = log(1e-3), log(1e3)
            for _ in range(45):
                y = (lo + hi) / 2
                lo, hi = (y, hi) if law_of_K(a, exp(y))[0] < k else (lo, y)
            mu, V, P, _ = law_of_K(a, exp(lo))
            dens.setdefault(m, []).append(abs(1 / (P[k] * sqrt(2 * pi * V)) - 1) * n)
ok(var, "Lemma 4: variance at least p^2 q m^h, x = 1/2, 1, 3, nine trees with n <= 2047")
ok(max(max(v) for v in loc.values()) < 1.5, "Theorem 2, sqrt(n) times the largest local error: at most "
   + ", ".join(f"{max(v):.2f} (m = {m})" for m, v in loc.items()))
ok(max(max(v) for v in kol.values()) < 1.5, "Theorem 2, sqrt(n) times the largest distance to the normal distribution function: at most "
   + ", ".join(f"{max(v):.2f} (m = {m})" for m, v in kol.items()))
ok(max(max(v) for v in dens.values()) < 3, "Theorem 3, n times the relative error, k/n = 0.4, 0.6, 0.9: at most "
   + ", ".join(f"{max(v):.2f} (m = {m})" for m, v in dens.items()))
planted(abs(sqrt(2 * pi * 2 * V) * P[k] - 1) * n > 100, "variance twice as large in Theorem 3")
G = {m: exp((log(sum(counts(m, h))) + log(2) / (m - 1)) / m ** h) for m, h in ((2, 9), (3, 6), (4, 5))}
G0 = {m: exp((log(sum(counts(m, h))) + log(2) / (m - 1)) / m ** h) for m, h in ((2, 7), (3, 5), (4, 4))}
ok(all(abs(G[m] - G0[m]) < 1e-11 for m in G), "constants G_m of the total number of sets: " + ", ".join(f"{G[m]:.8f}" for m in G))
print("ALL TESTS PASS" if not bad else f"{bad} TESTS FAILED")
sys.exit(bool(bad))
