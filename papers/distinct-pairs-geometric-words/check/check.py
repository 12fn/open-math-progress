"""Tests of the formulas and statements in paper/paper.pdf, and the numbers quoted there. Python standard library only.
No proof depends on this program. Lines with "exact" use fractions; the others use floating point or 60 decimal digits.
At the end each test is run again with a planted error, and has to notice it."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, exp, expm1, log, sqrt
from random import Random
import pairs as pr

getcontext().prec = 60


# ---------------------------------------------------------------- two independent ways to the probability of avoiding pairs
def matrix(prs, P, n):
    """P(no pair of prs in a word of length n), with the transfer matrix on the letters of prs and one letter "other"."""
    J = sorted({x for a in prs for x in a})
    v = [P[x] for x in J]
    v.append(1 - sum(v))
    d = len(v)
    M = [[v[c] * 0 if a < d - 1 and c < d - 1 and (J[a], J[c]) in prs else v[c] for c in range(d)] for a in range(d)]
    m = n - 1
    while m:
        if m & 1:
            v = [sum(v[i] * M[i][j] for i in range(d)) for j in range(d)]
        m >>= 1
        if m:
            M = [[sum(M[i][k] * M[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
    return sum(v)


def clusters(prs, P, n, e=0):
    """The same from the coefficients of 1/(1 - z + g(z)); g_r is (-1)^r times the weight of the words of length r in
    which all neighbours are forbidden pairs"""
    ends, g = {}, [0, 0]
    for a, b in prs:
        ends[b] = ends.get(b, 0) + P[a] * P[b]
    for r in range(2, n + 1):
        g.append((-1) ** r * sum(ends.values()) * (1 + e))
        new = {}
        for a, b in prs:
            if a in ends:
                new[b] = new.get(b, 0) + ends[a] * P[b]
        ends = new
    c = [Q(1)]
    for m in range(1, n + 1):
        c.append(c[m - 1] - sum(g[r] * c[m - r] for r in range(2, m + 1)))
    return c[n]


LAW = {1: Q(1, 2), 2: Q(1, 4), 3: Q(1, 8), 4: Q(1, 8)}


def words(n):
    for w in product(LAW, repeat=n):
        pw = Q(1)
        for x in w:
            pw *= LAW[x]
        yield pw, set(zip(w, w[1:]))


def small_words(e=0):
    """all words of length n over 4 letters: probabilities of avoiding, and mean and variance of X_1 and X_3"""
    allp, k = list(product(LAW, repeat=2)), 0
    assert {t for t in zip((1, 2, 1, 1, 3, 1, 2), (2, 1, 1, 3, 1, 2, 1))} == {(1, 1), (1, 2), (2, 1), (1, 3), (3, 1)}
    for n in (2, 3, 4, 5, 6):
        W = list(words(n))
        A = {}
        for s in [(a,) for a in allp] + list(combinations(allp, 2)):
            A[s] = matrix(s, LAW, n)
            assert A[s] == clusters(s, LAW, n, e)
            if n < 6 or k % 7 == 0:
                assert A[s] == sum(x for x, t in W if not t & set(s))
            k += 1
        for test in (lambda a: a[0] == a[1], lambda a: a[0] != a[1]):
            S = [a for a in allp if test(a)]
            m1 = sum(x * len(t & set(S)) for x, t in W)
            m2 = sum(x * len(t & set(S)) ** 2 for x, t in W)
            var = sum(A[a,] * (1 - A[a,]) for a in S) + 2 * sum(A[s] - A[s[0],] * A[s[1],] for s in combinations(S, 2))
            assert m1 == sum(1 - A[a,] for a in S) and m2 - m1 ** 2 == var
    return f"exact, all words of length 2 to 6 over 4 letters: {k} probabilities, mean and variance of X_1 and X_3"


# ---------------------------------------------------------------- the variance for geometric letters
def smallest_zero(e=0):
    """pairs.py uses only the smallest zero of 1 - z + g(z)"""
    worst, k = 0, 0
    for p in ("0.25", "0.5", "0.9"):
        P = {i: D(p) * (1 - D(p)) ** (i - 1) for i in range(1, 12)}
        F = {i: float(x) for i, x in P.items()}
        for n in (100, 1000, 10 ** 6):
            for i, j, l in ((1, 2, 3), (2, 1, 3), (3, 5, 4), (6, 1, 2), (4, 3, 8)):
                for value, s in ((pr.one(n, F[i] * F[j] + e), [(i, j)]),
                                 (pr.one(n, F[i] * F[j] + F[i] * F[l]), [(i, j), (i, l)]),
                                 (pr.chain(n, F[i] * F[j] + F[j] * F[l], F[i] * F[j] * F[l]), [(i, j), (j, l)]),
                                 (pr.reverse(n, F[i] * F[j], F[i] + F[j]), [(i, j), (j, i)])):
                    x = float(matrix(s, P, n).ln())
                    worst = max(worst, abs(value / x - 1) if x < -1e-3 else abs(value - x))
                    k += 1
    assert worst < 1e-9
    return f"smallest zero against transfer matrix with 60 digits: {k} cases, relative difference below 1e-9"


def grouping(e=0):
    """the sum over levels in pairs.moments against the plain sum over all pairs of pairs"""
    for p, n, U in ((0.9, 1000, 13), (0.75, 200, 16)):
        P = [0] + [p * (1 - p) ** i for i in range(U)]
        S = [(i, j) for i in range(1, U) for j in range(1, U) if i != j and i + j <= U]
        x = {a: matrix([a], P, n) for a in S}
        var = sum(t * (1 - t) for t in x.values()) + 2 * sum(matrix(s, P, n) - x[s[0]] * x[s[1]] for s in combinations(S, 2))
        mean, v = pr.moments(p, n, small=1e-12, large=700, e=e)
        assert abs(var - v) < 1e-4 and abs(sum(1 - t for t in x.values()) - mean) < 1e-4
    return "variance of X_3: sum over levels equals the plain sum over pairs of pairs"


def table(e=0):
    """the table of the paper, and the values printed in the source for p = 1/4, n = 500000 (mean 750.195, variance 129.889)"""
    out = []
    for p in (0.25, 0.5, 0.75, 0.9):
        out.append(f"        p = {p}: " + "  ".join(f"{pr.moments(p, 10 ** k, small=1e-10)[1]:8.3f}" for k in (3, 4, 5, 7)))
    m, v = pr.moments(0.25, 500000, small=1e-10)
    assert abs(m - 750.195 + e) < 1e-3 and abs(v - 129.889) < 0.2
    return "exact Var X_3 for n = 10^3, 10^4, 10^5, 10^7\n" + "\n".join(out) + f"\n        p = 0.25, n = 500000: mean {m:.3f}, variance {v:.3f}"


def leading_term(e=0):
    """V_n = (ln n / L) * periodic function: average ln2/L; constant exactly for q = 2^(-1/m); Var X_3 - V_n and E X_3 - mu_n"""
    out = []
    for name, p in (("0.5", 0.5), ("1-2^(-1/3)", 1 - 2 ** (-1 / 3)), ("0.75", 0.75), ("0.9", 0.9), ("0.99", 0.99)):
        L = -log(1 - p)
        v = [pr.periodic(p, exp(L * s / 400)) for s in range(400)]
        assert abs(sum(v) / 400 / ((1 + e) * log(2) / L) - 1) < 1e-9
        a, b = min(v) * L / log(2), max(v) * L / log(2)
        assert (b - a < 1e-9) == (name in ("0.5", "1-2^(-1/3)"))
        out.append(f"{name}: {a:.3f} to {b:.3f}")
    for p in (0.5, 0.9):
        for k in range(8, 41):
            n = round(10 ** (k / 4))
            x, L = n * p * p, -log(1 - p)
            m, v = pr.moments(p, n)
            mu = sum(-(u - 1 - (u % 2 == 0)) * expm1(-x * (1 - p) ** (u - 2)) for u in range(3, int(2 + (log(x) + 35) / L)))
            assert abs(v - log(n) / L * pr.periodic(p, x)) < 7 and abs(m - mu) < 2 * log(n) / n
    return "leading term of Var X_3 divided by (ln 2/L^2) ln n, range over n:\n        " + ",  ".join(out)


# ---------------------------------------------------------------- the lemma of Chen-Stein type
def lemma(e=0):
    """exact total variation distance between (X_ij) and independent variables, against the bound, for random sets of pairs"""
    rnd, top, k = Random(3), 0, 0
    while k < 1500:
        size, n = rnd.randint(1, 4), rnd.choice((2, 3, 4, 6, 10, 30, 100, 400))
        cut = rnd.random() ** 2
        x = [cut * rnd.random() for _ in range(5)]
        P = {i + 1: t / max(1, sum(x)) for i, t in enumerate(x)}
        S = rnd.sample(list(product(P, repeat=2)), size)
        b = 3 * n * sum(P[i] * P[j] for i, j in S) ** 2 + 2 * n * sum(P[i] * P[j] * P[l] for i, j in S for m, l in S if j == m)
        if not 1e-5 < b < 1:
            continue
        A = {m: matrix([S[t] for t in range(size) if m >> t & 1], P, n) if m else 1.0 for m in range(1 << size)}
        tv = 0
        for zero in range(1 << size):        # the pairs in "zero" do not occur, the others occur
            rest = [t for t in range(size) if not zero >> t & 1]
            joint = sum((-1) ** r * A[zero + sum(1 << t for t in c)] for r in range(len(rest) + 1) for c in combinations(rest, r))
            ind = 1.0
            for t, (i, j) in enumerate(S):
                y = exp(-(n - 1) * P[i] * P[j])
                ind *= y if zero >> t & 1 else 1 - y
            tv += abs(joint - ind) / 2
        assert tv <= b * (1 - e) + 1e-12, (S, n, tv, b)
        top = max(top, tv / b)
        k += 1
    return f"Lemma on total variation: {k} random sets of pairs, distance / bound at most {top:.3f}"


# ---------------------------------------------------------------- equal neighbours
def law_x1(p, n, M):
    """law of the number of pairs (i,i), i <= M, that occur, from the avoiding probabilities of all subsets of {1..M}"""
    P = [p * (1 - p) ** i for i in range(M)]
    B = [0.0] * (M + 1)
    for m in range(1 << M):
        s = [P[i] for i in range(M) if m >> i & 1]
        g = lambda z: sum(x * x * z * z / (1 + x * z) for x in s)
        dg = lambda z: sum(x * x * z * (2 + x * z) / (1 + x * z) ** 2 for x in s)
        B[len(s)] += exp(pr.log_avoid(n, g, dg))
    absent = [sum((-1) ** (r - k) * comb(r, k) * B[r] for r in range(k, M + 1)) for k in range(M + 1)]
    return absent[::-1]


def equal_pairs(e=0):
    """X_1 against the sum xi of independent variables: total variation, and the third central moments"""
    out = []
    for n, M, tv0 in ((100, 11, 0.0300), (1000, 12, 0.0116), (10000, 14, 0.0038)):
        x, y = law_x1(0.5, n, M), [1.0]
        for i in range(60):
            a = exp(-n * 0.25 ** (i + 1) * (1 + e))
            y = [(y[k] if k < len(y) else 0) * a + (y[k - 1] if k else 0) * (1 - a) for k in range(len(y) + 1)]
        x += [0.0] * (len(y) - len(x))
        tv = sum(abs(s - t) for s, t in zip(x, y)) / 2
        assert abs(sum(x) - 1) < 1e-8 and abs(tv - tv0) < 6e-5
        third = []
        for z in (x, y):
            m = sum(k * t for k, t in enumerate(z))
            third += [sum(abs(k - m) ** 3 * t for k, t in enumerate(z)), sum((k - m) ** 3 * t for k, t in enumerate(z))]
        assert abs(third[0] - third[2]) < 0.01 and abs(third[1] - third[3]) < 0.002
        out.append(f"n = {n}: {tv:.4f} (times sqrt n: {tv * sqrt(n):.2f})")
    return "distance between X_1 and xi for p = 1/2: " + ",  ".join(out)


# ---------------------------------------------------------------- disjoint pairs
def patterns(S, P, n):
    """for every pattern x: joint probability minus product"""
    k = len(S)
    A = {c: matrix([S[i] for i in c], P, n) if c else D(1) for r in range(k + 1) for c in combinations(range(k), r)}
    for x in product((0, 1), repeat=k):
        on, off = [i for i in range(k) if x[i]], [i for i in range(k) if not x[i]]
        joint = sum((-1) ** r * A[tuple(sorted(off + list(c)))] for r in range(len(on) + 1) for c in combinations(on, r))
        ind = D(1)
        for i in range(k):
            ind *= 1 - A[i,] if x[i] else A[i,]
        yield x, joint - ind


def disjoint_pairs(e=0):
    """joint minus product is -(3/n) sum (-1)^(x_i+x_j) l_i l_j e^(-l_i-l_j) prod pi_l(x_l) + O(n^(-3/2)); size of n |difference|"""
    lam = [D("0.7"), D("1.3"), D("0.9")]
    for S in ([(1, 2), (3, 4), (5, 6)], [(1, 1), (3, 4), (5, 5)], [(1, 1), (2, 2)]):
        for n in (10 ** 3, 10 ** 5, 10 ** 7):
            P = {}
            for (a, b), l in zip(S, lam):
                P[a] = P[b] = (l / n).sqrt()
            for x, d in patterns(S, P, n):
                main = D(0)
                for i, j in combinations(range(len(S)), 2):
                    t = lam[i] * lam[j] * (-lam[i] - lam[j]).exp() * (-1) ** (x[i] + x[j])
                    for l in range(len(S)):
                        if l not in (i, j):
                            t *= 1 - (-lam[l]).exp() if x[l] else (-lam[l]).exp()
                    main -= (3 + e) * t / n
                assert abs(d - main) * D(n) ** D("1.5") < 1
    top = 0
    for p in ("0.3", "0.5", "0.8"):
        for n in (100, 1000, 10000):
            P = {i: D(p) * (1 - D(p)) ** (i - 1) for i in range(1, 40)}
            good = [(i, j) for i in range(1, 20) for j in range(1, 20) if D("0.2") < n * P[i] * P[j] < 4]
            two = [s for s in combinations(good, 2) if not set(s[0]) & set(s[1])]
            for s in two[::max(1, len(two) // 25)]:
                top = max([top] + [n * abs(d) for _, d in patterns(s, P, n)])
    assert top < D("0.45")
    return f"disjoint pairs: first-order term confirmed for n up to 10^7; n * |joint - product| at most {float(top):.3f} for two pairs (3/e^2 = {3 * exp(-2):.3f})"


tests = [(small_words, Q(1, 1000)), (smallest_zero, 1e-6), (grouping, 0.01), (table, 0.01), (leading_term, 1e-3), (lemma, 0.1),
         (equal_pairs, 0.05), (disjoint_pairs, 1)]
for test, _ in tests:
    print("ok  ", test(), flush=True)
found = 0
for test, error in tests:
    try:
        test(error)
        print("MISSED: planted error in", test.__name__)
    except AssertionError:
        found += 1
print(f"planted errors found: {found} of {len(tests)}")
print("ALL TESTS PASS" if found == len(tests) else "TESTS FAILED")
