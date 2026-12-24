"""Tests for the paper; the numbers of equations are those of paper.pdf. The laws in parts 2 and 3 are computed from the definition of
the model by listing all cases, with exact fractions, and not from the formulas of the proof. These are tests with finitely many
numbers, not proofs. Standard library only, fixed random seeds, 50 digits, so the output is the same on all machines."""
import os
import sys
from decimal import Decimal as D
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import (TwoPoint, a_list, after_epidemic, after_vaccination, bisect, constant, exponential, final_law, levels, mu_list, star_level,
                   weights)

BAD = 0


def ok(text, cond):
    global BAD
    BAD += not cond
    print(("ok   " if cond else "FAIL ") + text, flush=True)


def planted(text, noticed):
    ok("planted: " + text + (": noticed" if noticed else ": NOT NOTICED"), noticed)


def binomial(n, q):
    return {k: comb(n, k) * q ** k * (1 - q) ** (n - k) for k in range(n + 1)}


def mean(law, f):
    return sum(v * f(k) for k, v in law.items())


# ---------------------------------------------------------------- 1. the example by hand: households of two, chance 1/2
m = TwoPoint(F(1), F(1, 2), F(1, 2))
S, B = m.survivors(2, F(1, 2)), binomial(2, F(3, 8))
S2 = m.stronger(4).survivors(2, F(3, 5))
ok("example, 1600 households, 2, 1, 0 susceptible persons: 225, 750, 625 after vaccination", [1600 * B[k] for k in (2, 1, 0)] == [225, 750, 625])
ok("example: 400, 400, 800 after the epidemic", [1600 * S[k] for k in (2, 1, 0)] == [400, 400, 800])
ok("example: 576, 48, 976 after an epidemic with more infection inside", [1600 * S2[k] for k in (2, 1, 0)] == [576, 48, 976])
ok("example: mu_1 = 1, mu_2 = 3/2, and the sums are 1425, 1600, 1776", (m.mu(1), m.mu(2)) == (1, F(3, 2)) and
   [1600 * mean(x, lambda k: k * m.mu(k)) for x in (B, S, S2)] == [1425, 1600, 1776])
d, v = levels(lambda k: D(1) / 2 ** k, 2, D(2))
ok("example: levels %.4f and %.4f, that is 5/8 and 2 - sqrt 2" % (d, v), abs(d - D(5) / 8) < D("1e-30") and abs(v - 2 + D(2).sqrt()) < D("1e-30"))
al, h = star_level(lambda x: (-x).exp(), D(2).ln(), 2, D(2))
ok("example: level %.4f if contacts outside are replaced by contacts inside" % h, D("0.6528") < h < D("0.6529") and 0 < al < 1)

# ---------------------------------------------------------------- 2. all directed graphs on at most four persons
def graphs(model, n):
    """Yields (probability, reach) over all graphs and all values of T; reach[u] = set of persons that u can reach, as bits."""
    rows = []
    for u in range(n):
        others = [v for v in range(n) if v != u]
        row = {}
        for weight, miss in ((model.w, model.b1), (1 - model.w, model.b2)):
            for hit in product((0, 1), repeat=n - 1):
                key = sum(1 << v for v, h in zip(others, hit) if h)
                row[key] = row.get(key, 0) + weight * miss ** (n - 1 - sum(hit)) * (1 - miss) ** sum(hit)
        rows.append([(k, p) for k, p in row.items() if p])
    for choice in product(*rows):
        p, reach = F(1), []
        for _, x in choice:
            p *= x
        for u in range(n):
            seen, new = 1 << u, 1 << u
            while new:
                step = 0
                for v in range(n):
                    if new >> v & 1:
                        step |= choice[v][0]
                new = step & ~seen
                seen |= step
            reach.append(seen)
        yield p, reach


good, wrong = True, False
for w, b1, b2 in ((F(1, 3), F(1, 5), F(3, 4)), (F(1), F(1, 2), F(1, 2)), (F(1, 2), F(1), F(1, 4))):
    model = TwoPoint(w, b1, b2)
    for n in (1, 2, 3, 4):
        size = [F(0)] * (n + 1)          # law of the susceptibility set of person 0
        total = F(0)                     # mean size of the outbreak started by person 0
        for p, reach in graphs(model, n):
            size[sum(r & 1 for r in reach)] += p
            total += p * bin(reach[0]).count("1")
        a = a_list(model.phi, n)
        good &= all(size[k] == comb(n - 1, k - 1) * a[k] * model.phi(k) ** (n - k) for k in range(1, n + 1))
        good &= total == model.mu(n) == mu_list(model.phi, n)[n] and size[n] == a[n] > 0
        wrong |= any(size[k] != comb(n - 1, k - 1) * a[k] * model.phi(1) ** (k * (n - k)) for k in range(1, n + 1))
ok("law of the susceptibility set, a_k and mu_n, three models, all graphs with up to four persons", good)
planted("phi_1^k instead of phi_k", wrong)

# ---------------------------------------------------------------- 3. exact models
r = Random(24122026)
good = {k: True for k in "ABCDEFGH"}
wrong = small = 0
for _ in range(80):
    model = TwoPoint(F(r.randint(0, 20), 20), F(r.randint(1, 19), 20), F(r.randint(1, 20), 20))
    if model.phi(1) == 1:
        continue
    phi, n, pi = model.phi, r.randint(2, 6), F(r.randint(1, 19), 20)
    S = model.survivors(n, pi)
    q = mean(S, lambda k: k) / n
    B = binomial(n, q)
    a, w, mu = a_list(phi, n), weights(phi, n), [model.mu(s) for s in range(n + 1)]
    f = lambda k, s: comb(s, k) * phi(k) ** (s - k) if k <= s else 0
    K = range(1, n + 1)
    good["A"] &= all(s == sum(k * a[k] * f(k, s) for k in K) and s * mu[s] == sum(k * k * a[k] * f(k, s) for k in K) for s in range(n + 1))
    good["B"] &= all(mean(S, lambda s: f(k, s)) == comb(n, k) * phi(k) ** (n - k) * pi ** k for k in K)
    good["C"] &= all(mean(B, lambda s: f(k, s)) == comb(n, k) * q ** k * (1 - q + q * phi(k)) ** (n - k) for k in K)
    ES, X = after_epidemic(w, phi, n, pi)
    U = after_vaccination(w, phi, n, q)
    good["D"] &= ES == n * q and X == mean(S, lambda s: s * mu[s]) and U == mean(B, lambda s: s * mu[s])
    dk = [phi(k) ** (n - k) * pi ** k - q ** k * (1 - q + q * phi(k)) ** (n - k) for k in K]
    first = min(i for i, x in enumerate(dk) if x >= 0)
    good["E"] &= 0 < q < pi and dk[-1] > 0 and all(x >= 0 for x in dk[first:])
    gap = n * a[n] * (pi ** n - q ** n)
    good["F"] &= X - U >= gap > 0 and (n > 2 or X - U == gap)
    small += X - U < 3 * gap
    beta = [k * x for k, x in enumerate(a)]                                       # the source: (2.2) and (2.5)
    good["G"] &= all(mu[s] == s - sum(comb(s - 1, k) * beta[k] * phi(k) ** (s - k) for k in range(1, s)) for s in K)
    good["H"] &= all(sum(comb(n - i, v - i) * S.get(n - i, 0) / phi(n - v) ** i / pi ** (n - v) for i in range(v + 1)) == comb(n, v) for v in range(n + 1))
    wrong += mean(S, lambda s: f(1, s)) != n * phi(1) ** (n - 1) * q
for key, text in zip("ABCDEFGH", ("(7) and (8), the expansions of s and s mu_s", "(11), E f_k(S)", "(12), E f_k(B)",
                                  "E S = nq, E S mu_S and E B mu_B from the weights", "0 < q < pi, d_n > 0, and one change of sign in d_1, ..., d_n",
                                  "the gap (5), with equality for n = 2", "formula (2.2) of the source for mu_n", "equations (2.5) of the source for the law of S")):
    ok("exact models, n = 2..6: " + text, good[key])
planted("q instead of pi in (11)", wrong > 60)
planted("a gap three times as large as in (5)", small > 0)

# ---------------------------------------------------------------- 4. more infection inside the household, exact
def second_difference(g, s):
    return g(s + 2) - 2 * g(s + 1) + g(s)


good = {k: True for k in "ABCDEFGH"}
wrong, cases = [0] * 5, [0, 0]
for i in range(90):
    model = TwoPoint(F(r.randint(0, 10), 10), F(r.randint(1, 9), 10), F(r.randint(1, 10), 10))
    if model.phi(1) == 1:
        continue
    n, pi2 = r.randint(2, 6) if i % 3 else 2, F(r.randint(1, 19), 20)
    fast = model.stronger(r.randint(2, 4))                     # lambda' is 2, 3 or 4 times lambda_L
    phi, psi, a, K = model.phi, fast.phi, a_list(model.phi, n), range(1, n + 1)
    f = lambda k, s: comb(s, k) * phi(k) ** (s - k) if k <= s else 0
    g = lambda s: s * model.mu(s)
    S2 = fast.survivors(n, pi2)

    def right(k, others):                                      # right side of the formula; others: survivors among n - k persons
        return comb(n, k) * phi(k) ** (n - k) * pi2 ** k * sum(p * (psi(k) / phi(k)) ** (n - k - s) for s, p in others.items())

    good["A"] &= all(mean(S2, lambda s: f(k, s)) == right(k, fast.tilted(k).survivors(n - k, pi2)) for k in K)
    wrong[0] += any(mean(S2, lambda s: f(k, s)) != right(k, fast.survivors(n - k, pi2)) for k in K)
    good["B"] &= final_law(psi, n, pi2) == [S2.get(s, 0) for s in range(n + 1)]
    mean2 = mean(S2, lambda s: s)
    near = bisect(lambda x: mean(model.survivors(n, x), lambda s: s) - mean2, F(0), F(1), 20)      # nearly the same mean
    for pi in (near - F(1, 2 ** 20), near + F(1, 2 ** 20), near * F(r.randint(5, 9), 10), F(r.randint(1, 19), 20)):
        if not 0 < pi < 1:
            continue
        S = model.survivors(n, pi)
        R = [mean(S2, lambda s: f(k, s)) / mean(S, lambda s: f(k, s)) for k in K]
        good["C"] &= all(R[j - 1] ** k <= R[k - 1] ** j for k in K for j in range(1, k))
        wrong[1] += any(R[j - 1] > R[k - 1] for k in K for j in range(1, k))
        more = mean(S2, g) - mean(S, g)
        gap = n * a[n] * (pi2 ** n - pi ** n)
        if mean2 >= mean(S, lambda s: s):
            cases[0] += 1
            first = min(j for j, x in enumerate(R) if x >= 1)
            good["D"] &= pi2 > pi and all(x >= 1 for x in R[first:])
            good["E"] &= more >= gap > 0
            wrong[2] += more < 3 * gap
        else:
            wrong[3] += more < gap
            wrong[4] += mean(S, lambda s: s * fast.mu(s)) < mean(S2, lambda s: s * fast.mu(s))
    small = (n - 1) * (1 - phi(1)) <= 1                        # the convexity of s mu_s
    for s in range(n - 1):
        x = second_difference(g, s)
        good["F"] &= s > 2 or x >= 2 * (1 - phi(1)) > 0
        if small:
            cases[1] += 1
            good["G"] &= x >= (s + 2) * a[s + 2] > 0
for key, text in zip("ABCDEF", ("(10), E f_k(S') with the change of measure", "the triangular system gives the law of S'",
                                "Lemma 8, R_k^(1/k) does not decrease", "pi' > pi and one change of sign in R_k - 1",
                                "the gap (6), %d cases with E S' >= E S" % cases[0],
                                "second differences of s mu_s up to 4 persons are at least 2(1 - phi_1)")):
    ok("lambda' > lambda_L, n = 2..6: " + text, good[key])
ok("equality in (6) for n = 2 and equal means, in the example", mean(S2 := m.stronger(4).survivors(2, F(3, 5)), lambda k: k) == F(3, 4) and
   mean(S2, lambda k: k * m.mu(k)) - 1 == 2 * a_list(m.phi, 2)[2] * (F(9, 25) - F(1, 4)))
planted("(10) without the change of measure", wrong[0] > 20)
planted("R_k instead of R_k^(1/k) in Lemma 8", wrong[1] > 0)
planted("a gap three times as large as in (6)", wrong[2] > 0)
planted("(6) without the condition E S' >= E S", wrong[3] > 0)
planted("a smaller local rate in the first epidemic, that is, exchanged roles in (6)", wrong[4] > 0)
for i in range(60):                                            # weak local infection, up to 7 persons
    n = r.randint(3, 7)
    y = [1 - F(r.randint(1, 20), 20 * (n - 1)) for _ in "ab"]
    model = TwoPoint(F(r.randint(1, 9), 10), *y)
    a = a_list(model.phi, n)
    for s in range(n - 1):
        cases[1] += 1
        good["G"] &= second_difference(lambda s: s * model.mu(s), s) >= (s + 2) * a[s + 2] > 0
ok("s mu_s is convex if (n - 1)(1 - phi_1) <= 1, %d second differences" % cases[1], good["G"])
model = TwoPoint(F(1), F(1, 5), F(1, 5))                       # the example with a pulse at the end of an outbreak
S, P = model.survivors(3, F(1, 20)), {}
for k, p in S.items():
    for j, x in binomial(k, F(9, 10)).items():
        P[j] = P.get(j, 0) + p * x
g = lambda s: s * model.mu(s)
hi = 1 - bisect(lambda x: mean(P, lambda s: s) - mean(model.survivors(3, 1 - x), lambda s: s), F(0), F(1), 40)
S = model.survivors(3, hi + F(1, 2 ** 40))
x = mean(P, g) / mean(S, g) - 1
ok("the pulse, n = 3: E S mu_S is larger by %.2f percent than for the final law with the same mean" % (100 * x),
   mean(S, lambda s: s) >= mean(P, lambda s: s) and F(18, 10 ** 4) < x < F(2, 10 ** 3))

# ---------------------------------------------------------------- 5. many laws, up to 20 persons, 50 digits
def law(r):
    t, lam = r.randrange(4), D(repr(round(10 ** r.uniform(-2, .7), 5)))
    if t < 2:
        return (constant, exponential)[t](lam)
    x, lam2 = D(repr(round(r.random(), 4))), lam * D(repr(round(10 ** r.uniform(0, 2), 3)))
    if t == 2:
        return lambda k: x + (1 - x) * (-lam * k).exp() if k else D(1)            # some persons do not infect
    return lambda k: x * (-lam * k).exp() + (1 - x) * (-lam2 * k).exp() if k else D(1)


sign = ineq = convex = order = level = kappa = classes = True
for i in range(400):
    phi, n, pi = law(r), r.randint(2, 20), D(repr(round(r.uniform(.001, .999), 6)))
    w = weights(phi, n)
    ES, X = after_epidemic(w, phi, n, pi)
    q = ES / n
    order &= 0 < q < pi and min(w[1:]) > 0
    ineq &= all(X > after_vaccination(w, phi, n, q * D(j) / 10) for j in range(11))
    L = (pi / q).ln()
    G = [((L * k / (n - k)).exp() - q).ln() - (1 - q).ln() for k in range(n)]
    H = [g + phi(k).ln() for k, g in enumerate(G)]
    convex &= all(G[k - 1] + G[k + 1] > 2 * G[k] for k in range(1, n - 1)) and abs(H[0]) < D("1e-45")
    dk = [phi(k) ** (n - k) * pi ** k - q ** k * (1 - q + q * phi(k)) ** (n - k) for k in range(1, n + 1)]
    sign &= all((H[k] >= 0) == (dk[k - 1] >= 0) for k in range(1, n) if abs(H[k]) > D("1e-35"))
    first = min(j for j, x in enumerate(dk) if x >= 0)
    sign &= all(x >= 0 for x in dk[first:])
    if i % 4 == 0:
        c = D(repr(round(r.uniform(1.05, 8), 3))) / mu_list(phi, n)[n]
        d, v = levels(phi, n, c)
        level &= 1 > d > v > 0
        p = bisect(lambda x: c * after_epidemic(w, phi, n, x)[1] - n, D(0), D(1))
        level &= d - v >= a_list(phi, n)[n] * (p ** n - (1 - d) ** n) / (n * mu_list(phi, n)[n])
        kap = -p.ln() / (c * d)
        kappa &= 1 / (c * mu_list(phi, n)[n]) < kap < 1
        diff = D(0)                                 # sizes 1..6, a local law for each size, the same pi
        for s in range(1, 7):
            f, share = law(r), r.randint(1, 9)
            u = weights(f, s)
            e, x = after_epidemic(u, f, s, pi)
            diff += share * (x - after_vaccination(u, f, s, e / s)) / s
        classes &= diff > 0
ok("400 laws, n up to 20: 0 < q < pi and all weights are positive", order)
ok("400 laws: the signs of d_k are those of G - kappa and change once; G is convex", sign and convex)
ok("400 laws: E S mu_S > E B mu_B, for the same mean and for smaller means of B", ineq)
ok("100 laws: disease-induced level > vaccine-induced level, with the gap of Remark 2", level)
ok("100 mixtures of the sizes 1 to 6: Theorem 10, vaccination with the same coverage in each size class", classes)
ok("100 laws: the factor of the first epidemic lies between 1/R_* and 1 (Lemma 9)", kappa)

good, least = True, D(1)
for i in range(24):                                            # the level of the thesis, E T = 1
    x = D(repr(round(r.uniform(.1, .9), 3)))
    lap = (lambda y: (-y).exp(), lambda y: 1 / (1 + y), lambda y: x + (1 - x) * (-y / (1 - x)).exp())[i % 3]
    n, lam = 2 + i % 7, D(repr(round(10 ** r.uniform(-1, .3), 4)))
    phi = lambda k: lap(lam * k)
    c = D(repr(round(r.uniform(1.1, 6), 3))) / mu_list(phi, n)[n]
    al, h = star_level(lap, lam, n, c)
    d, v = levels(phi, n, c)
    good &= 1 > h > d > v > 0 and 0 < al < 1
    least = min(least, h - d)
ok("24 laws, n = 2..8: level with more infection inside > disease-induced level > vaccine-induced level", good and least > D("1e-12"))

# ---------------------------------------------------------------- 6. known cases, and where the statement ends
good = True
for n in (2, 3, 5, 9):
    for c in (D("0.7"), D("1.3"), D(4)):
        d, v = levels(lambda k: D(10) ** (-60 * k), n, c)
        good &= abs(d - (1 - 1 / (n * c))) < D("1e-30") and abs(v - 1 + ((1 + 4 * (n - 1) / c).sqrt() - 1) / (2 * (n - 1))) < D("1e-30")
ok("lambda_L to infinity: the closed forms (4.8) and (4.9) of the source", good)
phi = lambda k: (F(1), F(9, 10), F(3, 100), F(1, 50))[k]
w = weights(phi, 3)
ES, X = after_epidemic(w, phi, 3, F(1, 2))
planted("a decreasing sequence phi that is not log-convex (it belongs to no infectious period)", min(w[1:]) > 0 and X < after_vaccination(w, phi, 3, ES / 3))
x = D("0.3")                      # half of the persons live alone, half in households of four, lambda_L infinite, lambda_G E T = 1/x
p = bisect(lambda p: p * (1 + 4 * p ** 3) / 2 - x, D(0), D(1))
q = bisect(lambda q: (1 - q) * q + D("2.5") * q * q - x, D(0), D(1))
d, v = 1 - (p + p ** 4) / 2, 1 - q
planted("households of unequal size, levels %.3f and %.3f" % (d, v), d < v)

print("ALL TESTS PASS" if not BAD else "%d TESTS FAILED" % BAD)
sys.exit(BAD > 0)
