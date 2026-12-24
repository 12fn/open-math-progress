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
from model import (TwoPoint, a_list, after_epidemic, after_vaccination, bisect, constant, exponential, levels, mu_list, weights)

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
ok("example: after the epidemic 16, 16, 32 of 64 households have 2, 1, 0 susceptible persons", [64 * S[k] for k in (2, 1, 0)] == [16, 16, 32])
ok("example: after vaccination 9, 30, 25 of 64", [64 * B[k] for k in (2, 1, 0)] == [9, 30, 25])
ok("example: mu_1 = 1, mu_2 = 3/2, and the sums are 64 and 57", (m.mu(1), m.mu(2)) == (1, F(3, 2)) and
   64 * mean(S, lambda k: k * m.mu(k)) == 64 and 64 * mean(B, lambda k: k * m.mu(k)) == 57)
d, v = levels(lambda k: D(1) / 2 ** k, 2, D(2))
ok("example: levels %.4f and %.4f, that is 5/8 and 2 - sqrt 2" % (d, v), abs(d - D(5) / 8) < D("1e-30") and abs(v - 2 + D(2).sqrt()) < D("1e-30"))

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
wrong = 0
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
    good["F"] &= X > U
    beta = [k * x for k, x in enumerate(a)]                                       # the source: (2.2) and (2.5)
    good["G"] &= all(mu[s] == s - sum(comb(s - 1, k) * beta[k] * phi(k) ** (s - k) for k in range(1, s)) for s in K)
    good["H"] &= all(sum(comb(n - i, v - i) * S.get(n - i, 0) / phi(n - v) ** i / pi ** (n - v) for i in range(v + 1)) == comb(n, v) for v in range(n + 1))
    wrong += mean(S, lambda s: f(1, s)) != n * phi(1) ** (n - 1) * q
for key, text in zip("ABCDEFGH", ("(4) and (5), the expansions of s and s mu_s", "(6), E f_k(S)", "(7), E f_k(B)",
                                  "E S = nq, E S mu_S and E B mu_B from the weights", "0 < q < pi, d_n > 0, and one change of sign in d_1, ..., d_n",
                                  "the theorem: E S mu_S > E B mu_B", "formula (2.2) of the source for mu_n", "equations (2.5) of the source for the law of S")):
    ok("exact models, n = 2..6: " + text, good[key])
planted("q instead of pi in (6)", wrong > 60)

# ---------------------------------------------------------------- 4. many laws, up to 20 persons, 50 digits
def law(r):
    t, lam = r.randrange(4), D(repr(round(10 ** r.uniform(-2, .7), 5)))
    if t < 2:
        return (constant, exponential)[t](lam)
    x, lam2 = D(repr(round(r.random(), 4))), lam * D(repr(round(10 ** r.uniform(0, 2), 3)))
    if t == 2:
        return lambda k: x + (1 - x) * (-lam * k).exp() if k else D(1)            # some persons do not infect
    return lambda k: x * (-lam * k).exp() + (1 - x) * (-lam2 * k).exp() if k else D(1)


sign = ineq = convex = order = level = kappa = True
for i in range(400):
    phi, n, pi = law(r), r.randint(2, 20), D(repr(round(r.uniform(.001, .999), 6)))
    w = weights(phi, n)
    ES, X = after_epidemic(w, phi, n, pi)
    q = ES / n
    order &= 0 < q < pi and min(w[1:]) > 0
    ineq &= X > after_vaccination(w, phi, n, q)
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
        kap = -p.ln() / (c * d)
        kappa &= 1 / (c * mu_list(phi, n)[n]) < kap < 1
ok("400 laws, n up to 20: 0 < q < pi and all weights are positive", order)
ok("400 laws: the signs of d_k are those of G(k) + ln phi_k and change once; G is convex", sign and convex)
ok("400 laws: E S mu_S > E B mu_B", ineq)
ok("100 laws: disease-induced level > vaccine-induced level", level)
ok("100 laws: the factor of the first epidemic lies between 1/R_* and 1 (Lemma 6)", kappa)

# ---------------------------------------------------------------- 5. known cases, and where the statement ends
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
