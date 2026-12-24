"""Lemma B and the identities behind Lemma A of certificate/README.md, with exact fractions. Python standard library only."""
from fractions import Fraction as Q
from math import comb
from random import Random


# polynomials in s and p as dictionaries {(i, j): coefficient of s^i p^j}
def add(*ps):
    r = {}
    for a in ps:
        for k, v in a.items():
            r[k] = r.get(k, 0) + v
    return r


def mul(*ps):
    r = {(0, 0): Q(1)}
    for a in ps:
        t = {}
        for (i, j), v in r.items():
            for (k, l), w in a.items():
                t[i + k, j + l] = t.get((i + k, j + l), 0) + v * w
        r = t
    return r


def const(c): return {(0, 0): Q(c)}


S, P = {(1, 0): Q(1)}, {(0, 1): Q(1)}
one = const(1)


def lemma_b(case, factor):
    """y = (1-p^2)/(1+p^2), r = 2p/(1+p^2); case 1: rho = s, case 2: rho = 1/s, divided by rho^4; all times (1+p^2)^2"""
    q = add(one, mul(P, P))
    n = add(one, mul(S, S))
    sp = mul(const(-1), S, P)
    left = mul(add(mul(n, q), sp), add(mul(add(mul(const(3), n), mul(const(4), S)), q), sp))
    nu = add(const(2), mul(const(Q(3, 2)), S, S)) if case == 1 else mul(S, S, add(const(4), mul(const(Q(-1, 2)), S, S)))
    right = mul(const(Q(3, 2) * factor), nu, add(one, mul(const(-1), P, P)), q, add(mul(n, q), mul(const(4), S, P)))
    return add(left, mul(const(-1), right))


def bernstein(a):
    n, m = max(i for i, _ in a), max(j for _, j in a)
    return [[sum(v * Q(comb(k, i), comb(n, i)) * Q(comb(l, j), comb(m, j)) for (i, j), v in a.items() if i <= k and j <= l)
             for l in range(m + 1)] for k in range(n + 1)]


def halves(row):
    left, right, w = [], [], list(row)
    while w:
        left.append(w[0])
        right.append(w[-1])
        w = [(x + y) / 2 for x, y in zip(w, w[1:])]
    return left, right[::-1]


def nonnegative(a):
    """number of boxes after which all Bernstein coefficients are >= 0; 0 if a value is negative"""
    boxes, done = [(bernstein(a), 0)], 0
    while boxes:
        B, d = boxes.pop()
        if min(map(min, B)) >= 0:
            done += 1
            continue
        if min(B[0][0], B[0][-1], B[-1][0], B[-1][-1]) < 0 or d > 40:
            return 0
        if d % 2 == 0:
            B = [list(t) for t in zip(*B)]
        for part in zip(*[halves(row) for row in B]):
            part = [list(t) for t in zip(*part)] if d % 2 == 0 else list(part)
            boxes.append((part, d + 1))
    return done


for case, name in ((1, "rho <= 1"), (2, "rho >= 1")):
    k = nonnegative(lemma_b(case, 1))
    print(f"Lemma B, {name}:", f"PROVED, {k} boxes" if k else "NOT PROVED")
    print("  planted error (right side times 1.5):", "NOT PROVED" if not nonnegative(lemma_b(case, Q(3, 2))) else "not noticed")

rnd = Random(1)
for _ in range(300):
    mu, w, v, g = (Q(rnd.randint(1, 60), 61) for _ in range(4))
    p0, k1 = (1 + w) ** 2, 1 + w * w - mu * w
    k = k1 + mu * w * v
    f = (3 * g * (2 - v) / (k * (k + 2 * p0)) - 2 * (2 + mu) / (k1 * p0) + 2 * v / p0 ** 2 + 8 * w * v ** 2 / (3 * p0 ** 3)
         + mu * v / k1 ** 2 - 2 * mu ** 2 * w * v ** 2 / (3 * k1 ** 3))
    c, e = 2 * w * v / p0, w * v / k1
    # Theta = 3 g w^2 p0/(k(k+2p0)), times rho^2 Y/P0 = v(2-v)/p0
    assert 3 * g * w * w * v * (2 - v) / (k * (k + 2 * p0)) + c + c ** 2 / 2 + c ** 3 / 3 - (2 * e - mu * e ** 2 + Q(2, 3) * mu ** 2 * e ** 3) == v * w * w * f
    A = 3 * g / (k * (k + 2 * p0)) - 2 / p0 ** 2 - mu / k1 ** 2 - (2 + v) * w * (8 / (3 * p0 ** 3) - 2 * mu ** 2 / (3 * k1 ** 3))
    B = 2 * (2 + mu) * (mu / k1 - 2 / p0) / (k1 * p0) + 32 / (3 * p0 ** 3) - 8 * mu ** 2 / (3 * k1 ** 3)
    assert f == (2 - v) * A + w * B
print("the two identities for f~: equal at 300 random points")
