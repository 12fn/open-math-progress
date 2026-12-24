"""Tests for the paper with 45 digits. Tests, not proofs.
  python3 check.py                 the lemmas, the inequality, the critical number, planted wrong statements
  python3 check.py values FILE     the enclosures printed by "dual values" against gauss.py
  python3 check.py rects FILE      the rectangles sampled by "dual K XA XB N FILE": direct maximisation of F"""
import os
import random
import sys
from decimal import Decimal as D

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gauss as N
from gauss import PI, G, L, LN2, a0, dkappa, g, h, kappa, lemma4, mu, nu, phi, psi

K0 = 102328


def test(name, ok):
    print(("ok      " if ok else "WRONG   ") + name, flush=True)
    if not ok:
        print("CHECK FAILED")
        sys.exit(1)


def distance(s, v):
    """D_v(s)"""
    return (g(v) - G(s)) / kappa(v) + s * s - v


def rho(s, v):
    r = v.sqrt()
    return s - psi(s) * r / psi(r)


def information(xs, ws):
    z = sum(w * psi(x) for x, w in zip(xs, ws))
    return sum(w * G(x) for x, w in zip(xs, ws)) - LN2 + h(D(1) / 2 + z)


def moments(xs, ws):
    m = sum(w * x for x, w in zip(xs, ws))
    return m, sum(w * (x - m) ** 2 for x, w in zip(xs, ws))


def random_law(rng, n):
    ws = [D(rng.uniform(.01, 1) ** rng.choice((1, 1, 4))) for _ in range(n)]
    t = sum(ws)
    return [D(rng.gauss(0, rng.choice((.2, 1, 3)))) for _ in range(n)], [w / t for w in ws]


def inverse_g(y, p):
    for _ in range(60):
        d = (y - g(p)) / kappa(p)
        p += d
        if abs(d) < D(10) ** -40:
            break
    return p


def critical(tau, b, e):
    """the number K for which the law with mass e at b and 1-e at -tau has I = g(V + m^2/K)"""
    xs, ws = (-tau, b), (1 - e, e)
    m, var = moments(xs, ws)
    return m * m / (inverse_g(information(xs, ws), D("0.0107766")) - var)


def lemmas():
    grid = [D(i) / 8 for i in range(1, 73)]
    M = [L(s) / (s + psi(s) / phi(s)) for s in grid]
    test("Lemma 1: M decreases on (0,9], and Phi(s)Phi(-s) > psi phi/s", all(x > y for x, y in zip(M, M[1:]))
         and all(N.tail(s) * (1 - N.tail(s)) > psi(s) * phi(s) / s for s in grid))
    rs = [D(x) for x in ("0.05", "0.3", "1", "2", "3.3", "5.5")]
    ss = [D(i) / 6 + D("0.01") for i in range(0, 48)]
    test("Lemma 2: D_v(s) >= rho_v(s)^2", all(distance(s, r * r) >= rho(s, r * r) ** 2 for r in rs for s in ss))
    vs = [D(x) for x in ("0.01", "0.4", "1.5", "4", "8")]
    low = [min(s * s * distance(s, v) / rho(s, v) ** 2 / lemma4(v) for s in [D("0.001")] + ss) for v in vs]
    test("Lemma 4: s^2 D_v(s) >= B* rho_v(s)^2 for v <= 8, and B* is best possible", all(1 <= x < D("1.0001") for x in low))
    test("planted: Lemma 4 with a constant larger by 0.1% is refuted", all(x < D("1.001") for x in low))
    ps = [D(i) / 4 for i in range(1, 200)]
    k = [PI * kappa(p) for p in ps]
    test("Lemma 5: k convex, a_0 decreasing, -k'/k >= 2 nu/mu and >= 0.45", all(x + z > 2 * y for x, y, z in zip(k, k[1:], k[2:]))
         and all(a0(p) > a0(q) for p, q in zip(ps, ps[1:])) and all(-dkappa(p) / kappa(p) > max(2 * nu(p) / mu(p), D("0.45")) for p in ps))
    vs = [D(x) for x in (8, 9, 11, 14, 20, 30)]
    test("Lemma 7: the pair (0, 0.79/v) for 8 <= v <= 30", all(D("0.79") / v * s * s * distance(s, v) >= rho(s, v) ** 2 for v in vs for s in ss))
    test("planted: the pair (0, 0.1/v) is refuted", any(D("0.1") / v * s * s * distance(s, v) < rho(s, v) ** 2 for v in vs for s in ss))


def laws():
    rng = random.Random(5)
    ok = dual = good = True
    for i in range(400):
        xs, ws = random_law(rng, 2 + i % 3)
        m, var = moments(xs, ws)
        I, v = information(xs, ws), var + m * m / K0
        good &= I <= g(v)
        r, T = v.sqrt(), 1 - D(1) / K0
        z = sum(w * psi(x) for x, w in zip(xs, ws))
        right = LN2 - h(D(1) / 2 + z) + kappa(v) * (sum(w * distance(x, v) for x, w in zip(xs, ws)) - T * m * m)
        ok &= abs(g(v) - I - right) < D(10) ** -35
        l, l1, l2 = D(rng.gauss(0, 2)), D(rng.gauss(0, 1)), D(rng.random())
        F = sum(w * (G(x) - l * psi(x) - l1 * x - l2 * x * x) for x, w in zip(xs, ws))
        dual &= I <= ((l / 2).exp() / 2 + (-l / 2).exp() / 2).ln() + F + l1 * m + l2 * (v + T * m * m) + D(10) ** -35
    test("identity (4) for 400 random laws with 2, 3 or 4 atoms", ok)
    test("dual bound (12) for the same laws and random multipliers", dual)
    test("I <= g(V + m^2/K) for K = 102328 and the same laws", good)


def critical_law():
    law = D("1.7833888"), D("0.4620263"), D("0.00213584719")
    c = critical(*law)
    print(f"        critical number of the law of Section 6: {c:.6f}")
    test("it lies between 102328 and 102329", K0 < c < K0 + 1)
    near = [critical(*(x * (1 + D(d) / 1000 if i == j else 1) for j, x in enumerate(law))) for i in range(3) for d in (-1, 1)]
    test("changing one of the three numbers by 0.1% makes it larger", all(c < x < c * (1 + D("0.001")) for x in near))


def values(name):
    count = dict.fromkeys("PCLM", 0)
    wrong = dict.fromkeys("PCLM", 0)
    tiny = D(10) ** -20
    for line in open(name):
        t = line.split()
        if t[0] not in count or len(t[0]) > 1:
            continue
        x = [D(y) for y in t[1:]]
        if t[0] == "P":
            p = D(float(t[1]))
            true = mu(p), nu(p), PI * kappa(p), -PI * dkappa(p), g(p), psi(p.sqrt())
            ok = all(a - tiny * abs(y) <= y <= b + tiny * abs(y) for y, a, b in zip(true, x[1::2], x[2::2]))
        elif t[0] == "C":
            s = x[0]
            ok = x[1] <= N.dG2(s) <= x[2] and x[3] <= s * phi(s) <= x[4]
        elif t[0] == "L":
            y = ((D(float(t[1])) / 2).exp() / 2 + (-D(float(t[1])) / 2).exp() / 2).ln()
            ok = x[1] - tiny * y <= y <= x[2] + tiny * y
        else:                        # the program value of M* must be at most the exact value on its cell
            ok = all(x[2] <= lemma4(v) * (1 + D(1) / (K0 - 1) - a0(v)) - v for v in x[:2])
        count[t[0]] += 1
        wrong[t[0]] += not ok
    print("        enclosures tested", count, "wrong", wrong)
    test("all values lie in the enclosures of the program", min(count.values()) > 30 and not any(wrong.values()))


def rects(name):
    import math
    n, bad, least = 0, 0, D(9)
    for line in open(name):
        K, v1, v2, m1, m2, l, l1, l2 = (float(x) for x in line.split())

        def slope(s):
            q = .5 * math.erfc(abs(s) / math.sqrt(2))
            big = math.log1p(-q) - math.log(q)
            return math.exp(-s * s / 2) / math.sqrt(2 * math.pi) * ((big if s > 0 else -big) - l) - l1 - 2 * l2 * s

        grid = sorted([i / 8 for i in range(-64, 161)] + [i / 200 for i in range(-60, 61)])
        top = []
        for a, b in zip(grid, grid[1:]):
            if slope(a) > 0 >= slope(b):
                for _ in range(60):
                    c = (a + b) / 2
                    a, b = (c, b) if slope(c) > 0 else (a, c)
                top.append(D(a))
        k, x, y, z = D(K), D(l), D(l1), D(l2)
        F = max(G(s) - x * psi(s) - y * s - z * s * s for s in top)
        cosh = ((x / 2).exp() / 2 + (-x / 2).exp() / 2).ln()
        for v in (D(v1), D(v2)):
            for m in (D(m1), D(m2)):
                room = g(v) - (cosh + F + y * m + z * (v + (1 - 1 / k) * m * m))
                bad += room < 0
                least = min(least, room / g(v))
        n += 1
    print(f"        {n} rectangles, {4 * n} corners, wrong {bad}, least relative room {least:.2e}")
    test("direct maximisation confirms the sampled rectangles", n >= 20 and not bad)


if __name__ == "__main__":
    if sys.argv[1:2] == ["values"]:
        values(sys.argv[2])
    elif sys.argv[1:2] == ["rects"]:
        rects(sys.argv[2])
    else:
        lemmas()
        laws()
        critical_law()
        print("ALL TESTS PASS")
