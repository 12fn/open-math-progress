"""Tests of the main formulas and estimates in the proof (Sections 3 to 5 of the paper), in floating point, with NumPy.
The proof is by hand. This program is a test on grids and not a part of the proof. It stops at the first failure.
The names in the output are the numbers in the paper. At the end wrong versions are tested. They must fail."""
import numpy as np

KAPPA = 2 / 3 * 0.6 ** 2.5
margins = {}


def need(name, big, small, tol=1e-11):
    "big >= small everywhere, up to rounding; keeps the smallest relative margin (big - small)/(|big| + |small|)"
    big, small = np.broadcast_arrays(np.asarray(big, float), np.asarray(small, float))
    if big.size == 0:
        return
    if not (np.all(np.isfinite(big)) and np.all(np.isfinite(small))):
        raise SystemExit(f"FAILED: {name}: not finite")
    m = float(np.min((big - small) / (np.abs(big) + np.abs(small) + 1e-300)))
    if m < -tol:
        raise SystemExit(f"FAILED: {name}: relative margin {m:.3e}")
    old = margins.get(name, (9.0, 0))
    margins[name] = (min(old[0], m), old[1] + big.size)


def equal(name, x, y, scale, tol=1e-9):
    need(name, tol * scale, np.abs(x - y), 0.0)


def means(n, a, b):
    "the means over n bodies, for an array a and a number b"
    j = np.arange(1, n + 1)
    c = np.cos((2 * j - 1) * np.pi / n)[:, None]
    h = np.sin((2 * j - 1) * np.pi / (2 * n))[:, None] ** 2
    D = (1 - a) ** 2 + b * b + 4 * a * h                 # = 1 + a^2 + b^2 - 2ac without cancellation
    s2 = np.sin(np.pi * j / n) ** 2
    s2[-1] = 0.0
    R = s2 + b * b
    v = dict(L=(D ** -0.5).mean(0), M=(D ** -1.5).mean(0), N=(D ** -2.5).mean(0), C=(c * D ** -1.5).mean(0),
             N1=(c * D ** -2.5).mean(0), y=((1 - 2 * c / a) * D ** -2.5).mean(0),
             R1=(R ** -0.5).mean(), R3=(R ** -1.5).mean(), R5=(R ** -2.5).mean(), Rm=(1 / R).mean(),
             P=((1 - s2) * R ** -1.5).mean() / 4)
    v["Q"] = v["R3"] / 4
    return v


def KE(q):
    "complete elliptic integrals K and E as functions of the complementary modulus q, by the arithmetic-geometric mean"
    x, y = np.ones_like(q), np.array(q, float)
    s, f = (1 - y * y) / 2, 0.5
    for _ in range(12):
        x, y, z = (x + y) / 2, np.sqrt(x * y), (x - y) / 2
        f *= 2
        s = s + f * z * z
    K = np.pi / (2 * x)
    return K, K * (1 - s)


def limits(a, b):
    "the means over the whole circle"
    B = np.sqrt(1 + b * b)
    Dm, Dp = (a - 1) ** 2 + b * b, (a + 1) ** 2 + b * b
    q = np.sqrt(Dm / Dp)
    K, E = KE(q)
    K1, E1 = (float(t) for t in KE(np.array(b / B)))
    v = dict(L=2 * K / (np.pi * np.sqrt(Dp)), M=2 * E / (np.pi * Dm * np.sqrt(Dp)),
             N=2 / np.pi * (2 * (1 + q * q) * E - q * q * K) / (3 * q ** 4 * Dp ** 2.5),
             R1=2 * K1 / (np.pi * B), Q=E1 / (2 * np.pi * b * b * B), Rm=1 / (b * B), K1=K1, E1=E1, q=q)
    v["C"] = ((B * B + a * a) * v["M"] - v["L"]) / (2 * a)
    v["P"] = B * B * v["Q"] - v["R1"] / 4
    return v


def lam(n):
    return float((1 / np.sin(np.pi * np.arange(1, n) / n)).sum()) / (4 * n)


def FG(n, a, b):
    v = means(n, a, b)
    return a ** 3 * (v["Q"] - v["M"]) + 2 * a * a * v["C"], a * v["C"] + v["P"]


def one_beta(n, b):
    B = np.sqrt(1 + b * b)
    r = b / B
    low = np.concatenate([np.linspace(0.02, 1, 60), 1 - b * np.linspace(0.01, 1.4, 30)])
    low = low[(low > 0) & (low <= 1)]
    a = np.unique(np.concatenate([low, np.linspace(1, B, 40), np.linspace(B, B * B, 40), B * B * np.geomspace(1, 40, 50)]))
    v, w = means(n, a, b), limits(a, b)
    L, M, N, C, N1, Q, P, R1, R3, R5 = (v[k] for k in ("L", "M", "N", "C", "N1", "Q", "P", "R1", "R3", "R5"))
    F, G = a ** 3 * (Q - M) + 2 * a * a * C, a * C + P
    E, size = F - G, (1 + a ** 3) * (Q + M) + a * a * abs(C)
    sg = 2 * a * B * B - a * a - B * B
    need("(15), bound of N", (2 + w["q"] ** 2) / (3 * ((a - 1) ** 2 + b * b)) * w["M"], w["N"])
    # Lemma 5: signs, and comparison with the whole circle
    need("Lemma 5(a)", np.concatenate([C, N1]), 0)
    for k in "LMNC":
        need("Lemma 5(b)", w[k], v[k])
    for k in ("R1", "Q", "P", "Rm"):
        need("Lemma 5(c)", v[k], w[k])
    # Lemma 7, alpha <= 1
    s = a <= 1
    d, t = 1 - a[s], 1 - a[s] ** 3
    need("Lemma 7: E < 0 for alpha <= 1", -E[s], 0)
    need("(6)", a[s] ** 3 * (Q - M[s] + C[s]) - P + 1e-12 * size[s], E[s])
    near = d * d <= b * b / 2
    need("Lemma 7, first case: Q-P < M-C", (M - C)[s][near], Q - P)
    need("Lemma 7, second case: alpha^3 Q < P", np.full(int((~near).sum()), P), a[s][~near] ** 3 * Q)
    need("Lemma 7: t > beta B - beta^2", t[~near], np.full(int((~near).sum()), b * B - b * b))
    # Lemma 6 and (5)
    x = (a * a + B * B) / a
    k = a ** 1.5 * w["C"]
    need("Lemma 6", 1.5 * np.sqrt(x) * (2 * B / x) ** 3 * w["P"], k)
    need("(5)", 12 * KAPPA * w["P"], a * w["C"])
    need("Lemma 8: P <= 1/(8 beta^3)", 1 / (8 * b ** 3), P)
    # the formulas (13) and (14)
    equal("(13)", E, (a ** 3 - B * B) * Q + R1 / 4 + sg * M / 2 - (2 * a - 1) * L / 2, size)
    Fa = 3 * a * a * Q - 1.5 * B * B * (a * a - B * B) * N + a * C - 1.5 * B * B * M
    h = 1e-5 * min(b, 1)
    f = [FG(n, a + i * h, b)[0] for i in (-2, -1, 1, 2)]
    equal("(14)", Fa, (f[0] - 8 * f[1] + 8 * f[2] - f[3]) / (12 * h), size / h, 1e-12)
    # F_beta < 0
    s = a >= 1
    Fb = -3 * b * a[s] ** 3 * (R5 / 4 - v["y"][s])
    f = [FG(n, a[s], b + i * h)[0] for i in (-2, -1, 1, 2)]
    equal("(10)", Fb, (f[0] - 8 * f[1] + 8 * f[2] - f[3]) / (12 * h), size[s] / h, 1e-12)
    need("Lemma 9: bound of y D^(-5/2)", KAPPA * B ** -3, v["y"][s])
    p = 0.5 + b * b
    need("Lemma 9: bound of R5", R5, p ** -2.5 * (1 + 35 / 64 / p ** 2))
    need("Lemma 9: F_beta < 0", -Fb, 0)
    # Case 1: slope at fixed w, compared with the bound that holds after adding a multiple of E
    s = (a > 1) & (a <= B)
    A = a[s]
    Fw = 3 * A * A * Q - 0.375 * A * A * (B * B - A * A) * R5 + A * C[s] - 1.5 * A * A * M[s]
    W = A + B * B / A                                    # at fixed W: beta^2 changes by i h (W - 2A - i h)
    f = [np.array([FG(n, np.array([x + i * h]), np.sqrt(b * b + i * h * (y - 2 * x - i * h)))[0][0] for x, y in zip(A, W)]) for i in (-2, -1, 1, 2)]
    equal("Case 1: slope at fixed w", Fw, (f[0] - 8 * f[1] + 8 * f[2] - f[3]) / (12 * h), size[s] / h, 1e-12)
    low1 = 1.5 * Q * (A * A - 1) / b ** 2 + 1.5 * P / A ** 3 - (2 * A - 1.5) * C[s] / A ** 2
    need("(11)", Fw / A ** 2 - 1.5 * E[s] / A ** 3 + 1e-12 * size[s], low1)
    need("(11) is positive", low1, 0)
    # Lemma 10, the lower bound E0, the growth of J
    s = a >= B
    A = a[s]
    J = ((2 * A - 1) * np.sqrt(B / A) * (w["R1"] + 1 / (2 * B)) - w["R1"]) / 4
    need("Lemma 10", 0.5 * np.sqrt(B / A) * (w["R1"] + 1 / (2 * B)), w["L"][s])
    need("(16)", [np.pi / (2 * np.sqrt(r)), w["E1"], w["E1"]], [w["K1"], 1, np.pi / 4 * (1 + r)])
    E0 = (A ** 3 - B * B) * w["Q"] - J
    need("(17)", E[s] - sg[s] * M[s] / 2 + 1e-12 * size[s], E0)
    S = (1 + 1 / (2 * B)) * b * b * (2 / np.sqrt(r) + 1) / (1 + r)
    dJ = np.sqrt(B / A) * (1 + 1 / (2 * A)) * (w["R1"] + 1 / (2 * B)) / 4
    need("(18)", w["Q"] * S, dJ)
    # Case 2a
    u = A <= B * B
    A2, S2 = A[u], sg[s][u]
    H = A2 * A2 * S2 + B * B / 3 * (2 * A2 ** 3 + (3 * A2 * A2 - 2 * A2 - 3) * B * B) / (A2 + 1)
    need("Case 2a: sigma > 0", S2, 0)
    need("Case 2a: q <= r", r, w["q"][s][u])
    term = 1.5 * B * B * (A2 * A2 - B * B) * S2 * w["N"][s][u]
    Dm, Dp = (A2 - 1) ** 2 + b * b, (A2 + 1) ** 2 + b * b
    need("Case 2a: first fact", A2 / (A2 + 1), B / np.sqrt(Dp))
    need("Case 2a: second fact", (A2 - 1) / (A2 + 1) + 1e-15, Dm / Dp)    # equal at A2 = B; allow for rounding
    need("Case 2a: third fact", (A2 + 1) / 2, S2 * b * b / Dm ** 2)
    need("(22)", S2 * Fa[s][u] + 3 * B * B * E[s][u] + 1e-11 * size[s][u], 3 * A2 * A2 * S2 * w["Q"] + 3 * B * B * (A2 ** 3 - B * B) * w["Q"]
         - 3 * B * B * J[u] - 1.5 * B * B * (A2 * A2 - B * B) * S2 * w["N"][s][u])
    need("Case 2a: term with N", B * B * A2 * (A2 * A2 - B * B) * (3 * A2 + 1) / (A2 + 1) * w["Q"], term)
    need("(23)", S2 * Fa[s][u] + 3 * B * B * E[s][u] + 1e-11 * size[s][u], 3 * (w["Q"] * H - B * B * J[u]))
    need("(23) is positive", w["Q"] * H - B * B * J[u], 0)
    need("Case 2a: growth of H", H - 3 * B ** 4 * (B - 1) + 1e-13, B * B * S * (A2 - B))
    # Case 2b
    u = A >= B * B
    need("Case 2b: E_0 > 0", E0[u], 0)
    need("Case 2b: E > 0", E[s][u], 0)
    u = sg[s] < 0
    need("Case 2b: |sigma| M/2 <= 1/4", 0.25, -sg[s][u] * M[s][u] / 2)
    need("Case 2b: E_0 > 0.32 if sigma < 0", E0[u], 0.32)


def circle_formulas():
    "the closed formulas (15) for the whole circle against averages over 4001 points"
    a = np.linspace(0.3, 3, 28)
    for b in (0.1, 0.4, 0.8, 1.2):
        v, w = means(4001, a, b), limits(a, b)
        for k in ("L", "M", "N", "C", "R1", "Q", "P", "Rm"):
            equal("(15), formulas for the circle", v[k], w[k], np.abs(w[k]) + 1e-3, 1e-10)


def one_variable():
    b = np.linspace(0, 1.2, 200001)[1:]
    B = np.sqrt(1 + b * b)
    r = b / B
    a = np.concatenate([np.linspace(1, 2, 200001), np.geomspace(2, 1e3, 20001)])
    need("(12)", a ** 3 * (a * a - 1) / 1.44 + 1 - 1.48734 * (2 * a - 1.5), 0.12)
    t = 3 * B * (1 + r) / (B + 1) - 4 * (B - 1) / (B * np.sqrt(r)) - 2 + 1 / B
    equal("(19), rewritten", (B + 1) * t, B + 1 / B - 1 + 3 * b - 4 * b * np.sqrt(r), 1.0)
    need("(19)", (B + 1) * t, 1 - 0.508 * b)
    S = (1 + 1 / (2 * B)) * b * b * (2 / np.sqrt(r) + 1) / (1 + r)
    g1 = 3 * B * B + 4 * B - 2 - 2 * (B - 1) / (B + 1)
    need("(20), bound of S", 1.4345 * b * (B + 0.5), S)
    need("(20)", g1 - 3 * S, 3.344 - 0.283 * b * b - 2.152 * b)
    need("(20), last bound", 3.344 - 0.283 * b * b - 2.152 * b, 0.35)
    need("(21)", (B + b) * (B * B + 1) - 4 * b * np.sqrt(r) - 2 * B * B + 1, 1 - 1.508 * b + b ** 3)
    need("(21), last bound", 1 - 1.508 * b + b ** 3, 0.28)
    need("Case 2b: (1+beta^2)^2/(3 pi beta)", (1 + b * b) ** 2 / (3 * np.pi * b), 16 * np.sqrt(3) / (27 * np.pi))
    p = 0.5 + b * b
    need("Lemma 9: the last comparison", p ** -2.5 * (1 + 35 / 64 / p ** 2) / 4, KAPPA * (p + 0.5) ** -1.5)
    al = np.geomspace(1e-3, 1e3, 20001)
    for n in list(range(3, 60)) + [100, 1000]:
        need("Lemma 8: G(alpha, 6/5) < Lambda", lam(n), FG(n, al, 1.2)[1] if n < 1000 else FG(n, al[::50], 1.2)[1])


def must_fail(name, f):
    keep = dict(margins)
    try:
        f()
    except SystemExit:
        margins.clear()
        margins.update(keep)
        return
    raise SystemExit(f"FAILED: the wrong version was accepted: {name}")


def wrong_versions():
    a, b = np.linspace(1.01, 2, 50), 0.8
    B = np.sqrt(1 + b * b)
    v, w = means(5, a, b), limits(a, b)
    one = 1.0
    tests = {
        "L >= L_oo": lambda: need("x", v["L"], w["L"]),
        "P <= P_oo": lambda: need("x", w["P"], v["P"]),
        "Lemma 6 with 1.4 for 3/2": lambda: need("x", 1.4 * np.sqrt(2 * B) * w["P"], B ** 1.5 * limits(np.array([B]), b)["C"]),
        "(13) with the wrong sign of R1": lambda: equal("x", FG(5, a, b)[0] - FG(5, a, b)[1], (a ** 3 - B * B) * v["Q"] - v["R1"] / 4
                                                       + (2 * a * B * B - a * a - B * B) * v["M"] / 2 - (2 * a - 1) * v["L"] / 2, one),
        "(12) with 1.76 for 1.48734": lambda: need("x", a ** 3 * (a * a - 1) / 1.44 + 1, 1.76 * (2 * a - 1.5)),
        "E > 0 already for alpha >= B": lambda: need("x", *(t[0] for t in FG(3, np.array([np.sqrt(1 + 0.989 ** 2)]), 0.989))),
        "beta < 0.95 for n = 3": lambda: need("x", lam(3), FG(3, np.linspace(0.5, 3, 200), 0.95)[1]),
    }
    for name, f in tests.items():
        must_fail(name, f)
    return len(tests)


def main():
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 31, 50, 100, 300):
        for b in np.concatenate([np.linspace(0.02, 1.2, 60), [0.003, 0.008]]) if n <= 100 else np.linspace(0.02, 1.2, 12):
            one_beta(n, float(b))
    circle_formulas()
    one_variable()
    for k, (m, c) in margins.items():
        print(f"{k:40s} {c:8d} points, no failure" + ("" if m > 0.995 else f", smallest relative margin {m:.2f}" if m >= 0.005 else ", margin below 0.005"))
    print(f"{wrong_versions()} wrong versions fail, as they should")
    print("ALL STEPS AS STATED")


if __name__ == "__main__":
    main()
