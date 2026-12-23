"""Checks for the page on the waning model with vaccination. Exact fractions, standard library only.

The model is (4.7) of El Khalifi and Britton (2023) with the derivatives set to zero.
Classes: r[0], ..., r[k-1], s, i. Rates: c[1..k], eta[1..k-1], etas, mu, gamma, beta.
"""
import random
from fractions import Fraction as Q


def need(ok, text):
    if not ok:
        raise SystemExit("ERROR: " + text)


# ---------- the equations, written directly from (4.7) ----------
def residuals(k, beta, gam, mu, etas, c, eta, sig, s, i, r):
    out = [mu - beta * s * i + c[k] * r[k - 1] - mu * s - etas * s,
           beta * s * i + beta * sum(sig[j] * r[j] * i for j in range(1, k)) - (gam + mu) * i,
           etas * s + gam * i - (c[1] + mu) * r[0] + sum(eta[j] * r[j] for j in range(1, k))]
    for j in range(1, k):
        out.append(c[j] * r[j - 1] - beta * sig[j] * r[j] * i - (c[j + 1] + mu) * r[j] - eta[j] * r[j])
    return out


def stationary(k, gam, mu, etas, c, eta, sig, lam):
    """Solve the equations for a given force of infection lam = beta*i by elimination.

    Unknowns r[0..k-1], s, i. Used: the equations of i, r[0], ..., r[k-1] and s, where the equation
    of i reads lam*(s + sum sig_j r_j) = (gam + mu)*i. Returns s, i, r."""
    n = k + 2
    M = [[Q(0)] * (n + 1) for _ in range(n)]
    S, I = k, k + 1
    M[0][0], M[0][S], M[0][I] = -(c[1] + mu), etas, gam
    for j in range(1, k):
        M[0][j] += eta[j]
        M[j][j - 1] += c[j]
        M[j][j] -= lam * sig[j] + c[j + 1] + mu + eta[j]
        M[I][j] += lam * sig[j]
    M[S][k - 1] += c[k]
    M[S][S] -= lam + mu + etas
    M[S][n] = -mu
    M[I][S] += lam
    M[I][I] -= gam + mu
    for a in range(n):
        p = next((b for b in range(a, n) if M[b][a] != 0), None)
        need(p is not None, "singular system")
        M[a], M[p] = M[p], M[a]
        M[a] = [v / M[a][a] for v in M[a]]
        for b in range(n):
            if b != a and M[b][a] != 0:
                f = M[b][a]
                M[b] = [u - f * v for u, v in zip(M[b], M[a])]
    x = [M[a][n] for a in range(n)]
    return x[S], x[I], x[:k]


# ---------- the formulas of the page ----------
def ext(k, etas, c, eta, sig):
    """Rates of the classes 0..k, class k = s."""
    return c[1:k + 1] + [Q(0)], [Q(0)] + eta[1:k] + [etas], [Q(0)] + sig[1:k] + [Q(1)]


def F_formula(k, gam, mu, etas, c, eta, sig, lam):
    out, e, w = ext(k, etas, c, eta, sig)
    D, p = [], Q(1)
    for j in range(k + 1):
        D.append(p / (mu + e[j] + out[j] + lam * w[j]))
        p = D[-1] * out[j]
    B = sum(x * y for x, y in zip(w, D)) / sum(D)
    g = mu / (mu + etas + lam)
    return (B + (1 - B) * g) / (1 + lam * B / (gam + mu))


def printed(k, mu, etas, c, eta):
    """(4.8)-(4.10): the disease-free equilibrium as printed."""
    B = [Q(1)]
    for l in range(1, k):
        B.append(B[-1] * c[l] / (mu + c[l + 1] + eta[l]))
    A = 1 / (mu + c[1] - sum(eta[j] * B[j] for j in range(1, k)))
    s = mu / (mu + etas - etas * c[k] * A * B[k - 1])
    r = [None] + [etas * s * A * B[j] for j in range(1, k)]
    r[0] = 1 - s - sum(r[1:])
    return s, r


# ---------- polynomials (lists of coefficients, lowest first) and Sturm's theorem ----------
def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b, f=Q(1)):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + f * (b[i] if i < len(b) else 0) for i in range(n)])


def mul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1) if a and b else []
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def rem(a, b):
    a = a[:]
    while len(a) >= len(b):
        f, d = a[-1] / b[-1], len(a) - len(b)
        for i, y in enumerate(b):
            a[i + d] -= f * y
        a.pop()
        trim(a)
    return a


def value(a, x):
    v = Q(0)
    for t in reversed(a):
        v = v * x + t
    return v


def positive_roots(a):
    """Number of different roots in (0, infinity), by Sturm's theorem."""
    a = trim(a[:])
    while a[0] == 0:
        a = a[1:]
    seq = [a, trim([i * t for i, t in enumerate(a)][1:])]
    while seq[-1]:
        seq.append([-t / abs(seq[-2][-1]) for t in rem(seq[-2], seq[-1])])
    seq.pop()

    def changes(v):
        v = [t for t in v if t != 0]
        return sum(1 for x, y in zip(v, v[1:]) if (x > 0) != (y > 0))
    return changes([p[0] for p in seq]) - changes([p[-1] for p in seq])


def N_M(k, gam, mu, etas, c, eta, sig):
    """F = N/M as polynomials in lam."""
    out, e, w = ext(k, etas, c, eta, sig)
    q = [trim([mu + e[j] + out[j], w[j]]) for j in range(k + 1)]
    S, A, p = [], [], Q(1)
    for j in range(k + 1):
        t = [p]
        for l in range(j + 1, k + 1):
            t = mul(t, q[l])
        S, A = add(S, t), add(A, t, w[j])
        p *= out[j]
    L = [mu + etas, Q(1)]
    return add(mul(L, A), add(S, A, Q(-1)), mu), mul(L, add(S, mul([Q(0), 1 / (gam + mu)], A)))


def count(k, beta, gam, mu, etas, c, eta, sig):
    """Number of endemic equilibria: roots lam > 0 of F(lam) = (gam + mu)/beta."""
    N, M = N_M(k, gam, mu, etas, c, eta, sig)
    return positive_roots(add(N, M, -(gam + mu) / beta))


def fr(v):
    return str(v)


# ---------- 1. the example of the page ----------
def example():
    k, mu, gam, etas = 3, Q(1), Q(9), Q(1)
    c, eta, sig = [None, Q(6), Q(4), Q(1)], [None, Q(3), Q(4)], [None, Q(1, 3), Q(2, 3)]
    s, i, r = Q(2, 9), Q(1, 9), [Q(3, 9), Q(2, 9), Q(1, 9)]
    need(s + i + sum(r) == 1, "example: total")
    need(not any(residuals(k, Q(27), gam, mu, etas, c, eta, sig, s, i, r)), "example: equations")
    s0, r0 = printed(k, mu, etas, c, eta)
    need(not any(residuals(k, Q(27), gam, mu, etas, c, eta, sig, s0, Q(0), r0)), "example: disease-free")
    F0 = s0 + sum(sig[j] * r0[j] for j in range(1, k))
    print("example: endemic state r0, r1, r2, s, i =", *map(fr, r + [s, i]))
    print("  disease-free state r0, r1, r2, s =", *map(fr, r0 + [s0]), " mean susceptibility", fr(F0))
    print("  F at 0, 1, ..., 6:", *(fr(F_formula(k, gam, mu, etas, c, eta, sig, Q(x))) for x in range(7)))
    for beta in (27, 15, 14):
        print("  beta =", beta, " R0 =", fr(beta / (gam + mu)), " R_eta =", fr(beta / (gam + mu) * F0),
              " endemic equilibria:", count(k, Q(beta), gam, mu, etas, c, eta, sig))


# ---------- 2. random models ----------
def models():
    random.seed(20230042)

    def rate(e):
        return Q(random.randint(1, 9)) * Q(10) ** random.randint(-e, e)
    n = above = below = equal = 0
    for t in range(240):
        k, e = random.randint(1, 6), random.choice([0, 1, 3])
        mu, gam = rate(e), rate(e)
        c = [None] + [rate(e) for _ in range(k)]
        eta = [None] + [random.choice([Q(0), rate(e)]) for _ in range(k - 1)]
        etas = random.choice([Q(0), rate(e), rate(e)])
        sig = [None] + [Q(j, k) for j in range(1, k)]
        if t % 3 == 0:
            sig = [None] + sorted(Q(random.randint(0, 12), 12) for _ in range(k - 1))
        s, r = printed(k, mu, etas, c, eta)
        need(stationary(k, gam, mu, etas, c, eta, sig, Q(0)) == (s, 0, r), "formulas (4.8)-(4.10)")
        F0 = s + sum(sig[j] * r[j] for j in range(1, k))
        need(F0 == F_formula(k, gam, mu, etas, c, eta, sig, Q(0)), "F(0)")
        last = F0
        for lam in sorted({rate(e) for _ in range(4)}):
            s, i, r = stationary(k, gam, mu, etas, c, eta, sig, lam)
            F = s + sum(sig[j] * r[j] for j in range(1, k))
            need(F == F_formula(k, gam, mu, etas, c, eta, sig, lam), "formula for F")
            need(min([s, i] + r) > 0 and s + i + sum(r) == 1, "a share is not positive")
            need(not any(residuals(k, lam / i, gam, mu, etas, c, eta, sig, s, i, r)), "equations")
            need(F < last, "F does not decrease")
            last = F
            n += 1
        for Reta in (1 + Q(1, 10 ** random.randint(1, 6)), 1 + rate(e), Q(1), 1 - Q(1, 10 ** random.randint(1, 6))):
            m = count(k, Reta * (gam + mu) / F0, gam, mu, etas, c, eta, sig)
            need(m == (1 if Reta > 1 else 0), "wrong number of equilibria")
            above += Reta > 1
            below += Reta < 1
            equal += Reta == 1
    print("random models with 1 to 6 steps: 240; states compared with a direct solution:", n)
    print("  R_eta > 1:", above, "cases, always 1 endemic equilibrium;  R_eta = 1:", equal,
          "and R_eta < 1:", below, "cases, always 0")


# ---------- 3. susceptibilities that go down and up ----------
def three():
    k, mu, gam, etas = 3, Q(1), Q(999), Q(0)
    c, eta, sig = [None, Q(1000), Q(10), Q(1)], [None, Q(0), Q(0)], [None, Q(1), Q(1, 20)]
    R0 = Q(5, 2)
    N, M = N_M(k, gam, mu, etas, c, eta, sig)
    P = add(N, M, -1 / R0)
    m = positive_roots(P)
    roots = []
    x = 0
    while len(roots) < m and x < 5000:
        if value(P, Q(x)) * value(P, Q(x + 1)) < 0:
            roots.append(x)
        x += 1
    print("susceptibilities 0, 1, 1/20, 1, no vaccination, R0 = 5/2: endemic equilibria:", m)
    print("  force of infection between", ", ".join(f"{x} and {x + 1}" for x in roots))
    need(m == 3 and len(roots) == 3, "three equilibria")
    for x in roots:
        a, b = Q(x), Q(x + 1)
        for _ in range(40):
            h = (a + b) / 2
            a, b = (h, b) if value(P, a) * value(P, h) > 0 else (a, h)
        s, i, r = stationary(k, gam, mu, etas, c, eta, sig, a)
        print("  lam = %.4f, infected share %.6f" % (float(a), float(i)))


# ---------- 4. the concavity in the supplement ----------
def concavity():
    mu, gam, c, k = Q(1), Q(1000), [None, Q(1000), Q(1), Q(5)], 3

    def f(x):
        """1/(1 + phi), phi from (3) of the supplement, x = beta*i."""
        p = total = Q(1)
        for j in range(1, k):
            p *= c[j] / (Q(j, k) * x + c[j + 1] + mu)
            total += (1 - Q(j, k)) * p
        return 1 / (1 + gam / (c[1] + mu) * total)
    a, b, d = f(Q(0)), f(Q(3)), f(Q(6))
    print("1/(1+phi) at 0, 3, 6:", fr(a), fr(b), fr(d))
    print("  sum of the outer values %.7f, twice the middle value %.7f" % (float(a + d), float(2 * b)))
    need(a + d > 2 * b, "concavity example")


example()
models()
three()
concavity()
