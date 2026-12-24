"""Tests in floating point.  No proof depends on this file.  Standard library only.

Long solutions are followed in logarithms, X = ln u = -ln x, so that very large and very small terms are no problem."""
import random
import sys
from collections import Counter
from math import exp, log

random.seed(2016)


def need(ok, what):
    if not ok:
        sys.exit("FAILED: " + what)


def advance(p, X, Y, n):                              # at most n steps in logarithms
    a, b, g, A, B, C = p
    for _ in range(n):
        if max(abs(X), abs(Y)) > 300:                 # already far out
            break
        m = max(0.0, X, Y)
        w, r, s = exp(-m), exp(X - m), exp(Y - m)
        X, Y = X + log((B * w + C * r + A * s) / (b * w + g * r + a * s)), X
    return X, Y


def par(lo=0.1, hi=10.0, zero=0.0):
    return 0.0 if random.random() < zero else exp(random.uniform(log(lo), log(hi)))


# ---- 1. the opening example
def f(p, x, y):
    a, b, g, A, B, C = p
    return (a * x + b * x * y + g * y) * x / (A * x + B * x * y + C * y)


print("x' = (2000x + y)x/(xy + 200y), equilibrium 1801; x' = (3000x + y)x/(xy + 200y), equilibrium 2801")
STARTS = (1, 2, 3, 5, 10, 20, 50, 100, 200, 500, 1000, 1500, 2500)
for al in (2000, 3000):
    p, c, first = (al, 0, 1, 0, 1, 200), Counter(), {}
    for y0 in STARTS:
        for x0 in STARTS:
            x, y = float(x0), float(y0)
            for _ in range(60000):
                x, y = f(p, x, y), x
            if abs(x / (al - 199) - 1) < 0.05 and abs(y / (al - 199) - 1) < 0.05:
                kind = "equilibrium"
            else:
                u, v, kind = x, y, "other"
                for k in range(1, 40):
                    u, v = f(p, u, v), u
                    if abs(u / x - 1) + abs(v / y - 1) < 1e-4:
                        kind = f"{k}-cycle"
                        break
            c[kind] += 1
            first.setdefault(kind, []).append((y0, x0))
    need("other" not in c and sum(c.values()) == len(STARTS) ** 2, "every solution settles")
    print(f"  alpha = {al}: after 60000 steps, {len(STARTS) ** 2} starts from {STARTS}:", dict(sorted(c.items())))
    for kind in sorted(first):
        if kind != "equilibrium":
            print(f"    {kind}: starts (x_-1, x_0) =", first[kind])


# ---- 2. how far do the 8-cycles reach?  a = alpha, B = C = 1, and beta, gamma, A are 0 or eps
def newton(p, X, Y, k=8):
    a, b, g, A, B, C = p
    for _ in range(40):
        U, V, J = X, Y, (1.0, 0.0, 0.0, 1.0)
        for _ in range(k):
            if not abs(U) < 60:
                return None
            u, v = exp(U), exp(V)
            N, D = B + C * u + A * v, b + g * u + a * v
            q1, q2 = 1 + C * u / N - g * u / D, A * v / N - a * v / D
            J = (q1 * J[0] + q2 * J[2], q1 * J[1] + q2 * J[3], J[0], J[1])
            U, V = U + log(N / D), U
        d = (J[0] - 1) * (J[3] - 1) - J[1] * J[2]
        if abs(d) < 1e-14:
            return None
        dX, dY = ((U - X) * (J[3] - 1) - (V - Y) * J[1]) / d, ((J[0] - 1) * (V - Y) - J[2] * (U - X)) / d
        m = max(abs(dX), abs(dY))
        s = min(1.0, 0.1 / m) if m else 1.0
        X, Y = X - s * dX, Y - s * dY
        if m < 1e-11:
            t, e = J[0] + J[3], J[0] * J[3] - J[1] * J[2]
            return X, Y, t, e
    return None


print("8-cycles that are continued from May's equation in small steps of eps, for B = C = 1; beta, gamma, A are 0 or eps")
for name, bits, a in (("#13", (0, 1, 0), 6.0), ("#14", (1, 0, 0), 6.0), ("#23", (1, 1, 0), 6.0), ("#24", (0, 1, 1), 6.0), ("#25", (1, 0, 1), 6.0),
                      ("#27", (1, 1, 1), 6.0), ("#13", (0, 1, 0), 10.7)):
    X, Y, a0 = log(1 / 0.0274843), log(1 / 0.066416), 6.0
    while a0 < a:                                     # first move along alpha in May's equation
        a0 = min(a, a0 + 0.02)
        X, Y = newton((a0, 0, 0, 0, 1, 1), X, Y)[:2]
    eps, h, last = 0.0, 2e-6, None
    while True:
        c = newton((a, bits[0] * (eps + h), bits[1] * (eps + h), bits[2] * (eps + h), 1, 1), X, Y)
        if c is None or abs(c[0] - X) + abs(c[1] - Y) > 0.2 or not (abs(c[3]) < 1 and abs(c[2]) < 1 + c[3]):
            if h < 1e-9:
                break
            h /= 4
            continue
        eps, X, Y, last = eps + h, c[0], c[1], c
    print(f"  {name}, alpha = {a:g}: attracting for 0 < eps <= {eps:.6f} = 1/{1 / eps:.0f}; there trace {last[2]:.3f}, det {last[3]:.3f}")

# ---- 3. Theorems 1, 3, 4, 5 on random parameters
n1 = n3 = n4 = n5 = slow = 0
kinds = Counter()
for _ in range(1500):
    a, b, g, A, B, C = par(), par(zero=0.2), par(zero=0.3), par(zero=0.25), par(zero=0.25), par(zero=0.25)
    if B + C == 0 or b + B == 0:
        continue
    S, K = A + C - a - g, b - B
    X, Y = random.uniform(-4, 4), random.uniform(-4, 4)
    if S * K > 0:
        X, Y = X + log(K / S), Y + log(K / S)
    p = (a, b, g, A, B, C)
    if S < 0 and K < 0 and g > 0 and A + b > 0 and C * b <= g * B and C * a <= g * A:
        X, Y = advance(p, X, Y, 4000)
        need(abs(X - log(K / S)) < 1e-2, "Theorem 1")
        n1 += 1
    elif S > 0 and K > 0 and C + g > 0:               # close to the stable curve a solution stays near e for some time
        X, Y = advance(p, X, Y, 3000)
        kind = "x -> 0" if X > 50 else "x -> infinity" if X < -50 else "slow"
        kinds[kind] += 1
        n3 += 1
    elif S * K <= 0 and (g > 0 or (A > 0 and C > 0)):
        X, Y = advance(p, X, Y, 3000)
        if abs(X) < 30:
            slow += 1
        else:
            need((X > 0) == (S > 0 or K < 0), "Theorem 5")
        n5 += 1
for _ in range(150):                                  # Theorem 4: S = K = 0
    a, b, A = par(), par(), par(zero=0.3)
    g = par(zero=0.3)
    C = a + g - A
    if C < 0:
        continue
    X, Y = advance((a, b, g, A, b, C), random.uniform(-4, 4), random.uniform(-4, 4), 4000)
    need(X > -40 and (X > 20 or abs(X - Y) < 1e-2), "Theorem 4")
    n4 += 1
print(f"Theorem 1: {n1} parameter sets, all solutions tend to the equilibrium")
print(f"Theorem 3: {n3} parameter sets, one solution each: {dict(sorted(kinds.items()))}")
print(f"Theorem 4: {n4} parameter sets, all solutions seem to have a finite limit")
print(f"Theorem 5: {n5} parameter sets, {slow} still slow after 3000 steps, all others go to the predicted limit")

# ---- 4. Theorem 3 (ii) for #10 with alpha = 1, A = 2: a solution that converges to 2 and jumps from side to side.  x_0 = 3 is fixed,
# x_1 is found by bisection: too large, and the solution goes to infinity; too small, and it goes to 0.
from decimal import Decimal as D, getcontext
getcontext().prec = 60
lo, hi = D("0.5"), D(3)
for _ in range(190):
    m = (lo + hi) / 2
    x, y = m, D(3)
    while not (x > y and x > 2 and y > 2) and not (x < y and x < 2 and y < 2):
        x, y = (x + x * y) * x / (2 * x + y), x
    lo, hi = (lo, m) if x > 2 else (m, hi)
s = [D(3), lo]
while len(s) < 9:
    s.append((s[-1] + s[-1] * s[-2]) * s[-1] / (2 * s[-1] + s[-2]))
need(all((s[i] - 2) * (s[i + 1] - 2) < 0 for i in range(8)), "the solution alternates")
print("Theorem 3 (ii), #10 with alpha = 1, A = 2:", " ".join(f"{t:.7f}" for t in s))

# ---- 5. Open Problem 17.2, beta = 1
for A, al in ((0.5, 1.0), (1.0, 1.0), (1.5, 1.0), (3.0, 2.0)):
    x, y = 5.0, 0.5
    top = 0.0
    for _ in range(20000):
        x, y = (al + x * y + y) / (A + y), x
        top = max(top, x)
    need((min(x, y) > 100) == (A <= 1), "Open Problem 17.2")
    print(f"Open Problem 17.2, beta = 1, A = {A}, alpha = {al}: after 20000 steps x = {x:.6g}, largest term {top:.6g}")
