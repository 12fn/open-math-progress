"""The exact constants of the paper with sympy: Section 2 (g, a, h, a6, h7), the polynomial C, and the 1/n terms of Theorem 4."""
import sympy as sp

k, lam, kap, x = sp.symbols("k lambda kappa x", positive=True)


def check(name, expr):
    if sp.simplify(expr) != 0:
        raise SystemExit(f"FALSE: {name}")
    print(f"{name}: true")


K = 2 * k + 1
kk = k * (k + 1) / 2
c = 1 - 1 / K ** 2
L = lam * K
i = sp.symbols("i", integer=True, positive=True)
S = {r: sp.factor(sp.summation(i ** r, (i, 1, k))) for r in (2, 3, 4, 5)}
var = lam * S[2]
check("kappa = (K^2-1)/8", kk - (K ** 2 - 1) / 8)
check("sigma^2 = L K^2 c/24", var - L * K ** 2 * c / 24)
check("g^2 = 6c/(64L)", (lam * S[3] / 6) ** 2 / var ** 3 - 6 * c / (64 * L))
check("a = (6-1/kappa)/(40L)", lam * S[4] / 24 / var ** 2 - (6 - 1 / kk) / (40 * L))
check("h/g = (4-1/kappa)/(20L)", (S[5] / 120) / (S[3] / 6) / var - (4 - 1 / kk) / (20 * L))
check("e = 1/(L K^2 c)", 1 / (24 * var) - 1 / (L * K ** 2 * c))
check("g sigma = K c/16", lam * S[3] / 6 / var - K * c / 16)
bound = lambda r: K ** (r + 1) / ((r + 1) * 2 ** (r + 1))
check("bound for a6", lam * bound(6) / 720 / var ** 3 - sp.Rational(3, 140) / c ** 3 / L ** 2)
check("bound for h7/g", (bound(7) / 5040) / (S[3] / 6) / var ** 2 - sp.Rational(3, 140) / c ** 4 / L ** 2)

K2 = 8 * kap + 1
cc = 1 - 1 / K2
E = lambda j: sp.factorial2(j - 1) if j > 0 else sp.Integer(1)          # E Z^j, j even
claimed = {-1: (11 * kap ** 2 + 20 * kap + 1) / (20 * (8 * kap + 1) ** 2), 1: 3 * (kap - 1) * (5 * kap + 1) / (4 * (8 * kap + 1) ** 2)}
for q, x0, name in ((-1, 1, "median"), (1, 3, "mode")):
    ev = lambda j, p: sum(sp.binomial(p, l) * x0 ** (p - l) * (-1) ** l * E(j + 2 * l + q + 1) for l in range(p + 1))
    C = (6 - 1 / kap) / 40 * ev(4, 1) - q / (K2 * cc) * ev(2, 1) + (4 - 1 / kap) / 20 * E(5 + q) - cc / 64 * ev(2, 3)
    gamma = -cc * C / 16
    check(f"gamma for the {name}", gamma - claimed[q])
    far = sp.limit(C, kap, sp.oo)
    series = sp.series(kap.subs(kap, 1 / x) * claimed[q].subs(kap, 1 / x), x, 0, 1).removeO()
    print(f"   {name}: C(xi0) tends to {far}; gamma at kappa = 1, 3: {claimed[q].subs(kap, 1)}, {claimed[q].subs(kap, 3)}; kappa gamma = {sp.expand(series.subs(x, 1 / kap))} + O(1/kappa)")
