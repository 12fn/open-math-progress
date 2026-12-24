"""The constants of the hand proof (Proposition 8: n >= 60, x >= 7), in interval arithmetic of mpmath. All bounds are largest at x = 7 and at the
smallest n, as the paper shows: n = 60, or n = 8k for a term with k >= 8, because k <= n/8."""
from mpmath import iv

iv.prec = 80
I = iv.mpf
x = I(7)


def need(ok, what):
    if not ok:
        raise SystemExit("NOT VERIFIED: " + what)


def B(k):
    return iv.exp(-x * k) * (x * k) ** (k - 1) / iv.gamma(k + 1) if k > 1 else iv.exp(-x)


def show(name, v, bound):
    need(v.b < bound, name)
    print("%-42s %.5f < %s" % (name, float(v.b), bound))


K, om, om2 = 30, I(0), I(0)
for k in range(2, K + 1):
    n = max(60, 8 * k)
    a = B(k) * iv.exp((2 * x * k * k - I(k * (k - 1)) / 2) / n) / iv.exp(-x + 2 * x / n)
    om += a
    if k > 2:
        b = (k - 1) * B(k) * iv.exp((3 * x * k * k / 2 - I(k * (k - 1)) / 2) / n) / (x * iv.exp(-2 * x + 6 * x / n))
        om2 += b
# beyond K: k^2/n <= k/8, consecutive terms have a ratio below x exp(1-x+x/4) and (k+1)/k x exp(1-x+3x/16)
r1, r2 = x * iv.exp(1 - x + x / 4), I(K + 1) / K * x * iv.exp(1 - x + 3 * x / 16)
need(r1.b < 0.11 and r2.b < 0.11, "tails")
om += (x * iv.exp(1 - x + x / 4)) ** (K + 1) * iv.exp(x) / (1 - r1)
om2 += K * r2 ** (K + 1) * iv.exp(2 * x) / (1 - r2)
show("omega", om, 0.0136)
show("omega_2", om2, 0.0495)
k8 = I(1) / 8
show("H(1/8) / (1/8 * 7/8)", -(k8 * iv.log(k8) + (1 - k8) * iv.log(1 - k8)) / (k8 * (1 - k8)), 3.5)
w, n = 1 + I("0.0136"), I(60)
c = I("3.5") * 7 / 64
terms = 3 * n / 8 + 1
mu1 = 24 * w * terms * iv.exp(2 * x - I("4.5") * x / n - c * n)
mu2 = 12 * terms ** 2 * iv.exp(3 * x - 6 * x / n - 2 * c * n)
show("24 sigma mu / E", mu1, 0.0432)
show("12 mu^2 / E", mu2, 0.0001)
A = 24 * n / (n - 2) * 2 * iv.sqrt(2) * iv.log(2) * w * (1 + I("0.0495"))
show("coefficient of u from 24 y m / E", A, 51.8)
show("3 y^n", 3 * iv.exp(-x), 0.0028)
c3 = 8 * w ** 3
show("8 (1+omega)^3", c3, 8.3312)
c0, c1, c2 = 12 - I("8.3312") - I("0.0028") - I("0.0433"), 24 - I("8.3312") + I("51.8"), 12 * (n - 2) + 12
print("D/E >= %.4f - %.4f u + %.0f u^2 >= %.4f for all u" % (float(c0.a), float(c1.b), float(c2.a), float((c0 - c1 ** 2 / (4 * c2)).a)))
need((c0 - c1 ** 2 / (4 * c2)).a > 2, "minimum")
print("VERIFIED: D > 2 y^(3n-6) for n >= 60 and x >= 7")
