"""Exact numbers of rooted Greg trees, and every number quoted on this page.

usage: python3 shares.py [--altered]
--altered replaces the bound e^(-1/2) = 0.60653... by 0.606; the check must fail.
Standard library only; everything but the last two blocks (limits, speed) is exact."""
import sys
from fractions import Fraction as F
from math import comb, exp, factorial

if sys.argv[1:] not in ([], ["--altered"]):
    sys.exit("usage: python3 shares.py [--altered]")
altered = bool(sys.argv[1:])
M = 400

# g[m] trees with m named vertices.  From G' (1 - 2G)(1 + x) = 1 + 2G with a_m = g[m]/m!.
# h[m]/m! are the coefficients of G^2.  Both are whole numbers.
g, h = [0, 1], [0, 0]
for m in range(2, M + 1):
    h.append(sum(comb(m, j) * g[j] * g[m - j] for j in range(1, m)))
    # m b_m + (m-1) b_{m-1} = m a_m + (m-3) a_{m-1}, multiplied by (m-1)!
    g.append(h[m] + (m - 1) * h[m - 1] - (m - 3) * g[m - 1])
g2 = [0, 0] + [(h[m] + m * h[m - 1]) // 2 for m in range(2, M + 1)]       # (1+x) G^2/2
R1 = [None, None] + [F(m * g[m - 1], g[m]) for m in range(2, M + 1)]      # x G
R2 = [None, None] + [F(g2[m], g[m]) for m in range(2, M + 1)]

# The defining equation itself, G = x e^G + e^G - 1 - G, for m <= 40, and all root degrees.
K = 40
powers = [[1] + [0] * K]                                    # powers[k][m]/m! = coefficients of G^k
for k in range(1, K + 1):
    powers.append([sum(comb(m, j) * g[j] * powers[-1][m - j] for j in range(1, m + 1)) for m in range(K + 1)])
def by_degree(m):
    row = {1: m * g[m - 1]}
    for k in range(2, m + 1):
        value = F(powers[k][m] + m * powers[k][m - 1], factorial(k))
        assert value.denominator == 1
        row[k] = int(value)
    return row
for m in range(2, K + 1):
    assert sum(by_degree(m).values()) == g[m], m
print(f"recursion of Step 1 against the defining equation: agree for m <= {K}")

# Table 2 of Hoenen, Eger and Gehrke (totals, and rows 5, 6 and 10 as printed).
assert g[1:11] == [1, 3, 22, 262, 4336, 91984, 2381408, 72800928, 2566606784, 102515201984]
assert g2[2:11] == [1, 12, 151, 2545, 54466, 1417318, 43472780, 1536228588, 61466251616]
assert list(by_degree(5).values()) == [1310, 2545, 445, 35, 1]
assert list(by_degree(6).values()) == [26016, 54466, 10425, 1025, 51, 1]
assert list(by_degree(10).values()) == [25666067840, 61466251616, 13457494060, 1763775280, 152280345,
                                        8964417, 358890, 9390, 145, 1]
for m, printed in ((3, "0.54545"), (10, "0.59958"), (20, "0.60351"), (100, "0.60599"), (200, "0.60626")):
    assert abs(R2[m] - F(printed)) <= F(6, 10**6), m
assert abs(R1[200] - F("0.21467")) < F(6, 10**6)
print("the numbers printed in the source agree")

# Rational bounds for e^(-1/2) (alternating series).
half = [sum(F(-1, 2)**j / factorial(j) for j in range(n)) for n in (40, 41)]
low, high = min(half), max(half)
assert high - low < F(1, 10**50)
bound = F(606, 1000) if altered else low
for m in range(2, M + 1):
    if not R2[m] < bound:
        print(f"FAIL: R_2({m}) = {float(R2[m]):.6f} is not below {float(bound):.6f}")
        sys.exit(1)
assert all(R2[m] < R2[m + 1] for m in range(2, M)) and all(R1[m] > R1[m + 1] for m in range(2, M))
r_low, r_high = 2 * low - 1, 2 * high - 1
for m in range(3, M + 1):                                                   # (1) and (2), exact
    assert R2[m] <= F(1, 2) + R1[m] * (m - 3 + (2 * R2[m - 1] if m > 3 else F(2, 3))) / (2 * m)
for m in range(2, M + 1):
    assert R1[m] > r_high
    assert (R1[m] / r_low)**2 < F(2 * m - 1, 2 * m - 3)**3
print(f"R_2(m) < e^(-1/2), R_2 increasing, R_1 decreasing, bounds (1) and (2): exact for m <= {M}")

# Step 5: base cases and the constant 9.34...
assert max(R2[m] for m in range(2, 10)) == R2[9] < F(599, 1000)
c = [2 - r_high, 2 - r_low]
crit = [F(3, 2) * x / (x - F(3, 2)) for x in c]
assert all(F(934, 100) < x < F(935, 100) for x in crit)

# Limits quoted on the page.
s = exp(-0.5)
limit = {1: 2 * s - 1, **{k: s / (2**(k - 2) * factorial(k - 1)) for k in range(2, 30)}}
assert abs(sum(limit.values()) - 1) < 1e-12
assert [f"{100 * limit[k]:.1f}" for k in (1, 2, 3, 4)] == ["21.3", "60.7", "15.2", "2.5"]
assert f"{100 * (1 - sum(limit[k] for k in (1, 2, 3, 4))):.1f}" == "0.4"
for k, text in ((1, "0.213061"), (2, "0.606530"), (3, "0.151632"), (4, "0.025272"), (5, "0.003159")):
    assert text == f"{int(limit[k] * 10**6) / 10**6:.6f}", (k, limit[k])
hering, no_one = 2 * exp(0.5) - 3, 1 / (2 * (exp(0.5) - 1))
assert abs(hering - 0.297442) < 1e-6 and abs(no_one - 0.770747) < 1e-6
assert abs((1 - limit[1] - limit[2]) / limit[2] - hering) < 1e-12
assert abs(limit[2] / (1 - limit[1]) - no_one) < 1e-12
print("limits: " + ", ".join(f"k={k}: {limit[k]:.6f}" for k in range(1, 6)))

# Remark on speed: m (e^(-1/2) - R_2(m)) -> r/4.
r = 2 * s - 1
gaps = [m * float(low - R2[m]) for m in (100, 200, 400)]
assert all(abs(x - r / 4) < 0.2 / m for x, m in zip(gaps, (100, 200, 400))), (gaps, r / 4)
print(f"m (e^(-1/2) - R_2(m)) at m = 100, 200, 400: " + ", ".join(f"{x:.5f}" for x in gaps) + f"; r/4 = {r/4:.5f}")
