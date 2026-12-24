"""Only the entry and the exit rate vary: two examples with three sites where the current is larger than with constant rates,
and the constants for longer lines (proof.md, sections 4 and 8). Rigorous: see nonneg_bounds.py."""
import sys
from fractions import Fraction as F
if not __debug__: raise SystemExit("do not run with -O: it switches the checks off")
if len(sys.argv) > 1: raise SystemExit("unknown argument")
from nonneg_bounds import current_bounds, means, overlap, period_map, protocol, steady_current

def cut(x, n):
    """x with n digits after the point, cut off (exact, not through a float)"""
    y = x.numerator * 10**n // x.denominator; return "%d.%0*d" % (y // 10**n, n, y % 10**n)

first = protocol("3/50: 1/10 10000 56 5/2", "3/50: 19/10 10000 56 1")
second = protocol("7/100: 1/1000 10000 70 5/2", "3/100: 4 10000 70 1/100")
done = 0
for name, p, mean, digits, gain in (("first", first, (F(1), F(10000), F(56), F(7, 4)), "0.905684316963818312034862", "1.29585e-04"),
                                    ("second", second, (F(12007, 10000), F(10000), F(70), F(1753, 1000)), "1.038837977618525020867514", "2.92698e-04")):
    assert all(p[0][0][k] == p[1][0][k] for k in (1, 2)) and p[0][0][0] != p[1][0][0] and p[0][0][3] != p[1][0][3], "only entry and exit vary"
    assert means(p) == mean, "means"
    M = period_map(p); lo, hi = current_bounds(p, M); J = steady_current(mean)
    print(name, "example: J_per between %s and the same + %.0e" % (cut(lo, 24), hi - lo)); print("   J_av = %s, gain above %.5e" % (cut(J, 18), lo / J - 1))
    assert lo > J, "J_per > J_av"
    assert cut(lo, 24) == cut(hi, 24) == digits and 0 <= hi - lo < F(1, 10**40), "digits of J_per"
    assert "%.5e" % (lo / J - 1) == gain == "%.5e" % (hi / J - 1), "gain"
    if name == "first":
        print("   J_av =", J); assert J == F(14924579530000, 16480923046703), "J_av"
        # longer lines: rate Lam on every added bond (section 8)
        Lam = 10**6; a3 = F(5, 2); T = F(3, 25); n = 8; kap = overlap(M, 3, 3); source = 2 * a3 * a3 / Lam
        loss = mean[0] / 2 * (n / kap + 1) * T * source
        print("   overlap over 8 periods >= %.5f, loss for longer lines <= %.4e" % (kap, loss))
        assert F(4613, 10000) < kap < F(4614, 10000), "overlap"
        assert loss < F(138, 10**7) and lo - J > F(11734, 10**8) and lo - J - loss > F(1, 10**4), "longer lines"
    done += 1
assert done == 2
print("CHECK PASSED")
