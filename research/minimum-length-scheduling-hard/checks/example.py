"""The three-user example and the constants of the proof.   python3 example.py
Fractions for the cyclic choice.  Slot lengths by bracketing with 60-digit decimals (the logarithm of the decimal module is
correctly rounded, and every comparison is asserted with a margin far above the rounding error)."""
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

if len(sys.argv) != 1:
    print("usage: python3 example.py", file=sys.stderr)
    sys.exit(64)
getcontext().prec = 60
LN2 = D(2).ln()

# ---- cyclic choice 1 before 2, 2 before 3, 3 before 1, tau_0 = 0, tau_i = P_i = 1, D_i = W = Pmax = k_i = 1, C_i = 1/4, B_i = 1/2
before = {1: [3], 2: [1], 3: [2]}
a = {(i, j): int(i in before[j]) for i in range(1, 4) for j in range(1, 4)}
assert all(a[i, j] + a[j, i] == 1 for i in range(1, 4) for j in range(i + 1, 4))                    # (3d)
for i in range(1, 4):
    energy = F(1, 2) + F(1, 4) * sum(a[j, i] * 1 for j in range(1, 4)) + F(1, 4) * 1
    assert energy == 1                                                                              # (3c) with P_i = tau_i = 1
    # (3b): 1 * log2(1 + 1) = 1 bit in a slot of length 1, so length 1 is also the least possible for each user
print("cyclic choice: all constraints hold with total length 3, and no choice can be shorter")


def bits(s, E):                                                         # data sent in a slot of length s with energy E, cap 1
    return s * (1 + min(D(1), E / s)).ln() / LN2


# ---- best order.  All users are alike.  Finishing time is nondecreasing in starting time, so start at 0 and never wait.
t_lo = t_hi = D(0)                                                      # brackets for the time already used
rows = []
STEP = D(10) ** -12
for user in range(3):
    # shortest slot decreases when the start is later: use t_hi for a lower and t_lo for an upper bound of the finishing time
    def shortest(t):
        lo, hi = D(1), D(2)
        assert bits(hi, D("0.5") + (t + hi) / 4) > 1
        while hi - lo > STEP / 100:
            m = (lo + hi) / 2
            if bits(m, D("0.5") + (t + m) / 4) >= 1:
                hi = m
            else:
                lo = m
        return lo, hi
    f_lo, f_hi = t_lo + shortest(t_lo)[0], t_hi + shortest(t_hi)[1]     # finishing time is monotone in the start
    rows.append((t_lo, f_lo))
    t_lo, t_hi = f_lo, f_hi
assert t_hi - t_lo < STEP
assert D("3.51547") < t_lo and t_hi < D("3.51548")
slots = [f - s for s, f in rows]
assert [str(round(x, 4)) for x in slots] == ["1.5155", "1.0000", "1.0000"], slots
print("best order: slots", *[str(round(x, 4)) for x in slots], " total between 3.51547 and 3.51548")

# ---- constants of the proof
L = 1 / (2 * LN2 - 1)
assert D("2.588") < L < D("2.589")
assert L * L < 7 and 20 * L < 52                                        # slot bounds
assert (1 + L * (1 + D(20) / 60)) / 2 < 3 and 2 * D(3) ** 2 <= 20       # m <= 3a, 2m^2 <= 20a^2, for a <= 1/60
assert 6 * L + 7 < 23 and L < 6                                         # Lemma 1
assert 60 * L > 155 and D(52) / 155 < D("0.336")                        # A^2/(Le) = 1/(60L) < 1/155
assert D("0.336") + D("0.01") < D("0.5")                                # room for a rational threshold
# -ln(1-z) <= z + z^2 on [0,1/2]: the difference z + z^2 + ln(1-z) has derivative z(1-2z)/(1-z) >= 0 there
print("constants of the slot bounds and of Lemma 1: hold")
