"""Rational endpoint checks, no logarithms or real powers."""
from fractions import Fraction as F

def check(ok):
    if not ok:
        raise ArithmeticError("failed endpoint comparison")

old_lo = F(6250529247, 10**8)
old_hi = F(6250529249, 10**8)
check(F(17844650, 10**7)**3 * 11 < old_lo)
check(old_hi < F(17844651, 10**7)**3 * 11)
check(F(17915007, 10**7)**6 * F(164161523, 100) < 54271688)
check(F(2130504, 10) < F(17936482, 10**7)**21)
print("Verified old comparison and both strict roundings.")

# Small independent arithmetic checks on the storage bounds in proof.md.
check(10**18 // (100 * 210000000) <= 10**8)
check(90000000**2 // (100 * 10**9) >= 1)
check(max(25*11**9*10**8, 25*11**7*10**9, 11**7*10**11) < 2**64)
check(11**8*10**16*max(54271688, 25*11**9) < 2**128)
check(24*11**7 < 2**31 and 24**6 == 191102976)
