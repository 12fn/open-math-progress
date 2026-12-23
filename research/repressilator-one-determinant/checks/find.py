"""Finds small integer examples. Uses only the threshold formula sec^2(l pi/2n) for the gain per gene (unit rates).
Prints; the exact verification is in check.py, which shares no code with this file."""
import sys, math
if sys.flags.optimize: sys.exit("refusing to run with -O")
from fractions import Fraction as F
def zone(n):  # first interval of the gain per gene on which the test is wrong
    s=lambda l: 1/math.cos(l*math.pi/(2*n))**2
    return s(3), (s(5) if n>5 else math.inf)
for n in range(5,16,2):
    lo,hi=zone(n)
    ex=[(h,s,str(g)) for h in range(1,9) for s in range(1,6) for g in [F(h*s**h,1+s**h)] if lo<g<hi]
    u=1+F(49,n*n); assert lo<u<hi
    print(f"n={n}: wrong for gain per gene in ({lo:.4f},{hi:.4f}); no-leak integer (h, s, gain): {ex[:5]}; family gain {u}")
assert [h for h in range(1,9) for s in range(1,6) if F(h*s**h,1+s**h)>zone(5)[0]][0]==3
