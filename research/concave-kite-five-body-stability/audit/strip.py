"""Exact check on a cover file: is the strip 0 < A < 1/8, 0.0001 < t < 0.011
(A = alpha/sqrt 3) tiled completely by boxes marked stable? Box corners are
binary fractions, so all comparisons and areas are exact."""
import sys
from fractions import Fraction as Q
A1, T0, T1 = Q(1, 8), Q(1, 10000), Q(11, 1000)
area, undecided = Q(0), 0
for line in open(sys.argv[1]):
    kind, *box = line.split()
    l, r, s, t = (Q(float(x)) for x in box)
    w = min(r, A1) - max(l, 0)
    h = min(t, T1) - max(s, T0)
    if w > 0 and h > 0:
        if kind == '1':
            area += w*h
        else:
            undecided += 1
full = area == A1*(T1 - T0)
print('undecided boxes in the strip', undecided, '; stable boxes fill the strip exactly:', full)
assert full and not undecided
