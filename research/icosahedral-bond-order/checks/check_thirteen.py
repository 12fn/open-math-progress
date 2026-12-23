#!/usr/bin/env python3
"""Finite arithmetic in the proof of Theorem 5 (13 points). Standard library only.

Usage: python3 checks/check_thirteen.py [C T2 T3]      default 35 64 76

Checks that every partition of 78 = C(13,2) with n1 <= C, n1+n2 <= T2, n1+n2+n3 <= T3
has sum n log n strictly below 78*E(icosahedron), by integer arithmetic:
   (prod n^n)^66 < (30^60 * 6^6)^78.
All partitions are covered: for given n1, n2, n3 the remaining parts are at most
min(n3, rest), and a dynamic programme gives the exact best completion."""
import sys
from functools import lru_cache
C, T2, T3 = map(int, sys.argv[1:4]) if len(sys.argv) > 3 else (35, 64, 76)
NU = 78
GOAL = (30**60 * 6**6)**NU

@lru_cache(None)
def best(total, cap):
    """largest prod n^n over partitions of total into parts <= cap"""
    if total == 0: return 1
    if cap == 0: return 0
    b = best(total, cap-1)
    if total >= cap: b = max(b, cap**cap * best(total-cap, cap))
    return b

top, arg, cases = 0, None, 0
for a in range(1, C+1):
    for b in range(1, a+1):
        if a+b > min(T2, NU): break
        for c in range(1, b+1):
            if a+b+c > min(T3, NU): break
            p = a**a * b**b * c**c * best(NU-a-b-c, c)
            cases += 1
            if p > top: top, arg = p, (a, b, c, NU-a-b-c)
ok = 0 < top and top**66 < GOAL
# icosahedron plus one point: 30+j, 30+j, 6 and 12-2j further pairs, j <= 2
ok2 = all(((30+j)**(2*(30+j)) * 6**6 * (12-2*j)**(12-2*j))**66 < GOAL for j in range(3))
# caps: least sum C(d,2) for 13 points with 35 and 36 edges
def least(n, e):
    q, r = divmod(2*e, n)
    return r*(q+1)*q//2 + (n-r)*q*(q-1)//2
ok3 = least(13, 36) > 13*12 and least(7, 11) > 21
print("cases", cases, "worst (n1,n2,n3,rest)", arg)
print("partition bound", ok, " icosahedron plus a point", ok2, " degree minima", ok3)
if ok and ok2 and ok3: print("THIRTEEN CHECK PASSED")
else: print("FAILED"); sys.exit(1)
