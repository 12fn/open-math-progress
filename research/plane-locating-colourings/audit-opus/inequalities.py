"""Numeric check of the scalar inequalities used in proof.md section 2 (both constructions) for all q in [76, 2^22)."""
from math import ceil, log2, comb
from fractions import Fraction as Fr
bad = []
for q in range(76, 2**22):
    m = ceil(log2(q + 1)); t = 4*m+1
    if not (10*m+6 <= q and t <= q and q*q*(q*q-1) < 2**t and q+1-t <= 2**m): bad.append(('uni', q))
    if q >= 81:
        t = 3*m+1; h = ceil(log2(q-t))
        if not (t+2*h+6 <= (q+1)//2 and t < q and 2**t >= 2*(q+1)**3 and h <= m): bad.append(('two', q)); continue
        if q < 3000:  # exact rational failure sum
            s = Fr(2*t, 2**q) + Fr(2*comb(q*q, 3)*8, 2**(2*t)) + Fr(2*t*comb(q, 2), 2**t) + Fr(2*h*comb(q, 2)*2, 2**t)
            if s >= 1: bad.append(('twoP', q, float(s)))
        elif not ((5*m+1)/(2*q) <= 0.25): bad.append(('twoP2', q))
print('violations:', bad[:20], len(bad))
