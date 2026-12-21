"""Independent check of the short-orbit weight test (upper-bound side)."""
from fractions import Fraction as F
def W(v, K):
    t = v // 18; H = (v-1)//2; M = H - 2*t; B = 4*M - 2*t; C = B - 6*t
    def w(i):
        return max(-C, 6*i - B) if i < K else max(F(C, 2), 2*B - 6*i)
    return w, H, C
bad = []
for r in (9, 15):
    for t in range(2, 400):
        v = 18*t + r; U = (5*v+19)//18; q = v//3
        w, H, C = W(v, U)
        assert C >= 0
        S = sum(w(i) for i in range(1, H+1))
        exp = (10*t+8, 16*t+14) if r == 9 else (4*t+8, 16*t+26)
        assert (S, w(q)) == exp, (v, S, w(q), exp)
        assert w(q) > 0
        # every good block (all gaps <= v-U) has nonnegative weight sum (brute force for small t)
        if t <= 8:
            for a in range(1, v):
                for b in range(a, v):
                    c = v - a - b
                    if c < b: break
                    if a + b < U: continue  # block lies in a U-window
                    ds = [min(a, v-a), min(b, v-b), min(a+b, c)]
                    assert sum(w(d) for d in ds) >= 0, (v, a, b, c)
        # divisors coprime to 3 of q: obstruction iff (s mod 3)/s > S/w(q)
        for s in range(1, q+1):
            if q % s or s % 3 == 0: continue
            bmin = s % 3
            obstructed = F(bmin, s) > F(S) / w(q)
            claimed = (s == 1) or (r == 15 and s == 5)
            if obstructed != claimed: bad.append((v, s))
print('weight test consistent; mismatches:', bad)
