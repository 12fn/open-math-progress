"""Third certificate for the family N >= 60, workloads (4, 9, 8(N-5)); written by the AI referee, tidied for this page.
No cells and no intervals.  Put u = 60/N, so 0 <= u <= 1.  The sums are cut at s = 45 and multiplied by (1-5/N)^45; then
each J is a quotient of two polynomials in u with rational coefficients.  For each of the nine inequalities the numerator of
J(worse) - J(better) - 0.005 has only positive Bernstein coefficients on [0,1], so it is positive there.
The part that was cut changes each difference by less than 0.0004.  So every gap is above 0.0046 for every N >= 60."""
import sys
from fractions import Fraction as F
from math import comb
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
S = 45; GAP = F(5, 1000)
X, Y = F(1, 2), F(9, 8)                                   # loads of centres 1 and 2, without the factor 1/(1-5/N)
PAIRS = [((1,2,3),(1,3,4)), ((1,2,3),(2,2,4)), ((1,2,2),(1,3,3)), ((1,2,2),(2,2,3)), ((1,3,2),(1,2,1)),
         ((1,3,2),(2,2,2)), ((1,3,1),(2,3,2)), ((1,3,1),(1,4,2)), ((2,2,1),(1,3,1))]      # (c1, c2, N-c3): better, worse

def loads(c1, c2, top):
    def one(c, r):
        v = [F(1)]
        for k in range(1, top + 1): v.append(v[-1] * r / min(k, c))
        return v
    a, b = one(c1, X), one(c2, Y)
    return [sum(a[j] * b[s - j] for j in range(s + 1)) for s in range(top + 1)]
def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return r
def add(p, q, f=1):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + f * (q[i] if i < len(q) else 0) for i in range(n)]
def quotient(c1, c2, k):
    l = loads(c1, c2, S); v = [[F(1)]]; five = [[F(1)]]
    for j in range(S):
        v.append(mul(v[-1], [F(1), F(-max(j, k), 60)])); five.append(mul(five[-1], [F(1), F(-5, 60)]))
    num, den = [F(0)], [F(0)]
    for s in range(S + 1):
        w = [l[s] * x for x in mul(v[s], five[S - s])]
        den = add(den, w); num = add(num, [max(s, k) * x for x in w])
    return num, den
def bernstein(p):
    n = len(p) - 1
    return [sum(F(comb(i, j), comb(n, j)) * p[j] for j in range(i + 1)) for i in range(n + 1)]

M = F(62, 100); assert max(X, Y / 2) / (1 - F(5, 60)) < M      # f1(n) <= M^n and f2(n) <= 2 M^n for all N >= 60
top = 5                                                         # largest k is 4, so max(s,k) = s in the tail
first = 2 * F(S + 2) * (S + 1) * M**(S + 1); ratio = M * F(S + 3, S + 1); assert ratio < 1 and top < S
tail = first / (1 - ratio)                                      # bounds sum_{s>45} 2(s+1) M^s max(s,k)
# both tails enter J = num/den with den >= 1 and J <= 45, or 45+tail: |J - J_cut| <= tail + 46 tail
error = 2 * 47 * tail
assert error < F(4, 10000), float(error)

done = 0; q = {t: quotient(*t) for t in sorted({t for p in PAIRS for t in p})}
for t, (num, den) in q.items():
    assert min(bernstein(den)) > 0                              # the denominators are positive on [0,1]
for better, worse in PAIRS:
    (nb, db), (nw, dw) = q[better], q[worse]
    p = add(add(mul(nw, db), mul(nb, dw), -1), mul(db, dw), -GAP)
    b = bernstein(p); assert min(b) > 0, ("not certified", better, worse)
    at = lambda f, u: sum(c * F(u)**i for i, c in enumerate(f))
    ends = [at(nw, u) / at(dw, u) - at(nb, u) / at(db, u) for u in (0, 1)]
    assert all(e > GAP for e in ends); done += 1
    print("J", better, "< J", worse, "for all N >= 60; difference in the limit %.5f, at N = 60 %.5f" % tuple(ends))
assert done == 9 and len(q) == 13
print("cut at s = 45: error below %.1e; every gap is above 0.0046" % error); print("CHECK PASSED")
