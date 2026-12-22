"""(12) coded from the text of proof.md, exact comparison with the matching/Laplacian computation."""
import random
from fractions import Fraction as F
from cata import *
def f12(arms):
    H = sum(arms); n = 4*H+6; M = 1
    for a in arms: M *= a+1
    M += 1; R = []
    for l in arms:
        e = F(l+1, M-1); U = l+1+e; m = 2*l+1
        p = [(F(l-j//2) if j % 2 == 0 else j//2+1+e)/U for j in range(2*l)]
        A = [[F(0)]*m for _ in range(m)]
        for j, x in enumerate(p): A[j][j] += x; A[j+1][j+1] += x; A[j][j+1] -= x; A[j+1][j] -= x
        for j in range(0, m, 2): A[j][j] += 2/U
        W = [r+[F(i == j) for j in range(m)] for i, r in enumerate(A)]
        for i in range(m):
            q = W[i][i]; W[i] = [x/q for x in W[i]]
            for r in range(m):
                if r != i and W[r][i]: z = W[r][i]; W[r] = [x-z*y for x, y in zip(W[r], W[i])]
        G = [r[m:] for r in W]
        L = sum(d*(n-d)/(2*p[j]) for j in range(2*l) for d in [2*(2*l-j)])
        R.append((4*l+2, L, sum(G[i][i] for i in range(m)), 2*G[0][0], -2*sum(x*x for x in G[0])))
    T = 3*M+sum(r[3] for r in R)
    K = sum(L+n*(t+rp/T) for _, L, t, _, rp in R)
    for i in range(3):
        for j in range(i):
            s = R[i][3]+R[j][3]; D = M+s/2; K += R[i][0]*R[j][0]*(D-D*D/T-s/4)
    return M, K
c = 0
for a in range(5):
    for b in range(5):
        for d in range(5):
            if a+b+d: assert f12((a, b, d)) == index(star_system(a, b, d))[:2], (a, b, d); c += 1
for h in (12, 15, 20): assert f12(balanced(h)) == index(star_system(*balanced(h)))[:2]; c += 1
print('formula (12) exact on', c, 'ordered triples')
for h in (3, 4, 5): print(h, balanced(h), f12(balanced(h))[1])
