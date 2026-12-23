"""The Proposition on the parameter space H, tested by exact ranks modulo 2^31 - 1.

Points X = diag(y_1, ..., y_d) Z with y_j a product of factors 1 + i a t (a > 0, all different) and
Z real.  Then X^H X is real and Theta = diag(conj(y_j)/y_j) has McMillan degree n = sum of deg y_j.
We compute the dimension of the space of solutions of the equations of H, linearised at X, without
the d(d-1)/2 equations for orthogonal rows of X(0), which are independent of the others.
Standard library only."""
import random
from itertools import combinations_with_replacement
from poly import add, matmul, mul, rank, transpose

rng = random.Random(2)

def scale(a, c):
    return [c * x for x in a]

tests = 0
for d, N, P in [(1, 2, 1), (1, 2, 2), (1, 3, 1), (1, 3, 2), (1, 4, 2), (2, 3, 1), (2, 3, 2), (2, 4, 1),
                (2, 4, 2), (2, 5, 1)]:
    top = N * d * (P + 1) - d * (d - 1) // 2
    for degs in combinations_with_replacement(range(P + 1), d):
        n, a = sum(degs), iter(rng.sample(range(1, 50), sum(degs)))
        R, Q = [], []                       # X = R + iQ
        for y_deg in degs:
            re, im = [1], [0]
            for _ in range(y_deg):
                f = [0, next(a)]
                re, im = add(re, scale(mul(im, f), -1)), add(im, mul(re, f))
            z = [[rng.randrange(1, 10**5) for _ in range(P - y_deg + 1)] for _ in range(N)]
            R.append([(mul(re, x) + [0] * P)[:P + 1] for x in z])
            Q.append([(mul(im, x) + [0] * P)[:P + 1] for x in z])
        A, B = matmul(transpose(R), Q), matmul(transpose(Q), R)
        assert A == B                       # X^H X is real
        assert all(x[0] == 0 for row in Q for x in row)
        # Equations R^T Q - Q^T R = 0 (entries above the diagonal), Q(0) = 0.  Unknowns: dR, and dQ with dQ(0) = 0.
        pairs = [(u, v) for u in range(N) for v in range(u + 1, N)]
        where = {uv: k * (2 * P + 1) for k, uv in enumerate(pairs)}
        rows = []
        for M, sign, start in ((Q, 1, 0), (R, -1, 1)):
            for i in range(d):
                for u in range(N):
                    for c in range(start, P + 1):
                        row = [0] * (len(pairs) * (2 * P + 1))
                        for v in range(N):  # change of the (u, v) entry is sign * t^c * M[i][v]
                            if u != v:
                                s, key = (sign, (u, v)) if u < v else (-sign, (v, u))
                                for k, x in enumerate(M[i][v]):
                                    row[where[key] + c + k] += s * x
                        rows.append(row)
        dim = len(rows) - rank(rows) - d * (d - 1) // 2
        assert dim == top - n * (N - d - 1), (d, N, P, degs, dim, top)
        tests += 1
print(f"{tests} points of H with n from 0 to 4: dimension = top - n (N - d - 1) at each")
