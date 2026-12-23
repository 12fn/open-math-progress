"""The dimension count of the theorem, tested by exact ranks modulo 2^31 - 1.

For row degrees e the matrices G = V^T S V form a stratum.  Its dimension is the rank of the
derivative of (V, S) -> V^T S V at a random point.  We compare it with the formula in proof.md
and with the bound  top - m (N - d - 1).

usage: python3 strata.py [--altered]
--altered claims codimension N - d in place of N - d - 1; the check must fail.
Standard library only."""
import random
import sys
from itertools import combinations_with_replacement
from poly import matmul, rank, transpose

if sys.argv[1:] not in ([], ["--altered"]):
    sys.exit("usage: python3 strata.py [--altered]")
altered = bool(sys.argv[1:])
rng = random.Random(1)

def flat(M, length):
    return [x for i, row in enumerate(M) for e in row[i:] for x in (e + [0] * length)[:length]]

def dimension(N, d, P, e):
    rnd = lambda n: [rng.randrange(1, 10**6) for _ in range(n)]
    V = [[rnd(e[i] + 1) for _ in range(N)] for i in range(d)]
    S = [[None] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            S[i][j] = S[j][i] = rnd(2 * P - e[i] - e[j] + 1)
    SV, rows, L = matmul(S, V), [], 2 * P + 1
    for i in range(d):                      # d(V^T S V) = dV^T S V + transpose
        for a in range(N):
            for c in range(e[i] + 1):
                dG = [[[0] * L for _ in range(N)] for _ in range(N)]
                for b in range(N):
                    for k, x in enumerate(SV[i][b]):
                        dG[a][b][c + k] += x
                        dG[b][a][c + k] += x
                rows.append(flat(dG, L))
    for i in range(d):
        for j in range(i, d):
            for c in range(2 * P - e[i] - e[j] + 1):
                dS = [[[0]] * d for _ in range(d)]
                dS[i][j] = dS[j][i] = [0] * c + [1]
                rows.append(flat(matmul(transpose(V), matmul(dS, V)), L))
    return rank(rows)

strata = attained = 0
for d, N, P in [(d, N, P) for d in (1, 2, 3) for N in range(d + 1, 6) for P in (1, 2)]:
    top = N * d * (P + 1) - d * (d - 1) // 2
    for e in combinations_with_replacement(range(P, -1, -1), d):
        m = d * P - sum(e)
        group = sum(max(0, x - y + 1) for x in e for y in e)
        formula = N * (sum(e) + d) + (d + 1) * m + d * (d + 1) // 2 - group
        dim = dimension(N, d, P, e)
        assert dim == formula and group >= d * d, (d, N, P, e)
        codim = N - d if altered else N - d - 1
        if dim > top - m * codim:
            print(f"FAIL: d={d} N={N} P={P} degrees {e}: dimension {dim} is above {top - m * codim}")
            sys.exit(1)
        if m <= 1:
            assert dim == top - m * (N - d - 1)
            attained += m
        if (d, P) == (1, 1):
            print(f"d=1, P=1, N={N}, m={m}: dimension {dim}, all of G has dimension {top}")
        strata += 1
print(f"{strata} strata: ranks equal the formula and respect the bound; all {attained} strata with m = 1 attain it")
