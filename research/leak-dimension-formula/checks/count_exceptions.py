"""Theorem 1 against a direct count, modulo p = 2^61 - 1.  Standard library only.

All models with 4 compartments and one output that every compartment can reach, up to relabelling, whose dimension with all leaks is
below |E| + |T|, and all leak sets with nu(L) < |T| (then condition (H) of the companion page fails).
There are 35,122 such cases.  The dimension is still d(V) in 12,405 of them.  Theorem 1, used at one random matrix for each model,
picks out the same 12,405.
"""
from itertools import permutations
import leaks as X
from leaks import rnd

rnd.seed(1)
N = 4
P = [(j, i) for j in range(N) for i in range(N) if i != j]
perms = [(0,) + q for q in permutations(range(1, N))]            # relabellings that fix the output 0
cases = kept = predicted = models = 0
for m in range(1 << len(P)):
    E = [e for k, e in enumerate(P) if m >> k & 1]
    if len(X.reach(E, [0], back=True)) < N:
        continue
    for In in X.subsets(N, 1):
        key = [(sorted((q[j], q[i]) for j, i in E), sorted(q[i] for i in In)) for q in perms]
        if key[0] != min(key):
            continue
        T = In | {0}
        A = X.generic(N, E)
        R = X.Echelon(X.differentials(N, E, In, [0], A))
        dV = len(R.rows)
        if dV == len(E) + len(T):
            continue
        models += 1
        for L in X.subsets(N):
            if X.linkage(N, E, T, L) == len(T):
                continue
            free = [v for v in range(N) if v not in L]
            says = X.rank_gain(N, E, R, X.test_vector(N, A, free), free) == len(free)
            truth = X.dimension(N, E, In, [0], L) == dV
            assert says == truth, (E, In, L, says, truth)
            cases += 1
            kept += truth
            predicted += says
print('models', models, ' cases', cases, ' dimension kept', kept, ' kept according to Theorem 1', predicted)
assert (cases, kept, predicted) == (35122, 12405, 12405)
print('OK: Theorem 1 agrees in every case')
