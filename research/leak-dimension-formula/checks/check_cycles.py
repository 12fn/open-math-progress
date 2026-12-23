"""Directed cycles: our path condition against the leak-interlacing condition of Ahmed and others (2026, Definition 3.3).

1. Exact and purely combinatorial, cycles with 3 to 7 compartments, all inputs, outputs and leaks (only T = In u Out matters here):
   between any two leaks there is an input or output  <=>  nu(L) = |L|.
2. Modulo p = 2^61 - 1, cycles with 3 to 5 compartments, up to rotation: their Theorem 3.6 agrees with the computed dimension,
   the dimension with all leaks is |E| + |T| except for In = {i}, Out = {i - 1}, and then d(L) = |E| + nu(L).
"""
import leaks as X
from leaks import rnd

rnd.seed(1)


def interlacing(n, T, L):
    """Walk from the compartment after each leak up to and including the next leak; an input or output must occur."""
    if len(L) <= 1:
        return True
    for v in L:
        w = (v + 1) % n
        found = w in T
        while w not in L:
            w = (w + 1) % n
            found = found or w in T
        if not found:
            return False
    return True


def exceptional(n, In, Out, L):
    """Definition 3.1: In = {i}, Out = {i - 1}, two leaks, one of them at i - 1."""
    return len(In) == len(Out) == 1 and next(iter(Out)) == (next(iter(In)) - 1) % n and len(L) == 2 and Out <= L


pairs = 0
for n in range(3, 8):
    E = [(v, (v + 1) % n) for v in range(n)]
    for T in X.subsets(n, 1):
        for L in X.subsets(n):
            assert interlacing(n, T, L) == (X.linkage(n, E, T, L) == len(L)), (n, T, L)
            pairs += 1
print('combinatorial comparison:', pairs, 'pairs (T, L)')
assert pairs == sum((2 ** n - 1) * 2 ** n for n in range(3, 8)) == 21576

cases = low = 0
for n in (3, 4, 5):
    E = [(v, (v + 1) % n) for v in range(n)]
    turn = lambda S, k: sorted((v + k) % n for v in S)
    for In in X.subsets(n, 1):
        for Out in X.subsets(n, 1):
            me = (sorted(In), sorted(Out))
            if me != min((turn(In, k), turn(Out, k)) for k in range(n)):
                continue
            T = In | Out
            dV = X.dimension(n, E, In, Out, set(range(n)))
            special = len(In) == len(Out) == 1 and next(iter(Out)) == (next(iter(In)) - 1) % n
            assert (dV == n + len(T)) == (not special), (n, me, dV)
            low += special
            for L in X.subsets(n):
                d = X.dimension(n, E, In, Out, L)
                nu = X.linkage(n, E, T, L)
                assert d <= min(dV, n + nu)
                assert special or d == n + nu
                assert (d == n + len(L)) == (interlacing(n, T, L) and not exceptional(n, In, Out, L)), (n, me, L)
                cases += 1
print('dimensions:', cases, 'models,', low, 'choices of input and output below the maximum')
assert low == 3 and cases == 7256
print('OK: directed cycles')
