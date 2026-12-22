"""Audit the exponent lattice in the actual prefix variables (separate from solver and MV)."""
from itertools import permutations
from math import factorial
from collections import Counter

def det(A):
    # Signed assignment expansion by bit-mask DP
    n = len(A)
    ways = {0:1}
    for row in A:
        new = {}
        for j, a in enumerate(row):
            if not a:
                continue
            for mask,v in ways.items():
                if not mask >> j & 1:
                    sign = (-1)**((mask >> (j+1)).bit_count())
                    b = mask | 1<<j
                    new[b] = new.get(b,0) + a*sign*v
        ways = new
    return ways.get((1<<n)-1,0)

def cycle(p):
    result, left = [], set(range(len(p)))
    while left:
        x = next(iter(left))
        size = 0
        while x in left:
            left.remove(x)
            x = p[x]
            size += 1
        result.append(size)
    return tuple(sorted(result))

for n in range(1,8):
    perms = list(permutations(range(n)))
    w = Counter()
    representatives = {}
    for p in perms:
        t = cycle(p)
        representatives[t] = p
        w[t] += 1
    total = singular = 0
    for t,p in representatives.items():
        for q in perms:
            first = perms[(n+2) % len(perms)]  # deliberately relabel ranks
            A = [[0]*n for _ in range(n)]
            E = [[0]*(n-1) for _ in range(n)]
            for r,i in enumerate(first):
                for row in [i,p[i],q[i]]:
                    A[row][i] += 1
                    if r < n-1: E[row][r] += 1
                    if r: E[row][r-1] -= 1
            assert all(sum(col)==0 for col in zip(*E))
            a = abs(det(E[:-1]))
            assert abs(det(A)) == 3*a
            if n<=5:
                assert all(abs(det(E[:j]+E[j+1:])) == a for j in range(n))
            total += w[t]*a
            singular += w[t]*(a==0)
    print(n, 'pairs',len(perms)**2, 'singular',singular, 'D',total,'N',6*factorial(n)*total, flush=True)
