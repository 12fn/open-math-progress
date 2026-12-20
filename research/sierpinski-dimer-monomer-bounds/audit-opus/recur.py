"""Independent audit implementation (Opus referee). Standard library only.

step(v, N): given the specified-corner row v[0..N] of SG_d(n) (N=d+1), return the
row of SG_d(n+1), using eq. (2): v'(|T|) = sum over junction allocations
prod_i v(x_i + [i in T]).  Implementation: eliminate bins one at a time; the
state is the sorted multiset of loads already imposed on the remaining bins.
For the bin being eliminated, every remaining bin's junction ball goes to the
eliminated bin, to the remaining bin, or is skipped.  Groups of equal loads are
handled with explicit multinomial multiplicities.  Output polynomial in y
(y marks outer corner covered) has coefficient C(N,k) v'(k).
"""
from functools import lru_cache
from math import comb

def step(v, N, zero=0):
    v = list(v)
    memo = {}
    def poly_add(a, b, w):
        for k, c in enumerate(b):
            a[k] += w * c
    def solve(loads):
        # loads: sorted tuple, loads of remaining bins from eliminated bins
        if not loads:
            return [1]
        if loads in memo:
            return memo[loads]
        p = loads[0]
        rest = loads[1:]
        # group the rest
        groups = []
        for x in rest:
            if groups and groups[-1][0] == x:
                groups[-1][1] += 1
            else:
                groups.append([x, 1])
        r = len(rest)
        out = [zero] * (r + 2)
        # enumerate, per group, s = #balls sent to the remaining bin, u = #sent to eliminated bin
        def rec(gi, newloads, mult, u_tot):
            if gi == len(groups):
                q = p + u_tot
                # eliminated bin: outer corner uncovered -> v(q); covered -> v(q+1)
                cont = solve(tuple(sorted(newloads)))
                a = v[q] * mult
                b = v[q + 1] * mult
                for k, c in enumerate(cont):
                    out[k] += a * c
                    out[k + 1] += b * c
                return
            x, g = groups[gi]
            for s in range(g + 1):
                for u in range(g - s + 1):
                    m = comb(g, s) * comb(g - s, u)
                    rec(gi + 1, newloads + [x + 1] * s + [x] * (g - s), mult * m, u_tot + u)
        rec(0, [], 1, 0)
        memo[loads] = out
        return out
    B = solve((0,) * N)
    return [B[k] / comb(N, k) if not isinstance(B[k], int) else B[k] // comb(N, k) for k in range(N + 1)], B

def clique_row(N):
    # stage 0: K_N, all vertices corners; v0(k) = perfect matchings of k vertices
    P = [1, 0]
    for s in range(2, N + 1):
        P.append((s - 1) * P[s - 2])
    return P[:N + 1]
