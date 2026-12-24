"""Exact card game with simultaneous plays, type (P) prior (odds w, constants c[1..m]), from the definition.
first_moves(w,c,deck,sizes) returns {set: value}, exact fractions. No output when imported."""
import sys, itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
from functools import lru_cache

def first_moves(w, c, deck, sizes):
    m, N = len(w), len(deck)
    assert sum(sizes) == N + 1 and len(c) == m
    def weights(assign):
        z = list(w)
        for j, i in enumerate(assign):
            if i >= 0: z[i] *= deck[j]
        return z
    @lru_cache(None)
    def gain(assign, i):
        z = weights(assign); t = F(0)
        for K in range(1 << m):
            if K >> i & 1:
                q = c[bin(K).count("1") - 1]
                for j in range(m):
                    if K >> j & 1: q *= z[j]
                t += q
        return t
    @lru_cache(None)
    def inside(assign, S, rnd):          # arms S (tuple) still to be served in round rnd; the choice of S is already fixed
        if not S: return best(assign, rnd + 1)
        i, rest = S[0], S[1:]; v = gain(assign, i)
        free = [j for j in range(N) if assign[j] < 0]
        if free: v += sum(inside(assign[:j] + (i,) + assign[j+1:], rest, rnd) for j in free) / F(len(free))
        return v
    @lru_cache(None)
    def best(assign, rnd):
        if rnd == len(sizes): return F(0)
        return max(inside(assign, S, rnd) for S in itertools.combinations(range(m), sizes[rnd]))
    s0 = (-1,) * N
    return {S: inside(s0, S, 0) for S in itertools.combinations(range(m), sizes[0])}
