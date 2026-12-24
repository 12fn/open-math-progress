"""Rounds of r simultaneous plays, win/lose arms, from the definition. Exact fractions.
prior: dict {frozenset of good arms: weight}. Good arms win with chance a, bad ones with chance b. Value: P(at least k wins in total).
state: tuple of (wins, losses) per arm at the start of a round. value(...) is unnormalised (weight times success indicator)."""
import sys, itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
from functools import lru_cache
def make(prior, m, a, b, sizes, k):
    a, b = F(a), F(b); rounds = len(sizes)
    @lru_cache(None)
    def weight(st):
        t = F(0)
        for K, w in prior.items():
            q = F(w)
            for i, (x, y) in enumerate(st):
                p = a if i in K else b
                q *= p**x * (1-p)**y
            t += q
        return t
    @lru_cache(None)
    def play(st, rnd, A):
        v = F(0)
        for res in itertools.product((0, 1), repeat=len(A)):
            s = list(st)
            for i, x in zip(A, res): s[i] = (s[i][0]+x, s[i][1]+1-x)
            v += best(tuple(s), rnd+1)
        return v
    @lru_cache(None)
    def best(st, rnd):
        if rnd == rounds:
            return weight(st) if sum(x for x, y in st) >= k else F(0)
        return max(play(st, rnd, A) for A in itertools.combinations(range(m), sizes[rnd]))
    return play, best, weight
def first(prior, m, a, b, sizes, k):
    play, best, weight = make(prior, m, a, b, sizes, k); s0 = ((0, 0),)*m; t = weight(s0)
    return {A: play(s0, 0, A)/t for A in itertools.combinations(range(m), sizes[0])}
