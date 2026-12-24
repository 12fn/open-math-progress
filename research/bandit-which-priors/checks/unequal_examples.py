"""Rounds of unequal sizes: exact card games in which the likeliest set is not the best first round. Two programs: batch_exact.first_moves (by assignments of cards)
and the recursion 'direct' below (by weights and remaining multiset, sorting nothing). Statement is about the card game of Lemma 1."""
import sys, itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from batch_exact import first_moves
def direct(w, kind, deck, sizes):
    m = len(w)
    def gain(z, i):
        o = z[:i] + z[i+1:]
        if kind == "one good": return z[i]
        if kind == "two good": return z[i]*sum(o)
        t = z[i]
        for x in o: t *= 1 + x
        return t
    @lru_cache(None)
    def go(z, d, todo, rnd):
        if todo:
            i, rest = todo[0], todo[1:]; v = gain(z, i); N = sum(k for _, k in d)
            if not N: return v
            s = F(0)
            for x, k in d:
                dd = tuple((y, l-(y == x)) for y, l in d if l > (y == x)); zz = z[:i] + (z[i]*x,) + z[i+1:]; s += k*go(zz, dd, rest, rnd)
            return v + s/N
        if rnd == len(sizes): return F(0)
        return max(go(z, d, A, rnd+1) for A in itertools.combinations(range(m), sizes[rnd]))
    d0 = tuple(sorted(Counter(deck).items()))
    return {A: go(tuple(w), d0, A, 1) for A in itertools.combinations(range(m), sizes[0])}
def test(w, kind, deck, sizes):
    w = tuple(map(F, w)); deck = tuple(map(F, deck)); m = len(w)
    c = {"one good": (1,)+(0,)*(m-1), "two good": (0, 1)+(0,)*(m-2), "indep": (1,)*m}[kind]
    a = first_moves(w, c, deck, sizes); b = direct(w, kind, deck, sizes); assert a == b
    assert list(w) == sorted(w, reverse=True) and w[sizes[0]-1] > w[sizes[0]]
    lead = a[tuple(range(sizes[0]))]; best = max(a.values()); return lead, best, [A for A in a if a[A] == best]
if __name__ == "__main__":
    if len(sys.argv) != 1: sys.exit("usage: unequal_examples.py (no arguments)")
    l, b, A = test((9, 6, 5, 1), "two good", (F(1,3), F(1,3), F(1,9), F(1,9)), (1, 3, 1)); print(l, b, A)
    assert (l, b, A) == (F(15213, 81), F(15215, 81), [(1,)])
    l, b, A = test((8, F(1,10), F(1,20)), "indep", (F(1,9),)*3 + (F(2,9),)*2 + (4,), (2, 2, 1, 2)); print(l, b, A)
    assert (l, b, A) == (F(6872734507, 354294000), F(6872993311, 354294000), [(0, 2)])
    print("pass")
