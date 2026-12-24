"""Theorem F(b): exchangeable win/lose arms, the goals "at least one win" (k=1) and "all plays win" (k=n), as a corollary of Muirhead's inequality.
Exact fractions. For every random exchangeable prior and every n it checks
  1. the inequality itself: moving one play from an arm to a less played one does not raise E prod q_i^{n_i} and does not raise E prod p_i^{n_i},
     for all lists (n_1, ..., n_m) with sum n;
  2. after losses only, an arm is likeliest to win if it is a least played one; after wins only, if it is a most played one; other arms that tie lead to the same value;
  3. the rule reaches min / max over all lists, and this is the optimal value of the game played from the definition (n <= 4).
A control with k=2, n=4 must fail. Usage: check_n_1.py"""
import sys, itertools, random
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
from functools import lru_cache
def lists(m, n): return [c for c in itertools.product(range(n+1), repeat=m) if sum(c) == n]
def game(H, m, n, k):                                     # optimal value and value of the rule (worst choice in ties), from the definition
    @lru_cache(None)
    def V(st, left, need):
        w = []
        for a, p in H:
            for (x, y), q in zip(st, p): a = a*q**x*(1-q)**y
            w.append(a)
        if not left: v = sum(w) if need <= 0 else F(0); return v, v
        now = [sum(a*p[i] for a, (_, p) in zip(w, H)) for i in range(m)]; val = []
        for i in range(m):
            c = [V(st[:i]+((st[i][0]+x, st[i][1]+1-x),)+st[i+1:], left-1, need-x) for x in (0, 1)]; val.append((c[0][0]+c[1][0], c[0][1]+c[1][1]))
        return max(v[0] for v in val), min(v[1] for v, z in zip(val, now) if z == max(now))
    return V(((0, 0),)*m, n, k)
def claim(best, rule): assert best == rule, f"rule {rule} against {best}"
EXPECT = {'priors': 120, 'moves': 54072, 'strict': 25708, 'states': 11833, 'ties': 2606, 'values': 1386, 'games': 906}
count = dict(priors=0, moves=0, strict=0, states=0, ties=0, values=0, games=0)
def check(H, m, N):
    tot = sum(a for a, _ in H); H = [(F(a)/tot, p) for a, p in H]; count["priors"] += 1
    for loss in (True, False):
        r = [(a, [1-x if loss else x for x in p]) for a, p in H]          # factor of one play in the only history that counts
        @lru_cache(None)
        def E(c):
            t = F(0)
            for a, z in r:
                for x, e in zip(z, c): a = a*x**e
                t += a
            return t
        @lru_cache(None)
        def rule(c, left):                                                # E at the end, worst choice in ties
            if not left: return E(c)
            nxt = [E(c[:i]+(c[i]+1,)+c[i+1:]) for i in range(m)]          # E(c) times the chance of a further loss (or win)
            key = min(nxt) if loss else max(nxt); arms = [i for i in range(m) if nxt[i] == key]; ext = min(c) if loss else max(c); count["states"] += 1
            assert all(i in arms for i in range(m) if c[i] == ext), "the likeliest arm is not the least (most) played one"
            vals = {i: rule(c[:i]+(c[i]+1,)+c[i+1:], left-1) for i in arms}; count["ties"] += any(c[i] != ext for i in arms)
            assert len(set(vals.values())) == 1, "ties"
            return max(vals.values()) if loss else min(vals.values())
        for n in range(1, N+1):
            L = lists(m, n)
            for c in L:
                for i in range(m):
                    for j in range(m):
                        if c[i] > c[j]+1 or (c[i] == c[j]+1 and i != j):
                            d = list(c); d[i] -= 1; d[j] += 1; assert E(tuple(d)) <= E(c), "Muirhead"; count["moves"] += 1; count["strict"] += E(tuple(d)) < E(c)
            v = rule((0,)*m, n); claim(min(map(E, L)) if loss else max(map(E, L)), v); count["values"] += 1
            if n <= 4 and m**n <= 81:
                b, w = game(tuple((a, tuple(p)) for a, p in H), m, n, 1 if loss else n); claim(b, w); count["games"] += 1; assert w == (1-v if loss else v), "value"
if __name__ == "__main__":
    if len(sys.argv) != 1: sys.exit("usage: check_n_1.py (no arguments)")
    rnd = random.Random(7)
    for t in range(120):
        m = rnd.choice((2, 3, 3, 4)); H = []
        for _ in range(rnd.randint(1, 3)):
            d = rnd.choice((1, 2, 3, 5)); p = [F(rnd.randint(0, d), d) for _ in range(m)]; a = rnd.randint(1, 5); H += [(a, q) for q in itertools.permutations(p)]
        check(H, m, 6 if m < 4 else 5)
    print(count)
    b, w = game(tuple((F(1, 6), q) for q in itertools.permutations((F(1), F(2, 3), F(0)))), 3, 4, 2); print("control, n=4, k=2: best", b, "rule", w); assert (b, w) == (1, F(241, 243))
    assert count == EXPECT, "counts"; print("pass")
