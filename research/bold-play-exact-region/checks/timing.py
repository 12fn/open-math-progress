"""Independent rational tests for checking success before growth.

Use cash and the actual growing goal. Enclose eventual success by counting
unresolved paths as all failures or all successes. No floating point.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

counts = Counter()


def game(r, b, w):
    g = b*(1+r)
    q = 1-w
    assert 1 < g < 1+r < 2 and F(1, 2) < w <= 1/(1+r)
    t = (1-b)/(r*b)

    def cash(c, goal, depth, stake=None):
        if c == 0:
            return (0, 0)
        assert 0 < c < goal
        if depth == 0:
            return (0, 1)
        if stake is None:
            stake = min(c, (goal-c)/r)
        assert 0 <= stake <= c
        def next_round(amount):
            if amount >= goal:
                return (1, 1)
            return cash(amount, goal*g, depth-1)
        return tuple(w*h+q*l for h, l in zip(next_round(c+r*stake), next_round(c-stake)))

    @lru_cache(None)
    def bold(x):
        assert 0 <= x < 1
        return cash(x, g, 64)

    if b < r and w*(2*w-1) > q*q*bold((1-r)/r**2)[1]:
        assert (r, g, w) == (F(3, 4), F(7, 6), F(57, 100))
        assert cash(F(199, 300), g, 7, F(1, 2))[0] > cash(F(199, 300), g, 15)[1]
        return
    if b < r:
        assert q*q*bold((1-r)/r**2)[0] >= w*(2*w-1)
    # Begin with a unit goal and choose many cash amounts in the extra band.
    for i in [*range(9), F(899, 100)]:
        f = (1+(g-1)*i/9)/g
        parent = g*f
        assert 1 <= parent < g
        s_b = (1-f)/r
        z = (parent-b)/(r*b)
        assert 0 < s_b < f and f-s_b == z and t <= z < 1
        current = cash(f, F(1), 65)
        assert current == tuple(w+q*h for h in bold(z))
        bets = {s_b, f, (b-f)/r, f-b, *(s_b*j/10 for j in range(10))}
        for s in sorted(bets):
            if not 0 <= s <= f:
                continue
            x, y = f+r*s, f-s
            assert b*(x+r*y) == parent and b*(x-y) == g*s
            assert 0 <= y < 1 and y <= x
            if x >= 1:
                counts['hit'] += 1
                assert y <= z and cash(f, F(1), 65, s)[0] <= current[0]
                continue
            if x < b:
                counts['low'] += 1
                assert bold(y)[1] <= w and bold(x)[1] <= w <= current[0]
            elif y >= b:
                counts['high'] += 1
                u, v = (x-b)/(r*b), (y-b)/(r*b)
                h = b*(u+r*v)
                assert 0 <= v <= u < t and h < z == (g-1)/r+h
                if v == 0:
                    assert h == b*u  # exact equality from the low recursion
                else:
                    assert w*bold(u)[1]+q*bold(v)[1] <= bold(h)[0], (r,b,w,u,v,h)
            else:
                counts['mixed'] += 1
                counts['mixed split '+('<' if b < r else '=' if b == r else '>')] += 1
                u, v = (x-b)/(r*b), y/b
                k = u+v-t
                assert 0 <= u < t and 0 <= v < 1 and 0 <= k < 1 and z == b*k
                assert bold(u)[1]+bold(v)[1] <= 1+bold(k)[0]
            assert w*bold(x)[1]+q*bold(y)[1] <= current[0]
    # Compare both games path by path by carrying the same cash. The
    # grown goal for the ordinary game is today's goal for the variant.
    for j in range(1, 10):
        c = F(j, 10)
        ordinary_goal = F(1)
        early_goal = g
        for k in range(8):
            assert early_goal == g*ordinary_goal
            s = min(c, (early_goal-c)/r)
            assert s == min(c, (g*ordinary_goal-c)/r)
            amounts = c+r*s, c-s
            for new in amounts:
                assert (new >= early_goal) == (new >= ordinary_goal*g)
            c = next((x for x in amounts if 0 < x < early_goal), 0)
            if not c:
                break
            early_goal *= g
            ordinary_goal *= g


for r, b in [(F(1, 2), F(4, 5)), (F(3, 4), F(3, 4)), (F(3, 4), F(4, 5)),
             (F(3, 4), F(18, 25)), (F(4, 5), F(79, 100)), (F(9, 10), F(7, 8))]:
    for w in [F(50000001, 10**8), 1/(1+r) if b >= r else F(5000001, 10**7)]:
        game(r, b, w)
for key in ('hit', 'low', 'high', 'mixed split <', 'mixed split =', 'mixed split >'):
    assert counts[key] > 0
# A negative example transferred from the ordinary game. Work in cash
# with initial goal 7/6 so both initial fortune and stake scale correctly.
game(F(3, 4), F(2, 3), F(57, 100))
print("Before growth passed.", dict(sorted(counts.items())), "Transferred failure checked.")
