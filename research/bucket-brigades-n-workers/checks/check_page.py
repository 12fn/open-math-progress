"""The examples and numbers of README.md, once more, with the path model of line_paths.py, which shares no code with check_model.py.
Exact fractions, except: runs to balance are cut to 40 digits, and the sizes of roots are floating point.
   python3 check_page.py        40 lines for each guarantee, 300 cycles of the second family
   python3 check_page.py long   400 and 3000"""
import sys, random
if not __debug__: sys.exit('run without -O')
from math import comb, gcd, isfinite
import numpy as np
from line_paths import F, paths, item, balance, stable, distance, short

# speeds, start, items per cycle, output per unit of time, output / best, workers blocked during each item, items in time 0, size of the largest root
f = lambda d, *a: tuple(F(q, d) for q in a)
TRAPS = [
 ((4, 1, 9, 8, 10), f(135, 0, 8, 21, 37, 75), 3, F(405, 13), F(405, 416), [[1], [1], []], 0, '0.988'),
 ((16, 32, 18, 31), f(727405, 0, 35152, 154128, 407082), 4, F(1454810, 15131), F(1454810, 1467707), [[2], [2], [], []], 0, '0.9996'),
 ((33, 28, 4, 48), f(105148, 0, 27951, 54208, 62524), 5, F(2102960, 18617), F(2102960, 2103721), [[], [2], [2], [], []], 0, '0.9997'),
 ((8, 1, 38, 38, 40), f(781, 0, 41, 41, 393, 541), 3, F(2343, 19), F(2343, 2375), [[1], [], [1]], 0, '0.996'),
 ((1, 7, 20, 25, 12), f(19, 0, 0, 0, 1, 7), 3, F(57), F(57, 65), None, 2, '0.79'),
 ((729, 2430, 2700, 1000), f(1729, 0, 0, 0, 729), 3, F(5187), F(273, 361), None, 2, '0.9'),
]

LONG = sys.argv[1:] == ['long']; assert LONG or sys.argv[1:] == [], 'unknown argument'
GOAL, CYCLES = (400, 3000) if LONG else (40, 300)

def size(v):
    s = max(abs(np.roots([float(a) for a in reversed(v)]))); assert isfinite(s); return s

def cycle(v, start, period):
    x, t, who, zero = start, F(0), [], 0
    for k in range(period):
        assert k == 0 or x != start, "the period is shorter"
        d, x, blocked = item(v, x); t += d; who.append(blocked); zero += d == 0
    assert x == start, "the start does not come back"
    return F(period) / t, who, zero

def traps():
    for v, start, period, rate, ratio, who, zero, big in TRAPS:
        assert stable(v), "root test"
        r, w, z = cycle(v, start, period)
        assert r == rate and r / sum(v) == ratio < 1, "output on the cycle"
        assert z == zero and (who is None or w == who), "who is blocked"
        s = size(v); assert abs(s - float(big)) < .5 * 10 ** -(len(big) - 2) + 1e-6, ("size of the largest root", v, s)
        print(v, 'root test passed, largest root %.5f; period' % s, period, 'output', r, 'of', sum(v), '=', ratio, '%.5f' % ratio, 'blocked', w, 'items in time 0:', z)

def pair():
    """the two lines of the picture"""
    good, trap = (1, 4, 8, 9, 10), (4, 1, 9, 8, 10); start = TRAPS[0][1]
    assert balance(good) == f(32, 0, 1, 5, 13, 22) and balance(trap) == f(32, 0, 4, 5, 14, 22)
    x = start
    for k in range(30): d, x, blocked = item(good, x); assert blocked == [], "somebody is blocked in the sorted line"
    assert distance(x, balance(good)) < F(1, 10**5), "the sorted line does not settle"
    corners = [start, item(trap, start)[1], item(trap, item(trap, start)[1])[1]]
    assert corners[1:] == [f(135, 0, 14, 14, 75, 85), f(135, 0, 19, 19, 59, 115)] and [item(trap, c)[0] for c in corners] == [F(6, 135), F(5, 135), F(2, 135)], 'table of the small example'
    x = (F(0),) * 5
    for k in range(300): x = short(item(trap, x)[1])
    assert min(distance(x, c) for c in corners) < F(1, 10**10), "all at the start: not in the trap"
    x = tuple(c + F(i % 2, 1000) for i, c in enumerate(balance(trap)))
    for k in range(4000): x = short(item(trap, x)[1])
    assert distance(x, balance(trap)) < F(1, 10**10), "near balance: does not return"
    print('(1,4,8,9,10) settles; (4,1,9,8,10) goes into the trap with all workers at the start of the line, and returns to balance after a small disturbance')

def small_line():
    """(1,2,1,2): two roots on the unit circle"""
    v, x = (1, 2, 1, 2), f(60, 0, 10, 29, 38); assert not stable(v) and balance(v) == f(6, 0, 1, 3, 4)
    r, w, z = cycle(v, x, 4); assert r == 6 and w == [[]] * 4; print('(1,2,1,2): a start that comes back after 4 items without blocking')

def condition7(v):
    n = len(v); last = F(v[-2], v[-1]); assert last < 1; total = F(0)
    for i in range(n - 2):
        if v[i] > v[i + 1]:
            R = F(sum(v[i + 1:n - 1]), v[-1]); total += (F(v[-1], v[i + 1]) - F(v[-1], v[i])) * ((1 + R) ** 2 * last / (1 - last) + R * R + R)
    return total

def settles(v, x, limit=30000):
    s = balance(v)
    for k in range(limit):
        if distance(x, s) < F(1, 10**6): return True
        x = short(item(v, x)[1])
    return False

def start(n): return (F(0),) + tuple(sorted(F(random.randint(0, 24), 24) for _ in range(n - 1)))

def guarantees():
    random.seed(21); count = {'Theorem 7': 0, 'Theorem 9': 0, 'Theorem 14': 0}; tries = 0
    assert '%.3f' % condition7((51, 50, 80, 100)) == '0.947' and condition7((14, 2, 1, 20)) > 1
    while min(count.values()) < GOAL:
        tries += 1; n = random.randint(3, 6); v = tuple(random.randint(1, 30) for _ in range(n)); names = []
        if tries % 3 == 1: v = v[:1] + tuple(sorted(v[1:]))
        if tries % 3 == 2: w = sorted(v); k = random.randrange(n - 1); w[k], w[k + 1] = w[k + 1], w[k]; v = tuple(w)
        if sum(v[:-1]) < v[-1]: names.append('Theorem 7')
        if v[-2] < v[-1] and any(v[i] > v[i + 1] for i in range(n - 1)) and condition7(v) < 1: names.append('Theorem 9')
        if v[0] > v[1] and list(v[1:]) == sorted(v[1:]) and v[0] * (v[0] - v[1]) < v[1] * (v[-1] - v[-2]): names.append('Theorem 14')
        names = [m for m in names if count[m] < GOAL]
        if not names: continue
        assert stable(v), "root test"
        if size(v) > .99: continue                                  # too slow to follow
        assert settles(v, start(n)), "a guaranteed line does not settle"
        for m in names: count[m] += 1
    print('random lines followed to balance:', count)

def second_family():
    random.seed(22); seen = 0
    for _ in range(CYCLES):
        n = random.randint(3, 9); j = random.randint(1, n // 2); a = sorted(random.randint(1, 15) for _ in range(j)); last = random.randint(1, 20); W = a[-1] + last
        v = tuple(a + [W + random.randint(0, 5) for _ in range(n - 2 * j)] + [max(1, W - a[m] + random.randint(0, 5)) for m in range(j - 1)] + [last]); assert len(v) == n
        r, w, z = cycle(v, (F(0),) * (n - j) + tuple(F(q, W) for q in a), n - j); assert r == (n - j) * W <= sum(v) and z == n - j - 1, "Theorem 13"; seen += j > 1
    assert seen > CYCLES / 3; print('Theorem 13:', CYCLES, 'random cycles,', seen, 'of them with j > 1')

def integer_counts():
    """the two counts of CONJECTURES.md: integer speeds up to 20, no common factor; the root test is run on each line"""
    one = two = 0; R = range(1, 21)
    for a in R:
        for b in R:
            for c in R:
                for d in range(max(b, c), 21):
                    if gcd(a, b, c, d) > 1: continue
                    if a <= c < b <= d and not (a == c and b == d): one += 1; assert stable((a, b, c, d)), "conjecture 1, root test"
                    if b <= c <= d and stable((a, b, c, d)): two += 1
    assert (one, two) == (6613, 13480), ("counts", one, two); print('integer lines of conjectures 1 and 2:', one, two)

if __name__ == '__main__':
    traps(); pair(); small_line(); guarantees(); second_family(); integer_counts(); print('ALL OK')
