"""At n = 4 every nonempty ban of at most 4 cycles breaks strong RI: for each of these bans, up to renaming the
agents, a pair of profiles is found at random and tested with the group definition of other_readings.py.
A pair found is a proof for its ban. (The hub family and a ban of one arc have 5 banned cycles and keep strong RI,
by Theorem 2 of proof.md, so 4 cannot be replaced by 5.)
usage: python3 small_bans.py
"""
import itertools
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
import random
from other_readings import all_cycles, best_worst, core, improves, lists, norm, raised, rank

cyc = all_cycles(4)
hub = [c for c in cyc if 0 not in c]
arc = [c for c in cyc if (0, 1) in zip(c, c[1:] + c[:1])]
assert len(cyc) == 20 and len(hub) == len(arc) == 5
perms = list(itertools.permutations(range(4)))
classes = {}
for r in range(1, 5):
    for ban in itertools.combinations(cyc, r):
        key = min(tuple(sorted(norm(tuple(g[a] for a in c)) for c in ban)) for g in perms)
        classes.setdefault(key, set()).add(ban)
total = sum(map(len, classes.values()))
assert total == 20 + 190 + 1140 + 4845

rng = random.Random(7)
ls = [lists(4, a) for a in range(4)]


def fails(A, B, i, ban):
    a, b = core(A, ban, False), core(B, ban, False)
    if not a or not b:
        return False
    x, y = best_worst(A, a, i), best_worst(B, b, i)
    return rank(A, i, y[0]) > rank(A, i, x[0]) or rank(A, i, y[1]) > rank(A, i, x[1])


pool, most = [], 0
for ban in classes:
    s = set(ban)
    for k, (A, B, i) in enumerate(pool):
        if fails(A, B, i, s):
            pool.insert(0, pool.pop(k))
            break
    else:
        for t in range(2000000):
            A = [rng.choice(l) for l in ls]
            i = rng.randrange(4)
            B = list(A)
            j = rng.choice([a for a in range(4) if a != i])
            up = raised(A[j], i)
            if not up:
                continue
            B[j] = rng.choice(up)
            if fails(A, B, i, s):
                assert improves(A, B, i)
                pool.insert(0, (A, B, i))
                most = max(most, t)
                break
        else:
            raise SystemExit(f"no failure found for the ban {ban}")
print(f"n=4: {total} bans of 1 to 4 cycles in {len(classes)} classes, strong RI fails for each "
      f"({len(pool)} profile pairs suffice)")
