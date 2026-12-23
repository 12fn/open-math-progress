"""Checks for other-readings.md (Python standard library only).

Written from the definitions for this page; it shares no code with the referee's ref.cpp and ext.cpp
or with model.py. A market is a list of tuples: L[a] = the objects agent a prefers to its own, best first.
A trade is a tuple w: agent a gets object w[a]. Blocking is tested for groups, exactly as it is defined:
the group is the set of agents that move in w.

usage: python3 other_readings.py
"""
import itertools
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
import random


def cycles_of(w):
    out, seen = [], set()
    for a in range(len(w)):
        if a not in seen and w[a] != a:
            c, b = [], a
            while b not in seen:
                seen.add(b); c.append(b); b = w[b]
            out.append(tuple(c))              # starts at its smallest agent
    return out


def norm(c):
    i = c.index(min(c))
    return tuple(c[i:] + c[:i])


def trades(L):
    """every trade in which each agent gets an acceptable object or its own"""
    n, out = len(L), []

    def go(a, used, w):
        if a == n:
            out.append(tuple(w)); return
        for o in tuple(L[a]) + (a,):
            if o not in used:
                go(a + 1, used | {o}, w + [o])
    go(0, frozenset(), [])
    return out


def core(L, ban, strict, group_may_use_ban=False):
    """strict=True: ordinary core (all members of a blocking group gain).
    strict=False: strong core (nobody loses, somebody gains)."""
    n = len(L)
    pos = [{o: k for k, o in enumerate(tuple(L[a]) + (a,))} for a in range(n)]
    T = trades(L)
    legal = [w for w in T if not any(c in ban for c in cycles_of(w))]
    moves = T if group_may_use_ban else legal
    out = []
    for z in legal:
        for w in moves:
            S = [a for a in range(n) if w[a] != a]
            if not S:
                continue
            d = [pos[a][z[a]] - pos[a][w[a]] for a in S]      # > 0: gains
            if (min(d) > 0) if strict else (min(d) >= 0 and max(d) > 0):
                break
        else:
            out.append(z)
    return out


def best_worst(L, C, i):
    r = tuple(L[i]) + (i,)
    p = sorted(r.index(z[i]) for z in C)
    return r[p[0]], r[p[-1]]


def rank(L, i, o):
    return (tuple(L[i]) + (i,)).index(o)


def improves(A, B, i):
    """B arises from A by moving object i up (or in) in lists of agents other than i"""
    if A[i] != B[i] or A == B:
        return False
    for a in range(len(A)):
        if a == i:
            continue
        x, y = tuple(A[a]) + (a,), tuple(B[a]) + (a,)
        if [o for o in x if o != i] != [o for o in y if o != i]:
            return False
        if i in x and (i not in y or y.index(i) > x.index(i)):
            return False
    return True


def lists(n, a):
    o = [b for b in range(n) if b != a]
    return [p for r in range(n) for p in itertools.permutations(o, r)]


def raised(l, i):
    """all lists obtained from l by moving i strictly up or in"""
    rest = tuple(o for o in l if o != i)
    top = l.index(i) if i in l else len(rest) + 1
    return [rest[:k] + (i,) + rest[k:] for k in range(min(top, len(rest) + 1))]


def all_cycles(n):
    return sorted({norm(p) for k in range(2, n + 1) for p in itertools.permutations(range(n), k)})


def show(C):
    return " ".join("(" + ",".join(map(str, z)) + ")" for z in C)


# --- 1. blocking groups may use banned cycles ----------------------------------------------------
def reading_one():
    cyc = all_cycles(3)
    P = list(itertools.product(*(lists(3, a) for a in range(3))))
    pairs = [(A, B, i) for A in P for i in range(3)
             for B in itertools.product(*(((A[a],) if a == i else (A[a],) + tuple(raised(A[a], i)))
                                          for a in range(3))) if B != A]
    compared = 0
    for m in range(1 << len(cyc)):
        ban = {c for k, c in enumerate(cyc) if m >> k & 1}
        K = {A: core(A, ban, False, True) for A in P}
        free = {A: core(A, set(), False) for A in P}
        for A in P:
            assert len(free[A]) == 1
            ok = not any(c in ban for c in cycles_of(free[A][0]))
            assert K[A] == (free[A] if ok else [])
        for A, B, i in pairs:
            if K[A] and K[B]:
                compared += 1
                assert rank(A, i, K[B][0][i]) <= rank(A, i, K[A][0][i])
    print(f"item 1, n=3: all 32 bans, {compared} comparisons with both cores nonempty, no fall")
    rng, compared, cyc = random.Random(1), 0, all_cycles(4)
    while compared < 4000:
        ban = set(rng.sample(cyc, rng.randint(1, 12)))
        A = [rng.choice(lists(4, a)) for a in range(4)]
        i = rng.randrange(4)
        B = [l if a == i else rng.choice([l] + raised(l, i)) for a, l in enumerate(A)]
        if A == B:
            continue
        a, b = core(A, ban, False, True), core(B, ban, False, True)
        if a and b:
            compared += 1
            assert len(a) == len(b) == 1 and rank(A, i, b[0][i]) <= rank(A, i, a[0][i])
    print(f"item 1, n=4: {compared} random comparisons with both cores nonempty, no fall")


# --- 2. the ordinary core ------------------------------------------------------------------------
def pair(name, A, B, i, ban, want=None):
    """best allotment of i falls when `ban` is banned, and does not when nothing is"""
    ban = {norm(tuple(ban))}
    assert improves(A, B, i)
    a, b = core(A, ban, True), core(B, ban, True)
    x, y = best_worst(A, a, i)[0], best_worst(B, b, i)[0]
    assert rank(A, i, y) > rank(A, i, x)
    if want:
        assert (sorted(a), sorted(b)) == want
    a0, b0 = core(A, set(), True), core(B, set(), True)
    assert rank(A, i, best_worst(B, b0, i)[0]) <= rank(A, i, best_worst(A, a0, i)[0])
    print(f"item 2, {name}: owner {i} falls from {x} to {y}; core {show(a)} -> {show(b)}; no fall without the ban")


def long_pair(k, extra=0):
    """banned cycle 0 -> 1 -> v1 -> ... -> vm -> 2 -> 3 -> 0, m = k-4, vj = agent 3+j; `extra` idle agents"""
    m = k - 4
    path = [1] + list(range(4, 4 + m)) + [2]
    A = [()] * (k + extra)
    A[1] = (3, path[1])
    for j in range(1, m + 1):
        A[path[j]] = (path[j + 1],)
    A[2], A[3] = (3,), (2, 0, 1)
    B = list(A)
    B[0] = (1,)
    return A, B, [0] + path + [3]


def ordinary_core():
    cyc = all_cycles(3)
    P = list(itertools.product(*(lists(3, a) for a in range(3))))
    compared = 0
    for m in range(1 << len(cyc)):
        ban = {c for k, c in enumerate(cyc) if m >> k & 1}
        K = {A: core(A, ban, True) for A in P}
        for A in P:
            for i in range(3):
                for B in itertools.product(*(((A[a],) if a == i else (A[a],) + tuple(raised(A[a], i)))
                                             for a in range(3))):
                    if B != A and K[A] and K[B]:
                        compared += 1
                        assert improves(A, B, i)
                        assert rank(A, i, best_worst(B, K[B], i)[0]) <= rank(A, i, best_worst(A, K[A], i)[0])
    print(f"item 2, n=3: all 32 bans, {compared} comparisons, the best allotment never falls")
    # n = 2: the same with one possible ban
    for ban in (set(), {(0, 1)}):
        for A in itertools.product(lists(2, 0), lists(2, 1)):
            for B in itertools.product(lists(2, 0), lists(2, 1)):
                for i in range(2):
                    if improves(A, B, i):
                        a, b = core(A, ban, True), core(B, ban, True)
                        assert a and b and rank(A, i, best_worst(B, b, i)[0]) <= rank(A, i, best_worst(A, a, i)[0])
    pair("ban (01), n=4", [(3, 1), (2, 0), (3, 0, 1), (2,)], [(1, 3), (2, 0), (3, 0, 1), (2,)], 1, (0, 1),
         ([(0, 1, 3, 2), (3, 0, 1, 2), (3, 1, 0, 2)], [(0, 1, 3, 2), (3, 1, 0, 2)]))
    pair("ban 0>1>2>0, n=4", [(1,), (0, 3), (1, 0), (2,)], [(1,), (0, 2, 3), (1, 0), (2,)], 2, (0, 1, 2),
         ([(1, 0, 2, 3), (1, 3, 0, 2)], [(1, 0, 2, 3)]))
    for k in range(4, 10):
        A, B, ban = long_pair(k)
        L = list(range(k))                                    # the allocation L of the proof
        for x, y in zip(ban[1:], ban[2:] + [ban[1]]):
            L[x] = y
        after = list(range(k)); after[2], after[3] = 3, 2     # the swap (23) alone
        a, b = core(A, {norm(tuple(ban))}, True), core(B, {norm(tuple(ban))}, True)
        assert tuple(L) in a and b == [tuple(after)]
        pair(f"ban of length {k}, n={k}", A, B, 1, ban)
    pair("ban of length 5, n=7 (two idle agents)", *long_pair(5, 2)[:2], 1, long_pair(5)[2])


# --- 3. facts quoted in README.md ----------------------------------------------------------------
def quoted():
    # with two banned swaps the worst strong-core allotment can fall with three agents
    ban = {(0, 1), (1, 2)}
    A, B = [(1, 2), (2,), (1, 0)], [(1, 2), (0, 2), (1, 0)]
    assert improves(A, B, 0)
    assert core(A, ban, False) == [(1, 2, 0)] and sorted(core(B, ban, False)) == [(1, 2, 0), (2, 0, 1)]
    # the pairs P1 and P2 of proof.md are sharp failures for the strong core and not for the ordinary core
    P1 = ([(3, 1), (2,), (1, 3), (2, 1, 0)], [(3, 1), (0, 2), (1, 3), (2, 1, 0)], 0, {(0, 3, 2, 1)})
    P2 = ([(3,), (3, 0), (1, 0, 3), (2, 1)], [(2, 3), (3, 2, 0), (1, 0, 3), (2, 1)], 2, {(1, 3, 2)})
    for A, B, i, ban in (P1, P2):
        assert improves(A, B, i)
        a, b = core(A, ban, False), core(B, ban, False)
        assert len(a) == len(b) == 1 and rank(A, i, b[0][i]) > rank(A, i, a[0][i])
        a, b = core(A, ban, True), core(B, ban, True)
        assert not (len(a) == len(b) == 1 and rank(A, i, b[0][i]) > rank(A, i, a[0][i]))
    # the example of README.md, with complete lists
    A = [(1, 2, 3), (2, 3, 0), (0, 3, 1), (0, 1, 2)]
    B = [(1, 2, 3), (2, 3, 0), (0, 3, 1), (1, 0, 2)]
    ban = {(0, 1, 2)}
    assert improves(A, B, 1)
    assert core(A, ban, False) == [(1, 2, 3, 0)] and core(B, ban, False) == [(2, 3, 0, 1)]
    a, b = core(A, set(), False), core(B, set(), False)
    assert rank(A, 1, b[0][1]) <= rank(A, 1, a[0][1])
    print(f"quoted facts: example, three agents with two banned swaps, P1 and P2: OK "
          f"(example without the ban: {show(a)} -> {show(b)})")


if __name__ == "__main__":
    reading_one()
    ordinary_core()
    quoted()
    print("OTHER READINGS OK")
