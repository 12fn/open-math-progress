#!/usr/bin/env python3
"""Referee rebuild of the lemma / theorem / corollary in intervals.md.

Route (different from blocks.py, which only counts closed subfamilies between the
endpoints and never tests isomorphism or placements): start at the upper code, repeatedly
take ALL covered codes (Theorem 4.5.10: delete one irreducible trunk), keep those that
still have the lower code as a minor, and merge isomorphic ones. Since PCode is graded,
this finds every class in the interval. Minor and isomorphism tests are by a generic
backtracking search for row bijections; it is told nothing about cores, leaves or degrees.

A code is (n, family): n nonempty words 0..n-1, family = nonempty proper trunks as bitmasks."""
from itertools import combinations
import random, sys
sys.setrecursionlimit(10000)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def closure_ok(F):
    F = set(F)
    return all((a & b) == 0 or (a & b) in F for a, b in combinations(F, 2))

def words_distinct(n, F):
    w = [0] * n
    for j, t in enumerate(F):
        for x in bits(t):
            w[x] |= 1 << j
    return all(w) and len(set(w)) == n

def embed(n, A, D):
    """Is there a bijection p of rows with p(A) a subfamily of D? (iff A is a minor of D,
    given both have n nonempty words). Exact search with safe pruning."""
    D = set(D)
    if len(A) > len(D):
        return None
    sizes = sorted({t.bit_count() for t in A})
    def prof(F):
        d = [[0] * len(sizes) for _ in range(n)]
        for t in F:
            s = t.bit_count()
            if s in sizes:
                k = sizes.index(s)
                for x in bits(t):
                    d[x][k] += 1
        return d
    pa, pd = prof(A), prof(D)
    dom = [sum(1 << y for y in range(n) if all(u <= v for u, v in zip(pa[x], pd[y])))
           for x in range(n)]
    for k in range(len(sizes)):              # counts of trunks of each size
        s = sizes[k]
        if sum(t.bit_count() == s for t in A) > sum(t.bit_count() == s for t in D):
            return None
    byrow = [[t for t in A if t >> x & 1] for x in range(n)]
    Dl = {}
    for t in D:
        Dl.setdefault(t.bit_count(), []).append(t)
    def matching_ok(dom, todo):
        match = {}
        def aug(x, seen):
            for y in bits(dom[x]):
                if y not in seen:
                    seen.add(y)
                    if y not in match or aug(match[y], seen):
                        match[y] = x
                        return True
            return False
        return all(aug(x, set()) for x in todo)
    def go(p, used, dom, todo):
        if not todo:
            return p
        if not matching_ok(dom, todo):
            return None
        x = min(todo, key=lambda z: (dom[z].bit_count(), -sum(pa[z])))
        for y in bits(dom[x]):
            q = dict(p); q[x] = y
            nd, good = dom[:], True
            rest = [z for z in todo if z != x]
            for z in rest:
                nd[z] &= ~(1 << y)
            for t in byrow[x]:
                img = 0
                for z in bits(t):
                    if z in q:
                        img |= 1 << q[z]
                # candidates for the image of t: trunks of same size containing the partial image
                allowed = 0
                for d in Dl.get(t.bit_count(), ()):
                    if d & img == img:
                        allowed |= d
                if not allowed:
                    good = False; break
                for z in bits(t):
                    if z not in q:
                        nd[z] &= allowed
                        if not nd[z]:
                            good = False
                if not good:
                    break
            if good:
                r = go(q, used | 1 << y, nd, rest)
                if r is not None:
                    return r
        return None
    r = go({}, 0, dom, list(range(n)))
    if r is not None:
        for t in A:
            assert sum(1 << r[x] for x in bits(t)) in D
        assert len(set(r.values())) == n
    return r

def covered(n, F):
    F = set(F)
    for t in F:
        up = [s for s in F if s & t == t and s != t]
        meet = -1
        for s in up:
            meet &= s
        if up and meet == t:
            continue                          # reducible
        G = F - {t}
        assert closure_ok(G) if len(G) < 40 else True
        if words_distinct(n, G):              # otherwise too few words to map onto the lower code
            yield frozenset(G)

def interval(n, A, Z):
    assert closure_ok(A) and closure_ok(Z) and words_distinct(n, A) and words_distinct(n, Z)
    assert embed(n, A, Z) is not None
    level, counts = [frozenset(Z)], [1]
    while len(level[0]) > len(A):
        new = []
        for C in level:
            for D in covered(n, C):
                if any(D == E for E in new) or embed(n, A, D) is None:
                    continue
                if not any(embed(n, D, E) for E in new):   # equal rank: embedding = isomorphism
                    new.append(D)
        level = new
        counts.append(len(level))
    return counts[::-1]

def lemma(V, A, Z):
    """intervals.md Lemma, for families of frozensets on the list V"""
    rows = list(V) + ["K1", "K2", "K3"]
    n = len(rows)
    ix = {r: i for i, r in enumerate(rows)}
    K = sum(1 << ix[r] for r in rows[-3:])
    G, nxt = set(), n
    for i in range(1, n + 1):
        for _ in range(i + 1):
            G.add(1 << (i - 1) | 1 << nxt); nxt += 1
    G |= {1 << i for i in range(nxt)}
    hat = lambda S: G | {K | sum(1 << ix[x] for x in s) for s in S}
    return nxt, hat(A), hat(Z)

def theorem(P, leq):
    """P[0] least. Returns the endpoint families of the theorem on V = P + '*'."""
    down = {x: frozenset(y for y in P if leq(y, x)) for x in P}
    A = {frozenset(), down[P[0]]} | {down[x] | {"*"} for x in P}
    return list(P) + ["*"], A, A | set(down.values())

def ideals(P, leq):
    Q = P[1:]
    c = [0] * (len(Q) + 1)
    for r in range(len(Q) + 1):
        for S in combinations(Q, r):
            if all(y in S for x in S for y in Q if leq(y, x)):
                c[r] += 1
    return c

if __name__ == "__main__":
    m = lambda s: sum(1 << "abcde".index(c) for c in s)
    B = [m(s) for s in ("b", "ab", "d", "be", "bce")]
    U = B + [m(s) for s in ("a", "c", "ac", "acd")]
    print("six-word example:", interval(5, B, U), flush=True)
    for k in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 4):
        # elements 0; layers pair, single, pair, ..., pair
        P, layer = [0], {0: 0}
        for j in range(2 * k - 1):
            for _ in range(2 if j % 2 == 0 else 1):
                layer[len(P)] = j + 1; P.append(len(P))
        leq = lambda x, y: x == y or layer[x] < layer[y]
        n, a, z = lemma(*theorem(P, leq))
        got = interval(n, a, z)
        print(f"k={k}: {n+1} words, ranks {len(a)}..{len(z)}:", got, got == [1, 2, 1] * k, flush=True)
    # The theorem on random small meet-semilattices, against a direct count of ideals
    rng = random.Random(7)
    done = 0
    while done < 12:
        g = rng.randint(2, 4)
        F = {frozenset(x for x in range(g) if rng.random() < .55) for _ in range(rng.randint(2, 6))}
        ch = True
        while ch:
            new = {a & b for a in F for b in F} - F
            F |= new; ch = bool(new)
        P = sorted(F, key=lambda s: (len(s), sorted(s)))
        if not 4 <= len(P) <= 7:
            continue
        leq = lambda x, y: x <= y
        n, a, z = lemma(*theorem(P, leq))
        got, want = interval(n, a, z), ideals(P, leq)
        print("random meet-semilattice of size", len(P), got, got == want, flush=True)
        assert got == want
        done += 1
