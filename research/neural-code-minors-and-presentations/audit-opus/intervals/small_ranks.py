#!/usr/bin/env python3
"""Build ALL of PCode up to a given rank and test every interval for unimodality.

Codes of rank r <-> (meet-semilattice with r+1 elements, set of non-codewords), where the
semilattice is the intersection completion and only nonzero elements that are meets of
strictly larger elements may be missing (dissertation, Example 4.5.14).
Covers: Theorem 4.5.10, delete one irreducible trunk, merge words that become equal."""
import sys, time
from collections import defaultdict, Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

# ---- isomorphism of (rows, trunks) incidence structures -------------------------------
def rows_of(n, F):
    return [sum(1 << j for j, t in enumerate(F) if t >> x & 1) for x in range(n)]

def refine(n, F):
    R = rows_of(n, F)
    cr, ct = [0] * n, [0] * len(F)
    for _ in range(4):
        cr2 = [hash((cr[x], tuple(sorted(ct[j] for j in bits(R[x]))))) for x in range(n)]
        ct2 = [hash((ct[j], tuple(sorted(cr[x] for x in bits(F[j]))))) for j in range(len(F))]
        cr, ct = cr2, ct2
    return cr, (n, len(F), tuple(sorted(cr)), tuple(sorted(ct)))

def iso(n, F, cF, G, cG):
    Gs = set(G)
    R, S = rows_of(n, F), rows_of(n, G)
    order = sorted(range(n), key=lambda x: (cF.count(cF[x]), x))
    # partial check: multiset of restricted trunk traces must agree
    def go(i, p, used):
        if i == n:
            return {sum(1 << p[x] for x in bits(t)) for t in F} == Gs
        x = order[i]
        for y in range(n):
            if used >> y & 1 or cG[y] != cF[x]:
                continue
            p[x] = y
            done = order[:i + 1]
            a = Counter(sum(1 << k for k, z in enumerate(done) if t >> z & 1) for t in F)
            b = Counter(sum(1 << k for k, z in enumerate(done) if t >> p[z] & 1) for t in G)
            if a == b and go(i + 1, p, used | 1 << y):
                return True
            del p[x]
        return False
    return go(0, {}, 0)

class Table:
    def __init__(s):
        s.items, s.b = [], defaultdict(list)
    def add(s, n, F, new=True):
        F = tuple(sorted(F))
        c, key = refine(n, F)
        for i in s.b[key]:
            m, G, cG = s.items[i]
            if iso(n, F, c, G, cG):
                return i
        if not new:
            raise KeyError("covered code missing from the list")
        s.items.append((n, F, c)); s.b[key].append(len(s.items) - 1)
        return len(s.items) - 1

# ---- meet-semilattices, grown by adding maximal elements -----------------------------
def semilattices(maxsize):
    """down[x] = bitmask of elements <= x; element 0 is least"""
    level = [[1]]
    yield 1, level
    for size in range(2, maxsize + 1):
        T, out = Table(), []
        for down in level:
            n = len(down)
            princ = set(down)
            def ideals(i, D):
                if i == n:
                    yield D; return
                yield from ideals(i + 1, D)
                if down[i] & ~D == 1 << i:
                    yield from ideals(i + 1, D | 1 << i)
            for D in ideals(1, 1):
                if all((D & d) in princ for d in down):
                    new = down + [D | 1 << n]
                    before = len(T.items)
                    # order iso type = iso type of the family of principal down-sets
                    if T.add(n + 1, new) == before:
                        out.append(new)
        level = out
        yield size, level

def codes(rank_max):
    levels = []
    for size, L in semilattices(rank_max + 1):
        T = Table()
        for down in L:
            up = [sum(1 << x for x in range(size) if down[x] >> y & 1) for y in range(size)]
            red = []
            for y in range(1, size):
                m = -1
                for x in bits(up[y] & ~(1 << y)):
                    m &= down[x]
                if m != -1 and m == down[y]:
                    red.append(y)
            for pick in range(1 << len(red)):
                missing = sum(1 << red[i] for i in bits(pick))
                words = [x for x in range(1, size) if not missing >> x & 1]
                F = [sum(1 << i for i, x in enumerate(words) if up[y] >> x & 1) for y in range(1, size)]
                assert len(set(F)) == size - 1 and 0 not in F
                T.add(len(words), F)
        print(f"rank {size-1}: {len(L)} intersection complete, {len(T.items)} codes", flush=True)
        levels.append(T)
    return levels

def covers(n, F):
    for t in F:
        m = -1
        for s in F:
            if s & t == t and s != t:
                m &= s
        if m == t:
            continue
        G = [s for s in F if s != t]
        R = rows_of(n, G)
        keep = {}
        for x in range(n):
            if R[x] and R[x] not in keep:
                keep[R[x]] = x
        reps = list(keep.values())
        H = [sum(1 << i for i, x in enumerate(reps) if s >> x & 1) for s in G]
        assert len(set(H)) == len(G)
        yield len(reps), H

def unimodal(c):
    i = 0
    while i + 1 < len(c) and c[i] <= c[i + 1]: i += 1
    while i + 1 < len(c) and c[i] >= c[i + 1]: i += 1
    return i == len(c) - 1

if __name__ == "__main__":
    R = int(sys.argv[1]); t0 = time.time()
    lev = codes(R)
    off = [0]
    for T in lev: off.append(off[-1] + len(T.items))
    down = []
    for r, T in enumerate(lev):
        for n, F, _ in T.items:
            d = 1 << len(down)
            if r:
                for m, H in covers(n, F):
                    d |= down[off[r - 1] + lev[r - 1].add(m, H, new=False)]
            down.append(d)
    N = len(down)
    up = [0] * N
    for x in range(N):
        for y in bits(down[x]): up[y] |= 1 << x
    print("poset built", N, "codes", round(time.time() - t0), "s", flush=True)
    masks = [((1 << off[r + 1]) - 1) ^ ((1 << off[r]) - 1) for r in range(R + 1)]
    rk = [r for r in range(R + 1) for _ in range(off[r], off[r + 1])]
    total = 0; bad = defaultdict(list)
    for x in range(N):
        for y in bits(down[x]):
            total += 1
            I = down[x] & up[y]
            c = [(I & masks[r]).bit_count() for r in range(rk[y], rk[x] + 1)]
            if not unimodal(c): bad[rk[x]].append((y, x, c))
    print("intervals tested", total)
    for r in range(R + 1):
        b = bad.get(r, [])
        print(f"top rank {r}: {len(b)} non-unimodal", Counter((rk[y], tuple(c)) for y, x, c in b).most_common(12))
        W = Counter()
        for y, x, c in b:
            W[lev[rk[y]].items[y - off[rk[y]]][0] + 1, lev[r].items[x - off[r]][0] + 1] += 1
        if b:
            print("   by (words below, words above):", sorted(W.items()))
            y, x, c = b[0]
            print("   first example", c, lev[rk[y]].items[y - off[rk[y]]][:2], lev[r].items[x - off[r]][:2])
    print(round(time.time() - t0), "s")
