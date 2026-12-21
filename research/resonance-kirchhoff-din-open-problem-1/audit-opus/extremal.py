"""Enumerate all catacondensed benzenoids with h hexagons (fixed lattice polyhexes, no vertex in
three hexagons, cell graph a tree), dedupe up to lattice symmetry, compute exact RKf_p."""
import sys
from indep import graph_from_hexes, kirchhoff, DIRS, brute_count, pauling

def nbrs(h):
    q, r = h
    return [(q + dq, r + dr) for dq, dr in DIRS]

def cube(h):
    q, r = h
    return (q, r, -q - r)

def uncube(c):
    return (c[0], c[1])

SYMS = []
for rot in range(6):
    for refl in (False, True):
        SYMS.append((rot, refl))

def apply(sym, h):
    x, y, z = cube(h)
    rot, refl = sym
    if refl:
        x, y = y, x
    for _ in range(rot):
        x, y, z = -z, -x, -y
    return (x, y)

def canon(S):
    best = None
    for s in SYMS:
        T = [apply(s, h) for h in S]
        mq = min(t[0] for t in T); mr = min(t[1] for t in T)
        T = tuple(sorted((t[0] - mq, t[1] - mr) for t in T))
        if best is None or T < best:
            best = T
    return best

def verts_of(h):
    q, r = h
    X, Y = 2 * q + r, 3 * r
    from indep import CORN
    return [(X + dx, Y + dy) for dx, dy in CORN]

def ok(S):
    cnt = {}
    for h in S:
        for v in verts_of(h):
            cnt[v] = cnt.get(v, 0) + 1
    if max(cnt.values()) >= 3:
        return False
    Sset = set(S)
    e = sum(1 for h in S for g in nbrs(h) if g in Sset) // 2
    return e == len(S) - 1  # tree (no holes)

def enumerate_cata(hmax):
    levels = {1: {canon([(0, 0)])}}
    for h in range(2, hmax + 1):
        new = set()
        for S in levels[h - 1]:
            Sset = set(S)
            for x in S:
                for g in nbrs(x):
                    if g not in Sset:
                        T = list(S) + [g]
                        if ok(T):
                            new.add(canon(T))
        levels[h] = new
    return levels

def classify(S):
    Sset = set(S)
    deg = {h: sum(g in Sset for g in nbrs(h)) for h in S}
    branched = any(d >= 3 for d in deg.values())
    return 'branched' if branched else 'chain'

if __name__ == '__main__':
    hmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    lv = enumerate_cata(hmax)
    for h in range(1, hmax + 1):
        rows = []
        for S in sorted(lv[h]):
            n, E, col, _ = graph_from_hexes(S)
            if n <= 26:
                M0, _ = pauling(n, E, col)
                assert brute_count(n, E) == M0
            M, K, _, _ = kirchhoff(n, E, col)
            rows.append((K, M, classify(S), S))
        rows.sort()
        print(f"h={h}: {len(rows)} catacondensed benzenoids")
        for K, M, cl, S in rows:
            print(f"   K={K}  (~{float(K):.4f})  M={M}  {cl}  hexes={list(S)}")
