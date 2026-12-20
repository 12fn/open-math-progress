#!/usr/bin/env python3
"""Referee's independent checker for the boundary-potential certificates (togni result).
Written from the mathematical statement in PROOFS.md Sec. 1 only (format inferred from the files).
Checks: (i) weights recomputed from geometry, (ii) the state set equals the set of ALL valid k-windows in R rows,
(iii) inequality (1) on every valid (k+1)-window, (iv) Phi, wmax, omega, C_b, thresholds; (v) for k=3 the tight-graph facts.
"""
import sys
from fractions import Fraction as F
from itertools import combinations

def ball_weight_even(r, c, y):
    # cells (x', y') with |x'|+|y'-y| <= r and y' <= c-1
    return sum(1 for dx in range(-r, r+1) for dy in range(-r, r+1)
               if abs(dx)+abs(dy) <= r and y+dy <= c-1)

def diamond_area_below(y, line=2, rad=2):
    # area of open diamond |x|+|t-y|<rad intersected with t<line, exact via integration of width 2(rad-|t-y|)
    # integrate over t in [y-rad, min(line, y+rad)] of 2*(rad-|t-y|)
    lo, hi = F(y-rad), F(min(line, y+rad))
    if hi <= lo: return F(0)
    def prim(t):  # antiderivative of 2(rad-|t-y|)
        u = t - y
        return 2*rad*u - (u*abs(u))
    return prim(hi) - prim(lo)

def main(path):
    with open(path) as fh:
        hdr = fh.readline().split()
        k = int(hdr[1]); R = int(hdr[3]); p = int(hdr[5]); q = int(hdr[7]); W = list(map(int, hdr[9:9+R]))
        ns = int(fh.readline().split()[1])
        phi = {}
        for line in fh:
            a = line.split()
            if not a: continue
            key = tuple(int(x) for x in a[:k]); assert key not in phi, "duplicate state"
            phi[key] = int(a[k])
    assert len(phi) == ns, (len(phi), ns)
    # (i) weights
    if k % 2 == 0:
        r = k//2; c = R - r
        Wg = [ball_weight_even(r, c, y) for y in range(R)]
    else:
        assert k == 3 and R == 4
        Wg = [diamond_area_below(y) for y in range(R)]
    print("k", k, "R", R, "p/q", F(p, q), "weights cert", W, "geom", [str(x) for x in Wg], "match", [F(x) for x in W] == [F(x) for x in Wg])
    assert [F(x) for x in W] == [F(x) for x in Wg]
    # valid columns: subsets of rows with pairwise gaps >= k+1; bit y = row y
    cols = []
    for msk in range(1 << R):
        rows = [y for y in range(R) if msk >> y & 1]
        if all(b - a >= k+1 for a, b in zip(rows, rows[1:])): cols.append(msk)
    wt = {c: sum(W[y] for y in range(R) if c >> y & 1) for c in cols}
    # forbidden rows for a new column given a column at horizontal distance d: rows within k-d (vertical) of a point
    def dil(c, rad):
        out = 0
        for y in range(R):
            if c >> y & 1:
                for yy in range(max(0, y-rad), min(R, y+rad+1)): out |= 1 << yy
        return out
    D = {(c, d): dil(c, k-d) for c in cols for d in range(1, k+1)}
    def compatible(win, new):  # win = tuple of previous columns, oldest first; last is at distance 1
        L = len(win)
        for j, c in enumerate(win):
            d = L - j
            if d <= k and (new & D[(c, d)]): return False
        return True
    # (ii) enumerate all valid k-windows
    allw = set()
    def dfs(win):
        if len(win) == k: allw.add(win); return
        for c in cols:
            if compatible(win, c): dfs(win + (c,))
    dfs(())
    print("valid k-windows:", len(allw), "cert states:", len(phi), "equal sets:", allw == set(phi))
    assert allw == set(phi)
    # (iii) inequality on all (k+1)-windows
    nwin = 0; bad = 0; tight = []
    for st, ph in phi.items():
        for c in cols:
            if compatible(st, c):
                nwin += 1
                nxt = st[1:] + (c,)
                slack = phi[nxt] - (q*wt[c] - p + ph)
                if slack < 0: bad += 1
                elif slack == 0: tight.append((st, nxt))
    vals = list(phi.values()); Phi = max(vals) - min(vals); wmax = max(wt.values())
    Cb = k*(wmax - F(p, q)) + F(Phi, q); omega = R - F(p, q)
    print("(k+1)-windows:", nwin, "violations:", bad, "Phi", Phi, "wmax", wmax, "C_b", Cb, "omega", omega)
    assert bad == 0
    if k % 2 == 0:
        r = k//2; c = R - r; s = 2*r*r+2*r+1
        print(" need omega > r-1/2:", omega > F(2*r-1, 2))
        # E(m) and threshold n0(m) = floor(E/(2omega-2r+1))+1, and min m with s*m-1 >= 2c
        den = 2*omega - 2*r + 1
        mmin = next(m for m in range(1, 100) if s*m-1 >= 2*c)
        for m in (mmin, mmin+1, 10):
            E = 2*r*(s*m-1+2*r) - 4*r*R + 2*Cb
            print(f"  m={m}: E={E}  contradiction for n > {E/den} i.e. n >= {int(E/den)+1}")
    if k == 3:
        tight_analysis(phi, tight)

def tight_analysis(phi, tight):
    succ = {s: set() for s in phi}
    for a, b in tight: succ[a].add(b)
    # SCCs via simple reachability (23 states)
    S = list(phi)
    reach = {s: set() for s in S}
    for s in S:
        stack = list(succ[s]); seen = set()
        while stack:
            x = stack.pop()
            if x in seen: continue
            seen.add(x); stack.extend(succ[x])
        reach[s] = seen
    oncycle = [s for s in S if s in reach[s]]
    print(" states on tight cycles:", oncycle)
    lat = {(0, 1, 0), (1, 0, 4), (0, 4, 0), (4, 0, 1)}
    assert set(oncycle) == lat, "cyclic part is not Lat"
    # edges within Lat
    e_lat = [(a, b) for a, b in tight if a in lat and b in lat]
    print(" tight edges within Lat:", e_lat)
    assert sorted(e_lat) == sorted([((0,1,0),(1,0,4)), ((1,0,4),(0,4,0)), ((0,4,0),(4,0,1)), ((4,0,1),(0,1,0))])
    # no walk Lat -> nonLat -> ... -> Lat
    ret = any(b not in lat and any(x in lat for x in reach[b]) for a, b in tight if a in lat)
    print(" leave-and-return possible:", ret, "; non-Lat states:", len(S) - 4)
    assert not ret
    # also: Lat states are all mutually reachable and every Lat state has exactly one tight successor in Lat
    # longest tight walk avoiding Lat (sanity: bounded since acyclic)
    import functools
    @functools.lru_cache(None)
    def lp(s):
        return 1 + max([lp(t) for t in succ[s] if t not in lat] or [0])
    print(" longest tight path within non-Lat states:", max(lp(s) for s in S if s not in lat))

if __name__ == "__main__":
    main(sys.argv[1])
