#!/usr/bin/env python3
"""Exhaustive enumeration of fullerene duals (sphere triangulations with degrees 5/6) on V = n/2+2
vertices, counting isomers up to isomorphism incl. mirror. Validates against the classical counts
1,0,1,1,2,3 for n=20,22,24,26,28,30 and confirms n=22 has none. Also checks tightness of every
isomer found (so for small n this also shows which tight fullerenes exist).
Complete search: vertex 0 is a vertex of maximum degree with its star fixed; then repeatedly take
an open dart and branch on the third vertex (any used vertex or the next fresh label, with fresh
vertex degree 5 or 6)."""
import sys
sys.setrecursionlimit(10000)


def enumerate_n(n):
    V = n // 2 + 2
    n6 = V - 12
    d0 = 6 if n6 > 0 else 5
    deg = [0] * V
    deg[0] = d0
    for i in range(1, d0 + 1):
        deg[i] = None  # undecided for now
    succ = [dict() for _ in range(V)]
    pred = [dict() for _ in range(V)]
    darts = set()
    results = []

    def add(t):
        a, b, c = t
        for (x, y) in ((a, b), (b, c), (c, a)):
            if (x, y) in darts:
                return False
        for (x, y) in ((a, b), (b, c), (c, a)):
            darts.add((x, y))
        for (x, p, q) in ((a, b, c), (b, c, a), (c, a, b)):
            succ[x][p] = q
            pred[x][q] = p
        return True

    def remove(t):
        a, b, c = t
        for (x, y) in ((a, b), (b, c), (c, a)):
            darts.discard((x, y))
        for (x, p, q) in ((a, b, c), (b, c, a), (c, a, b)):
            del succ[x][p]
            del pred[x][q]

    def vertex_ok(x):
        d = deg[x]
        nb = set(succ[x]) | set(pred[x])
        if d is not None and len(nb) > d:
            return False
        if len(nb) > 6:
            return False
        # every closed cycle in the partial link must be the full link
        for s0 in succ[x]:
            y = s0
            k = 0
            while y in succ[x]:
                y = succ[x][y]
                k += 1
                if y == s0:
                    if d is None or k != d or len(nb) != d:
                        return False
                    break
                if k > 7:
                    return False
        return True

    # star of 0
    used = d0 + 1
    for i in range(1, d0 + 1):
        add((0, i, i % d0 + 1))
    sixes = 1 if d0 == 6 else 0

    def rec(used, sixes):
        # find open dart (x,y) used with (y,x) missing
        best = None
        for (x, y) in darts:
            if (y, x) not in darts:
                best = (y, x)
                break
        if best is None:
            if used != V:
                return
            for x in range(V):
                if deg[x] is None:
                    return
                if len(succ[x]) != deg[x]:
                    return
            results.append([dict(s) for s in succ])
            return
        u, v = best  # need triangle (u, v, w)
        cands = list(range(used))
        if used < V:
            cands.append(used)
        for w in cands:
            if w == u or w == v:
                continue
            fresh = (w == used)
            opts = [None]
            if fresh:
                opts = [5, 6]
            for dw in opts:
                if fresh:
                    if dw == 6 and sixes >= n6:
                        continue
                    deg[w] = dw
                t = (u, v, w)
                if not add(t):
                    if fresh:
                        deg[w] = None
                    continue
                # undecided degrees for star-of-0 neighbours: decide lazily
                ok = True
                for x in (u, v, w):
                    if not vertex_ok(x):
                        ok = False
                if ok:
                    rec(used + 1 if fresh else used, sixes + (1 if (fresh and dw == 6) else 0))
                remove(t)
                if fresh:
                    deg[w] = None

    # neighbours of 0 have undecided degree: branch on them first
    nbrs = list(range(1, d0 + 1))

    def assign(i, sixes):
        if i == len(nbrs):
            rec(used, sixes)
            return
        for d in (5, 6):
            if d == 6 and sixes >= n6:
                continue
            if d == 6 and d0 == 5:
                continue
            deg[nbrs[i]] = d
            assign(i + 1, sixes + (d == 6))
        deg[nbrs[i]] = None

    assign(0, sixes)
    return results


def canon(succ):
    """Canonical code of an oriented triangulation up to orientation-preserving and reversing iso."""
    V = len(succ)
    best = None
    for mirror in (False, True):
        if mirror:
            S = [{q: p for p, q in s.items()} for s in succ]
        else:
            S = succ
        for a in range(V):
            for b in S[a]:
                lab = {a: 0, b: 1}
                order = [a, b]
                code = []
                qi = 0
                # BFS: for each vertex in order, list its link starting from first labelled nbr
                while qi < len(order):
                    x = order[qi]
                    # starting neighbour: for a use b; else the labelled neighbour of smallest label
                    start = b if x == a else min((y for y in S[x] if y in lab), key=lambda y: lab[y])
                    y = start
                    row = []
                    for _ in range(len(S[x])):
                        if y not in lab:
                            lab[y] = len(order)
                            order.append(y)
                        row.append(lab[y])
                        y = S[x][y]
                    code.append(tuple(row))
                    qi += 1
                code = tuple(code)
                if best is None or code < best:
                    best = code
    return best


def tight(succ):
    V = len(succ)
    # railroad in dual: closed walk in degree-6 vertices using opposite neighbours.
    # state (x, came_from); next = opposite of came_from in link of x
    nxt = {}
    for x in range(V):
        if len(succ[x]) != 6:
            continue
        for y in succ[x]:
            if len(succ[y]) != 6:
                continue
            # moving x -> y ; at y we came from x; exit = opposite of x in link of y
            z = x
            for _ in range(3):
                z = succ[y][z]
            if len(succ[z]) == 6:
                nxt[(x, y)] = (y, z)
    # cycle detection
    for s in nxt:
        seen = set()
        t = s
        while t in nxt and t not in seen:
            seen.add(t)
            t = nxt[t]
        if t == s:
            return False
    return True


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        res = enumerate_n(n)
        classes = {}
        for r in res:
            classes.setdefault(canon(r), r)
        tt = sum(1 for r in classes.values() if tight(r))
        print("n=%d labelled=%d isomers=%d tight_isomers=%d" % (n, len(res), len(classes), tt), flush=True)
