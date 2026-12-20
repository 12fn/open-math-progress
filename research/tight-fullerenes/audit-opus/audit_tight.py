#!/usr/bin/env python3
"""Independent audit of the tight-fullerene construction (written from proof.md section 1 text only).

Builds the dual triangulation as described in prose, converts to a primal cubic plane graph
via an explicit rotation system, re-traces faces from scratch, verifies fullerene properties,
computes all zigzags (Petrie paths) and searches for railroads (cyclic sequences of hexagons
where consecutive hexagons share an edge and the entry/exit edges in each hexagon are opposite).
Self-intersecting railroads are covered: states are (hexagon, entry edge), so a hexagon may be
visited along different directions.
"""
import sys
from collections import defaultdict, deque


def dual_triangles(n):
    m = n // 2
    p = m + 1
    left = [(0, j + 1, j) for j in range(1, 5)] + [(0, 1, 5), (1, 6, 5)]
    tris = list(left)
    for i in range(1, m - 6 + 1):
        tris += [(i, i + 1, i + 6), (i, i + 6, i + 5)]
    tris += [tuple(p - x for x in t) for t in left]
    return tris


def primal_from_dual(tris):
    """Primal vertex = triangle index. Rotation at t=(a,b,c): neighbours across ab, bc, ca.
    Orientation consistency: every directed dual edge appears exactly once."""
    de = {}
    for k, (a, b, c) in enumerate(tris):
        for (u, v) in ((a, b), (b, c), (c, a)):
            if (u, v) in de:
                return None, "directed dual edge repeated (orientation or duplicate)"
            de[(u, v)] = k
    rot = []
    for k, (a, b, c) in enumerate(tris):
        r = []
        for (u, v) in ((a, b), (b, c), (c, a)):
            if (v, u) not in de:
                return None, "unpaired dual edge"
            r.append(de[(v, u)])
        rot.append(r)
    return rot, None


def trace_faces(rot):
    # face tracing: from dart (u->v), next dart is (v -> successor of u in rot[v])
    n = len(rot)
    pos = [{w: i for i, w in enumerate(rot[v])} for v in range(n)]
    seen = set()
    faces = []
    for u in range(n):
        for v in rot[u]:
            if (u, v) in seen:
                continue
            f = []
            a, b = u, v
            while (a, b) not in seen:
                seen.add((a, b))
                f.append((a, b))
                r = rot[b]
                c = r[(pos[b][a] + 1) % len(r)]
                a, b = b, c
            faces.append(f)
    return faces


def connected_without(adj, removed):
    n = len(adj)
    start = next(v for v in range(n) if v not in removed)
    seen = {start}
    dq = [start]
    while dq:
        x = dq.pop()
        for y in adj[x]:
            if y not in removed and y not in seen:
                seen.add(y)
                dq.append(y)
    return len(seen) == n - len(removed)


def check_fullerene(rot, n, full3conn=True):
    errs = []
    if len(rot) != n:
        errs.append("order %d != %d" % (len(rot), n))
    adj = [set(r) for r in rot]
    for v, r in enumerate(rot):
        if len(set(r)) != 3 or v in r:
            errs.append("vertex %d not simple cubic" % v)
        for w in r:
            if v not in adj[w]:
                errs.append("asymmetric adjacency")
    E = sum(len(r) for r in rot) // 2
    faces = trace_faces(rot)
    F = len(faces)
    if not connected_without(adj, set()):
        errs.append("disconnected")
    if n - E + F != 2:
        errs.append("Euler characteristic %d" % (n - E + F))
    sizes = [len(f) for f in faces]
    if any(s not in (5, 6) for s in sizes):
        errs.append("bad face size %s" % sorted(set(sizes)))
    if sizes.count(5) != 12:
        errs.append("pentagons=%d" % sizes.count(5))
    # each face boundary must be a simple cycle (no repeated vertex) -> polyhedral-ish
    for f in faces:
        vs = [a for a, b in f]
        if len(set(vs)) != len(vs):
            errs.append("face with repeated vertex")
    if full3conn:
        for a in range(n):
            for b in range(a + 1, n):
                if not connected_without(adj, {a, b}):
                    errs.append("not 3-connected (%d,%d)" % (a, b))
                    break
            else:
                continue
            break
    return errs, faces


def zigzags(rot):
    """Petrie paths: alternate left and right turns. Return list of zigzags as dart cycles.
    Each undirected edge lies on exactly two zigzag passes (counted with multiplicity)."""
    n = len(rot)
    pos = [{w: i for i, w in enumerate(rot[v])} for v in range(n)]
    seen = set()
    zs = []
    for u in range(n):
        for v in rot[u]:
            for parity in (0, 1):
                st = (u, v, parity)
                if st in seen:
                    continue
                cyc = []
                a, b, par = u, v, parity
                while (a, b, par) not in seen:
                    seen.add((a, b, par))
                    cyc.append((a, b, par))
                    r = rot[b]
                    step = 1 if par == 0 else -1
                    c = r[(pos[b][a] + step) % 3]
                    a, b, par = b, c, 1 - par
                zs.append(cyc)
    # each zigzag found twice (once per direction): canonicalise by undirected edge set+multiset
    canon = set()
    out = []
    for z in zs:
        key = tuple(sorted(tuple(sorted((a, b))) for a, b, _ in z))
        if key in canon:
            continue
        canon.add(key)
        out.append(z)
    return out


def railroads(rot, faces):
    """Return list of railroad cycles found. State = (face index, entry edge index in face)."""
    edge_faces = defaultdict(list)
    for fi, f in enumerate(faces):
        for k, (a, b) in enumerate(f):
            edge_faces[frozenset((a, b))].append((fi, k))
    for e, l in edge_faces.items():
        assert len(l) == 2, "edge not on two faces"
    succ = {}
    for fi, f in enumerate(faces):
        if len(f) != 6:
            continue
        for k in range(6):
            ko = (k + 3) % 6
            a, b = f[ko]
            (g1, k1), (g2, k2) = edge_faces[frozenset((a, b))]
            g, kg = (g2, k2) if g1 == fi else (g1, k1)
            if len(faces[g]) == 6:
                succ[(fi, k)] = (g, kg)
    # functional graph cycle detection
    color = {}
    cycles = []
    for s in succ:
        if s in color:
            continue
        path = []
        x = s
        while x in succ and x not in color:
            color[x] = 1
            path.append(x)
            x = succ[x]
        if x in color and color[x] == 1 and x in path:
            cycles.append(path[path.index(x):])
        for y in path:
            color[y] = 2
    return cycles, succ


def nanotube_dual(k):
    """(5,0)-type capped tube: poles N,S and k+2 rings of 5; n = 20+10k. Has a railroad if k>=1."""
    N, S = 0, 1
    def R(j, i):
        return 2 + 5 * j + (i % 5)
    L = k + 2
    tris = []
    for i in range(5):
        tris.append((N, R(0, i), R(0, i + 1)))
        tris.append((S, R(L - 1, i + 1), R(L - 1, i)))
    for j in range(L - 1):
        for i in range(5):
            # ring j vertex i adjacent to ring j+1 vertices i, i+1
            tris.append((R(j, i), R(j + 1, i), R(j, i + 1)))
            tris.append((R(j, i + 1), R(j + 1, i), R(j + 1, i + 1)))
    # fix orientation: make consistent by testing
    rot, err = primal_from_dual(tris)
    if err:
        tris = [(a, c, b) for (a, b, c) in tris]
    return tris


def audit(n, full3=True):
    tris = dual_triangles(n)
    rot, err = primal_from_dual(tris)
    if err:
        return {"n": n, "ok": False, "err": [err]}
    errs, faces = check_fullerene(rot, n, full3)
    zs = zigzags(rot)
    cyc, succ = railroads(rot, faces)
    zlens = sorted(len(z) for z in zs)
    # zigzag double cover sanity: total length = 2E
    if sum(zlens) != 3 * n:
        errs.append("zigzag lengths do not sum to 2E")
    return {"n": n, "ok": not errs and not cyc, "err": errs, "railroads": len(cyc),
            "nzig": len(zs), "zlens": zlens, "hexes": sum(1 for f in faces if len(f) == 6)}


if __name__ == "__main__":
    # detector sanity: nanotubes must have railroads; n=20 (k=0) must not
    for k in range(0, 5):
        tris = nanotube_dual(k)
        rot, err = primal_from_dual(tris)
        n = 20 + 10 * k
        errs, faces = check_fullerene(rot, n)
        cyc, _ = railroads(rot, faces)
        print("nanotube n=%d fullerene_errs=%s railroads=%d" % (n, errs, len(cyc)))
    bad = []
    sizes = [20] + list(range(24, 202, 2))
    for n in sizes:
        r = audit(n, full3=(n <= 120))
        if not r["ok"]:
            bad.append(r)
        print(n, "OK" if r["ok"] else "FAIL", "hex=%s zigzags=%s lens=%s rr=%s err=%s" % (
            r.get("hexes"), r.get("nzig"), r.get("zlens"), r.get("railroads"), r.get("err")))
    for n in (202, 512, 1000, 2026, 4002, 10000):
        r = audit(n, full3=False)
        print(n, "OK" if r["ok"] else "FAIL", "zigzags=%s rr=%s err=%s" % (r["nzig"], r["railroads"], r["err"]))
        if not r["ok"]:
            bad.append(r)
    print("FAILURES:", len(bad))
