#!/usr/bin/env python3
"""Own execution of the recipe in the proof of Theorem 7.2 (Steps 1-6), exact rationals, own rounding
(Lemma 6.1 via an integral max-flow on the bipartite double cover). Every output is re-verified against
Definition 4.3 by audit.verify_mix and fed back. Usage: python3 step.py H_END"""
import sys, json, os
from fractions import Fraction as Fr
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit

def maxflow_01(nodes_b, arcs):
    """arcs: list of (left_node, right_node); find 0/1 y on arcs with deg = b on both sides. Returns y list."""
    # node ids: 'S', 'T', ('L',a), ('R',a)
    graph = {}
    cap = {}
    def add(u, v, c, key):
        graph.setdefault(u, []).append((v, key)); graph.setdefault(v, []).append((u, key))
        cap[(key, u, v)] = cap.get((key, u, v), 0) + c; cap.setdefault((key, v, u), 0)
    for a, b in nodes_b.items():
        if b: add('S', ('L', a), b, ('s', a)); add(('R', a), 'T', b, ('t', a))
    for idx, (l, r) in enumerate(arcs): add(('L', l), ('R', r), 1, ('e', idx))
    need = sum(nodes_b.values()); got = 0
    while True:
        prev = {'S': None}; q = deque(['S'])
        while q and 'T' not in prev:
            x = q.popleft()
            for y, key in graph.get(x, []):
                if y not in prev and cap[(key, x, y)] > 0: prev[y] = (x, key); q.append(y)
        if 'T' not in prev: break
        y = 'T'
        while prev[y] is not None:
            x, key = prev[y]; cap[(key, x, y)] -= 1; cap[(key, y, x)] += 1; y = x
        got += 1
    assert got == need, "rounding flow infeasible (contradicts Lemma 6.1)"
    return [cap[(('e', idx), ('R', r), ('L', l))] for idx, (l, r) in enumerate(arcs)]

def main(HEND):
    data = json.load(open(os.path.join(audit.ROOT, 'asym.json')))
    eps = Fr(1, 5000); V = 1000; N = 20
    rep = []; CASES = {r: audit.asym_case(r, data, eps, V, N, rep) for r in range(4)}
    _, states, src = audit.load_all(verbose=False)
    good = {}
    def isgood(v, l, n):
        tot = sum(n); return 4 * l <= v + 16 and all(abs(Fr(x, tot) - Fr(1, 4)) <= eps for x in n)
    for (v, l, n) in states:
        if v >= V and isgood(v, l, n):
            # prefer the one with the smallest deviation
            dev = max(abs(Fr(x, sum(n)) - Fr(1, 4)) for x in n)
            if v not in good or dev < good[v][0]: good[v] = (dev, (v, l, n))
    assert all(v in good for v in range(1000, 2008))
    minpair = None; maxdev = Fr(0); maxlevslack = None
    for h in range(2 * V + 8, HEND + 1):
        r = h % 4; K = CASES[r]; d, m = K['d'], K['m']; E, R, A, Bm, Dm, idx = K['E'], K['R'], K['A'], K['B'], K['Dm'], K['idx']
        th = [Fr(t, 16) for t in K['th16']]; u, w = K['u'], K['w']
        v0 = (h - d) // 2; assert (h - d) % 4 == 0
        comp = [good[v0 + c][1] for c in range(m)]
        l = max(s[1] for s in comp)
        Nc = [[x * 2 ** (l - s[1]) for x in s[2]] for s in comp]
        Mass = 15 * 2 ** (l - 3)
        for c in range(m): assert sum(Nc[c][k] * (v0 + c - k) for k in range(4)) == Mass
        g = [[Fr(Nc[c][k] * v0, Mass) for k in range(4)] for c in range(m)]
        dot = lambda a, b: sum(x * y for x, y in zip(a, b))
        Mg = [[sum(u[c] * dot(Dm[j][c], g[c]) for c in range(m)), sum(w[c] * dot(Dm[j][c], g[c]) for c in range(m))] for j in (2, 3)]
        e0 = [sum(th[c] * dot(Dm[j][c], g[c]) for c in range(m)) for j in (2, 3)]
        det = Mg[0][0] * Mg[1][1] - Mg[0][1] * Mg[1][0]
        al = -(Mg[1][1] * e0[0] - Mg[0][1] * e0[1]) / det
        be = -(-Mg[1][0] * e0[0] + Mg[0][0] * e0[1]) / det
        q = 2 ** (N - 1)
        al = Fr(round(al * q), q); be = Fr(round(be * q), q)
        theta = [th[c] + al * u[c] + be * w[c] for c in range(m)]
        t = [theta[c] * 2 ** N for c in range(m)]
        assert all(x.denominator == 1 and x > 0 and x % 2 == 0 for x in t) and sum(t) == 2 ** N
        t = [int(x) for x in t]
        Y = [t[c] * Nc[c][k] for c in range(m) for k in range(4)]
        vecY = Y + [Fr(sum(Y), 8)]
        x0 = [sum(R[e][b] * vecY[b] for b in range(len(vecY))) for e in range(len(E))]
        G = Fr(Mass * 2 ** N, v0)
        mp = min(x / G for x in x0)
        assert mp >= 0, ("negative pairing", h)
        minpair = mp if minpair is None else min(minpair, mp)
        for a in range(4 * m): assert sum(A[a][e] * x0[e] for e in range(len(E))) == Y[a]
        # Lemma 6.1
        qv = [x // 2 for x in x0]                      # floor(x0/2) (Fraction // int -> int)
        z = [x / 2 - qq for x, qq in zip(x0, qv)]
        b = {a: Fr(Y[a], 2) - sum(A[a][e] * qv[e] for e in range(len(E))) for a in range(4 * m)}
        assert all(v.denominator == 1 and v >= 0 for v in b.values())
        b = {a: int(v) for a, v in b.items()}
        arcs = []; owner = []
        for e, (c, i, c2, j) in enumerate(E):
            a1, a2 = idx[(c, i)], idx[(c2, j)]
            arcs.append((a1, a2)); owner.append(e); arcs.append((a2, a1)); owner.append(e)
        y = maxflow_01(b, arcs)
        zs = [Fr(0)] * len(E)
        for k, e in enumerate(owner): zs[e] += Fr(y[k], 2)
        x = [int(2 * (qv[e] + zs[e])) for e in range(len(E))]
        assert all(abs(x[e] - x0[e]) <= 2 and x[e] >= 0 for e in range(len(E)))
        for a in range(4 * m): assert sum(A[a][e] * x[e] for e in range(len(E))) == Y[a]
        lam = [(v0 + c + j) // 2 for (c, i, c2, j) in E]
        used = [e for e in range(len(E)) if x[e] >= 1]
        top = max(lam[e] for e in used)
        L0 = l + N
        F = [0] * 4
        for e in used: F[E[e][3]] += x[e]
        cert = {'h': h, 'v0': v0, 'd': d, 'lev': l, 'N': N, 'top': top,
                'classes': [[c, comp[c][1], list(comp[c][2]), t[c]] for c in range(m)],
                'pairs': [[E[e][0], E[e][1], E[e][2], E[e][3], x[e]] for e in used],
                'vec': [f * 2 ** (top - L0) for f in F]}
        st = audit.verify_mix(cert, states)
        states[st] = 'step'
        dev = max(abs(Fr(z_, sum(st[2])) - Fr(1, 4)) for z_ in st[2])
        assert 4 * top <= h + 16 and dev <= eps, ("not good", h, float(dev), top)
        maxdev = max(maxdev, dev)
        good[h] = (dev, st)
        if h % 500 == 0 or h == HEND:
            print(f"h={h}: ok so far; min pairing/G={float(minpair):.5f}, max deviation={float(maxdev):.3e}, top={top}", flush=True)
    print(f"DONE 2008..{HEND}: every step valid (Def 4.3) and good; min x0/G = {float(minpair):.5f}; max deviation {float(maxdev):.3e}")

if __name__ == '__main__':
    main(int(sys.argv[1]))
