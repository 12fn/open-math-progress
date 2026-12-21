"""Compare the sweep's starphene formulas against independent exact computation.
(A) K from lattice geometry + Kasteleyn matching counts + exact grounded inverse  vs  formula (3)
    (the sweep's formula.py star(), imported as the object under test).
(B) The abstract ladder model of proof.md §1 is isomorphic to the lattice graph, and the
    conductances (1) equal the true Pauling bond orders, edge by edge.
(C) Per-pair formula (7), re-implemented here from the text of proof.md §3, equals the true
    effective resistance for EVERY vertex pair; and (1/2) sum over ordered pairs equals K.
"""
import sys, importlib.util, random, time
from fractions import Fraction as Fr
import networkx as nx
import flint
from indep import graph_from_hexes, kirchhoff, starphene_hexes

spec = importlib.util.spec_from_file_location('sweepformula', '../formula.py')
sf = importlib.util.module_from_spec(spec); spec.loader.exec_module(sf)


def abstract(a3):
    """Ladder model of proof.md §1. Returns node list, edges with claimed conductance."""
    M = 1
    for a in a3: M *= a + 1
    M += 1
    E = {}
    for i, l in enumerate(a3):
        P = (M - 1) // (l + 1)
        u = Fr(P, M)
        m = 2 * l
        for j in range(m + 1):
            if j % 2 == 0:
                E[((i, j, 'T'), (i, j, 'B'))] = u
        for j in range(m):
            k = j // 2
            p = (l - k) * u if j % 2 == 0 else 1 - (l - k) * u
            for s in 'TB':
                E[((i, j, s), (i, j + 1, s))] = p
    for i in range(3):
        E[((i, 0, 'B'), ((i + 1) % 3, 0, 'T'))] = Fr(1, M)
    return M, E


def pair_formula7(a3, M, E, load):
    """proof.md (7) for load dict vertex->value (sum zero)."""
    arms = []
    for i, l in enumerate(a3):
        m = 2 * l
        u = E[((i, 0, 'T'), (i, 0, 'B'))]
        w = [(u if (m - j) % 2 == 0 else Fr(0)) for j in range(m + 1)]
        p = [E[((i, m - 1 - b, 'T'), (i, m - b, 'T'))] for b in range(m)]
        q = [load.get((i, m - j, 'T'), 0) + load.get((i, m - j, 'B'), 0) for j in range(m + 1)]
        z = [load.get((i, m - j, 'T'), 0) - load.get((i, m - j, 'B'), 0) for j in range(m + 1)]
        k, t, Q, C = 2 * w[0], Fr(z[0]), Fr(q[0]), Fr(0)
        for j in range(m):
            C += Q * Q / (2 * p[j]) + t * t / (2 * (p[j] + k))
            k, t = 2 * w[j + 1] + p[j] * k / (p[j] + k), z[j + 1] + p[j] * t / (p[j] + k)
            Q += q[j + 1]
        arms.append((Q, t, k, C))
    Qs = [x[0] for x in arms]
    I = [Qs[0], -Qs[2], Fr(0)]
    s = [I[i - 1] + I[i] for i in range(3)]
    lam = -(M * sum(I) + sum((arms[i][1] + s[i]) / arms[i][2] for i in range(3))) / \
        (3 * M + 2 * sum(1 / x[2] for x in arms))
    J = [x + lam for x in I]
    R = M * sum(x * x for x in J)
    for i, (Q, t, k, C) in enumerate(arms):
        R += C + (t + J[i - 1] + J[i]) ** 2 / (2 * k)
    return R


def check_pairs(a3):
    hexes = starphene_hexes(*a3)
    n, edges, color, _ = graph_from_hexes(hexes)
    Mg, Kg, me, Gg = kirchhoff(n, edges, color)
    M, E = abstract(a3)
    assert M == Mg, (M, Mg)
    GA = nx.Graph(); GA.add_edges_from(E.keys())
    GG = nx.Graph(); GG.add_edges_from(edges)
    gm = nx.isomorphism.GraphMatcher(GA, GG)
    phi = next(gm.isomorphisms_iter())  # abstract -> lattice
    # (B) conductances
    for (x, y), c in E.items():
        a, b = sorted((phi[x], phi[y]))
        assert Fr(me[(a, b)], M) == c, ((x, y), c, me[(a, b)])
    # (C) per pair
    nodes = list(GA.nodes())
    def gget(i, j):
        if i == n - 1 or j == n - 1:
            return Fr(0)
        v = Gg[i, j]; return Fr(int(v.p), int(v.q))
    tot = Fr(0)
    for xi, x in enumerate(nodes):
        for y in nodes[xi + 1:]:
            X, Y = phi[x], phi[y]
            Rtrue = (gget(X, X) + gget(Y, Y) - 2 * gget(X, Y)) * M
            R7 = pair_formula7(a3, M, E, {x: 1, y: -1})
            R7b = pair_formula7(a3, M, E, {y: 1, x: -1})
            assert R7 == Rtrue == R7b, (a3, x, y, R7, Rtrue)
            tot += R7
    assert tot == Kg
    return n, len(nodes) * (len(nodes) - 1) // 2


if __name__ == '__main__':
    t0 = time.time()
    # (A) many triples incl. zeros, up to a few hundred vertices
    triples = set()
    for a in range(0, 6):
        for b in range(0, 6):
            for c in range(0, 6):
                triples.add((a, b, c))
    triples |= {(10, 10, 10), (20, 15, 9), (0, 0, 30), (25, 25, 25), (40, 3, 0), (33, 30, 0), (12, 0, 7), (60, 5, 2)}
    nA = 0
    for a3 in sorted(triples, key=sum):
        n, edges, color, _ = graph_from_hexes(starphene_hexes(*a3))
        M, K, _, _ = kirchhoff(n, edges, color)
        Ms, Ks = sf.star(*a3)
        ok = (M == Ms and K == Ks)
        nA += 1
        if not ok or sum(a3) >= 30:
            print('A', a3, 'n=', n, 'M=', M, 'match' if ok else f'MISMATCH ours={K} theirs={Ks}')
        assert ok
    print(f'(A) formula (3) == independent exact K on {nA} ordered triples; max n = {max(4*sum(t)+6 for t in triples)}')
    # (B)+(C)
    tests = [(0, 0, 0), (1, 0, 0), (0, 1, 2), (1, 1, 1), (2, 1, 0), (2, 2, 2), (3, 1, 2), (0, 0, 4), (4, 2, 1), (1, 5, 3), (3, 3, 3), (6, 0, 2)]
    for a3 in tests:
        n, pairs = check_pairs(a3)
        print(f'(B,C) {a3}: n={n}, graph iso + conductances (1) exact, formula (7) == true R on all {pairs} pairs (both orientations)')
    print('elapsed', round(time.time() - t0, 1), 's')
