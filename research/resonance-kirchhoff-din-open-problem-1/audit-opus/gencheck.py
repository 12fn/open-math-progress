"""Test the sweep's six-state general.py (object under test) against independent exact K.
(i) every lattice catacondensed benzenoid with h<=HMAX (Kasteleyn counts, exact inverse);
(ii) random ABSTRACT cell trees (incl. [6],[7]-helicene-type gluings that overlap on the lattice),
     with matching counts by brute-force enumeration (no Kasteleyn assumption)."""
import sys, random, importlib.util
from fractions import Fraction as Fr
import flint
from indep import graph_from_hexes, kirchhoff, CORN, brute_count, grounded_inverse
from extremal import enumerate_cata

spec = importlib.util.spec_from_file_location('sweepgeneral', '../general.py')
sg = importlib.util.module_from_spec(spec); spec.loader.exec_module(sg)

def faces_lattice(S):
    _, _, _, verts = graph_from_hexes(S)
    out = []
    for (q, r) in S:
        X, Y = 2 * q + r, 3 * r
        out.append([verts[(X + dx, Y + dy)] for dx, dy in CORN])
    return out

def K_brute(n, edges):
    M = brute_count(n, edges)
    me = {e: brute_count(n, edges, frozenset(e)) for e in edges}
    cov = [0] * n
    for (a, b), v in me.items():
        cov[a] += v; cov[b] += v
    assert all(c == M for c in cov)
    G = grounded_inverse(n, me)
    tr = sum((G[i, i] for i in range(n - 1)), flint.fmpq(0))
    tot = sum((G[i, j] for i in range(n - 1) for j in range(n - 1)), flint.fmpq(0))
    K = (n * tr - tot) * M
    return Fr(int(K.p), int(K.q))

def random_tree(h, rng, helix=None):
    faces = [list(range(6))]
    nxt = 6
    owner = {v: 1 for v in range(6)}
    for step in range(h - 1):
        while True:
            if helix is not None:
                i = len(faces) - 1
                f = faces[i]
                k = helix
            else:
                i = rng.randrange(len(faces)); f = faces[i]; k = rng.randrange(6)
            u, v = f[k], f[(k + 1) % 6]
            if owner[u] == 1 and owner[v] == 1:
                break
            if helix is not None:
                raise RuntimeError
        new = [v, u, nxt, nxt + 1, nxt + 2, nxt + 3]
        for x in new[2:]:
            owner[x] = 1
        owner[u] += 1; owner[v] += 1
        nxt += 4
        faces.append(new)
    edges = set()
    for f in faces:
        for k in range(6):
            a, b = f[k], f[(k + 1) % 6]
            edges.add((min(a, b), max(a, b)))
    return faces, nxt, sorted(edges)

if __name__ == '__main__':
    HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    lv = enumerate_cata(HMAX)
    cnt = 0
    for h in range(1, HMAX + 1):
        for S in lv[h]:
            n, E, col, _ = graph_from_hexes(S)
            _, K, _, _ = kirchhoff(n, E, col)
            f = faces_lattice(S)
            Kg = sg.index(f)
            Kg2 = sg.index(f[::-1])
            assert Kg == K == Kg2, (S, K, Kg, Kg2)
            cnt += 1
    print(f'(i) general.py == independent K on all {cnt} lattice catacondensed benzenoids, h<={HMAX}, both root orders')
    rng = random.Random(20261221)
    cnt = 0
    # helicene-type: always fuse on the edge two steps round from the previous fusion -> same-direction turns
    for h in (5, 6, 7):
        for k in (2, 3, 4):
            try:
                faces, n, E = random_tree(h, rng, helix=k)
            except RuntimeError:
                continue
            K = K_brute(n, E)
            assert sg.index(faces) == K == sg.index(faces[::-1]), ('helix', h, k)
            cnt += 1
    for trial in range(40):
        h = rng.randint(2, 7)
        faces, n, E = random_tree(h, rng)
        K = K_brute(n, E)
        Kg = sg.index(faces)
        assert Kg == K, (faces, K, Kg)
        cnt += 1
    print(f'(ii) general.py == brute-force K on {cnt} abstract cell trees (h<=7, incl. helicene-type gluings)')
