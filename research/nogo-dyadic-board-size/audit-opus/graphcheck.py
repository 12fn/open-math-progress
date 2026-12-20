"""Rigorous, independent extraction of the conflict graph of a literal NoGo board.

Claim proved by this check (when it passes): a colored addition set T, every element singly
playable, is legal iff T contains no illegal colored pair. Hence the game is the colored
independent-set (graph deletion) game on the returned graph.

Argument. If T is illegal, some component C of the resulting board has no liberty. C is a
connected set of color-c original groups and c-filled vacancies, closed under same-color
adjacency, no group of which touches a never-fillable vacancy, and whose whole vacancy boundary
is filled by the opposite color (so each boundary vacancy is opp-playable). We enumerate every
such C and check that F(C) = (C's vacancies as c) + (boundary as opp) contains an illegal pair.
Since F(C) is a subset of T, T contains an illegal pair. Converse is heredity.
"""
import sys, json
from itertools import combinations
sys.path.insert(0, "..")
from engine import Board

OPP = {"X": "O", "O": "X"}


def extract(rows, cap=200000):
    b = Board(rows)
    V = b.V
    play = []
    for i in range(V):
        s = set()
        if b.legal(1 << i, 0):
            s.add("X")
        if b.legal(0, 1 << i):
            s.add("O")
        play.append(s)
    dead_vac = {i for i in range(V) if not play[i]}
    both = [i for i in range(V) if len(play[i]) == 2]
    pair_cache = {}

    def pair_illegal(a, b_):
        key = frozenset([a, b_])
        if key not in pair_cache:
            x = o = 0
            for (i, c) in (a, b_):
                if c == "X":
                    x |= 1 << i
                else:
                    o |= 1 << i
            pair_cache[key] = (x & o == 0) and not b.legal(x, o)
        return pair_cache[key]

    nsub = 0
    edges = set()
    for c in "XO":
        live = {g for g in range(b.G) if b.gcol[g] == c and b.gv[g] & dead_vac}
        # nodes: ('g',g) and ('v',i)
        def neigh(node):
            t, k = node
            if t == "g":
                for i in b.gv[k]:
                    if c in play[i]:
                        yield ("v", i)
            else:
                for g in b.vg[k]:
                    if b.gcol[g] == c and g not in live:
                        yield ("g", g)
                for j in b.vv[k]:
                    if c in play[j]:
                        yield ("v", j)
        nodes = [("g", g) for g in range(b.G) if b.gcol[g] == c and g not in live] + \
                [("v", i) for i in range(V) if c in play[i]]
        order = {nd: k for k, nd in enumerate(nodes)}

        def closed_and_boundary(S):
            bnd = set()
            for t, k in S:
                if t == "g":
                    for i in b.gv[k]:
                        if ("v", i) not in S:
                            bnd.add(i)
                else:
                    for g in b.vg[k]:
                        if b.gcol[g] == c and ("g", g) not in S:
                            return None  # adjacent friendly group outside (or live): not a dead component
                    for j in b.vv[k]:
                        if ("v", j) not in S:
                            bnd.add(j)
            for i in bnd:
                if OPP[c] not in play[i]:
                    return None
            return bnd

        # enumerate connected subsets containing root as minimum-order node
        for root in nodes:
            r0 = order[root]
            stack = [(frozenset([root]), frozenset(n for n in neigh(root) if order[n] > r0))]
            seen = set()
            while stack:
                S, ext = stack.pop()
                if S in seen:
                    continue
                seen.add(S)
                nsub += 1
                if nsub > cap:
                    raise RuntimeError("enumeration cap exceeded")
                bnd = closed_and_boundary(S)
                if bnd is not None:
                    F = [(k, c) for t, k in S if t == "v"] + [(i, OPP[c]) for i in bnd]
                    # F must be illegal (sanity) and contain an illegal pair
                    x = sum(1 << i for i, cc in F if cc == "X")
                    o = sum(1 << i for i, cc in F if cc == "O")
                    vs = [i for i, _ in F]
                    if len(set(vs)) == len(vs):
                        assert not b.legal(x, o), ("F(C) unexpectedly legal", S)
                        found = [p for p in combinations(F, 2) if pair_illegal(*p)]
                        if not found:
                            raise AssertionError(("higher-order conflict", c, sorted(S), F))
                        for p in found:
                            edges.add(frozenset(p))
                for nb in ext:
                    S2 = S | {nb}
                    ext2 = (ext - {nb}) | frozenset(m for m in neigh(nb) if order[m] > r0 and m not in S2)
                    stack.append((frozenset(S2), frozenset(ext2)))
    verts = {(i, next(iter(play[i]))) for i in range(V) if len(play[i]) == 1}
    return b, play, dead_vac, both, edges, verts, nsub


def colored_tree_canon(verts, edges):
    adj = {v: set() for v in verts}
    for e in edges:
        p, q = tuple(e)
        assert p in adj and q in adj
        adj[p].add(q); adj[q].add(p)
    comps = []
    left = set(verts)
    while left:
        s = left.pop()
        comp = {s}; st = [s]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in comp:
                    comp.add(w); st.append(w); left.discard(w)
        ne = sum(len(adj[u]) for u in comp) // 2
        assert ne == len(comp) - 1, "component not a tree"
        # center(s)
        deg = {u: len(adj[u]) for u in comp}
        layer = [u for u in comp if deg[u] <= 1]
        rem = len(comp)
        removed = set()
        while rem > 2:
            nl = []
            for u in layer:
                removed.add(u); rem -= 1
                for w in adj[u]:
                    if w not in removed:
                        deg[w] -= 1
                        if deg[w] == 1:
                            nl.append(w)
            layer = nl
        centers = [u for u in comp if u not in removed]

        def enc(u, par):
            return "(" + u[1] + "".join(sorted(enc(w, u) for w in adj[u] if w != par))  + ")"
        sys.setrecursionlimit(1000000)
        comps.append(min(enc(cn, None) for cn in centers) if len(centers) == 1 else
                     min(enc(centers[0], None), enc(centers[1], None),
                         "E" + "".join(sorted([enc(centers[0], centers[1]), enc(centers[1], centers[0])]))))
    return sorted(comps)


def expected(e):
    verts, edges = set(), set()
    if e == 0:
        return {("u", "X")}, set()
    h = [("hA", "X"), ("hB", "X"), ("hE", "O")]
    verts |= set(h)
    edges |= {frozenset([h[0], h[1]]), frozenset([h[1], h[2]])}
    n = e - 1
    prev = None
    for i in range(n):
        # P_n colors A,B,C Black, D,E White; swapped for -P_n
        A, B, C, D, E = [((L, i), col) for L, col in zip("ABCDE", "OOOXX")]
        verts |= {A, B, C, D, E}
        edges |= {frozenset([A, B]), frozenset([B, C]), frozenset([C, D]), frozenset([B, E])}
        if prev is not None:
            edges.add(frozenset([prev, A]))
        prev = D
    return verts, edges


def canon_exp(e):
    v, ed = expected(e)
    v2 = {(str(k), c) for k, c in v}
    ed2 = {frozenset((str(k), c) for k, c in p) for p in ed}
    return colored_tree_canon(v2, ed2)


if __name__ == "__main__":
    from construct import build
    es = [int(a) for a in sys.argv[1:]]
    for e in es:
        try:
            rows = json.load(open(f"../cert/e{e}.json"))
        except FileNotFoundError:
            rows = build(e)
        b, play, dead, both, edges, verts, nsub = extract(rows)
        got = colored_tree_canon(verts, edges)
        ok = got == canon_exp(e)
        print(f"e={e} side={b.n} vac={b.V} unplayable={len(dead)} bothcolor={len(both)} moves={len(verts)} "
              f"edges={len(edges)} subsets={nsub} graph==H+(-P_{e-1}): {ok}", flush=True)
        assert ok and not both
