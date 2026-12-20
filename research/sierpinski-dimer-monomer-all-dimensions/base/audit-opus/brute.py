"""Brute force: build SG_d(n) as an explicit graph and count matchings by corner pattern."""
import sys
from itertools import combinations
from functools import lru_cache
sys.setrecursionlimit(100000)

def build(d, n):
    N = d + 1
    # stage 0: K_N on vertices 0..N-1, corners = [0..N-1]
    edges = {frozenset(e) for e in combinations(range(N), 2)}
    corners = list(range(N)); nv = N
    for _ in range(n):
        # N copies; copy i offset; identify copy i corner j with copy j corner i
        parent = {}
        def vid(c, x): return (c, x)
        # union-find over (copy, vertex)
        uf = {}
        def find(a):
            while uf.get(a, a) != a:
                a = uf[a]
            return a
        for i in range(N):
            for j in range(i + 1, N):
                a, b = find((i, corners[j])), find((j, corners[i]))
                if a != b: uf[a] = b
        reps = {}
        for c in range(N):
            for x in range(nv):
                r = find((c, x))
                if r not in reps: reps[r] = len(reps)
        new_edges = set()
        for c in range(N):
            for e in edges:
                a, b = tuple(e)
                new_edges.add(frozenset((reps[find((c, a))], reps[find((c, b))])))
        corners = [reps[find((i, corners[i]))] for i in range(N)]
        edges = new_edges; nv = len(reps)
    return nv, edges, corners

def count_by_pattern(nv, edges, corners):
    adj = [[] for _ in range(nv)]
    for e in edges:
        a, b = tuple(e); adj[a].append(b); adj[b].append(a)
    cidx = {c: i for i, c in enumerate(corners)}
    # enumerate all matchings recursively (exhaustive)
    counts = {}
    matched = [False] * nv
    def rec(u):
        while u < nv and matched[u]:
            u += 1
        if u == nv:
            pat = tuple(int(matched_by[c]) for c in corners)
            counts[pat] = counts.get(pat, 0) + 1
            return
        # u unmatched
        matched[u] = True; matched_by[u] = False
        rec(u + 1)
        for w in adj[u]:
            if w > u and not matched[w]:
                matched[w] = True; matched_by[u] = True; matched_by[w] = True
                rec(u + 1)
                matched[w] = False; matched_by[w] = False
        matched[u] = False; matched_by[u] = False
    matched_by = [False] * nv
    rec(0)
    return counts

if __name__ == "__main__":
    from recur import step, clique_row
    for d, n in [(2, 1), (2, 2), (3, 1), (4, 1), (3, 2)]:
        nv, edges, corners = build(d, n)
        N = d + 1
        assert nv == N * (N**n + 1) // 2, (nv,)
        assert len(edges) == N**(n + 1) * d // 2
        if nv > 20:
            print(f"d={d} n={n}: skip brute force (nv={nv})"); continue
        cnt = count_by_pattern(nv, edges, corners)
        # check symmetry: depends only on |T|
        byk = {}
        for pat, c in cnt.items():
            byk.setdefault(sum(pat), set()).add(c)
        assert all(len(s) == 1 for s in byk.values()), byk
        brute = [byk[k].pop() if k in byk else 0 for k in range(N + 1)]
        v = clique_row(N)
        for _ in range(n):
            v, _B = step(v, N)
        total = sum(cnt.values())
        print(f"d={d} n={n} nv={nv} brute={brute} recur={v} total={total} match={brute == v}")
        assert brute == v
    # Paper Table VII (d=3) and Table IX (d=4), stage 2, as printed in cond-mat/0702071
    v = clique_row(4)
    for _ in range(2): v, _B = step(v, 4)
    assert v == [7365569811, 7816070424, 8289450499, 8786476992, 9307910577], v
    v = clique_row(5)
    for _ in range(2): v, _B = step(v, 5)
    assert v == [27951923701499685610752, 34593006758221606500864, 42806033106111666338688,
                 52961649817161203920896, 65517552720775495239744, 81038847105336439783296], v
    v = clique_row(4)
    for _ in range(3): v, _B = step(v, 4)
    assert v[0] == 2724928560954289860903291271266882549492483 and v[4] == 3447311668153174611916613662896955348826742
    print("paper tables VII/IX stage 2-3 reproduced")
