"""Exact checks for the page on triangle chains in Johnson graphs. Standard library only, a few seconds.

Delta_i: vertices 1..N with N = i + 2, j joined to j+1 and j+2, and the vertex 0 (= w) joined to 1 and N."""
from itertools import combinations, permutations


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)


def delta(i):
    N = i + 2
    E = {frozenset((a, b)) for a in range(1, N + 1) for b in (a + 1, a + 2) if b <= N}
    return range(N + 1), E | {frozenset((0, 1)), frozenset((0, N))}


def without(graph, v):
    V, E = graph
    return [u for u in V if u != v], {e for e in E if v not in e}


def is_labelling(L, graph):
    """distinct sets of equal size n, adjacent exactly if they share n - 1 elements"""
    V, E = graph
    n = len(next(iter(L.values())))
    return (set(L) == set(V) and all(len(s) == n for s in L.values()) and len(set(L.values())) == len(L)
            and all((len(L[x] & L[y]) == n - 1) == (frozenset((x, y)) in E) for x, y in combinations(V, 2)))


def find_labelling(graph):
    """Complete search for a connected graph with v vertices. Sets of size v - 1 are enough (PROOF.md, Section 6).
    The first set is {-1,...,-n}. Untouched old elements are interchangeable, and so are new elements."""
    V, E = graph
    order = [V[0]]
    while len(order) < len(V):
        order.append(next(v for v in V if v not in order and any(frozenset((u, v)) in E for u in order)))
    n = len(V) - 1
    start = frozenset(range(-n, 0))

    def rec(L, i, old, new):     # old elements -1..-old were removed at some time, new elements 1..new were used
        if i == len(order):
            return dict(L)
        v = order[i]
        base = L[next(u for u in order if u in L and frozenset((u, v)) in E)]
        for x in base:
            if x < -old - 1:
                continue
            for y in list(range(-old, 0)) + list(range(1, new + 2)):
                if y in base or y == x:
                    continue
                s = base - {x} | {y}
                if all(s != t and (len(s & t) == n - 1) == (frozenset((u, v)) in E) for u, t in L.items()):
                    L[v] = s
                    r = rec(L, i + 1, max(old, -x), max(new, y))
                    if r:
                        return r
                    del L[v]
        return None
    L = rec({order[0]: start}, 1, 0, 0)
    if L:
        need(is_labelling(L, graph), "labelling found by the search")
    return L


def odd(i):
    """PROOF.md, Section 2: a labelling of Delta_i for odd i >= 5"""
    m, M = (i + 1) // 2, (i + 1) // 2 + 2
    L = {0: frozenset((0, 1, 2))}
    for l in range(m + 1):
        L[2 * l + 1] = frozenset((l + t) % M for t in (1, 2, 3))
    for k in range(1, m + 1):
        L[2 * k] = frozenset(((k + 1) % M, (k + 2) % M, "b"))
    return L


def even_minus(i, j):
    """PROOF.md, Section 4: a labelling of Delta_i without the vertex j, for even i >= 6 and 1 < j < N"""
    N = i + 2
    if (N - j) % 2 == 0:
        return {(0 if v == 0 else N + 1 - v): s for v, s in even_minus(i, N + 1 - j).items()}
    m, M, k = N // 2, N // 2 + 1, (j - 1) // 2

    def I(l):
        return frozenset((l + t) % M for t in range(3))

    def J(l, b):
        return frozenset((l % M, (l + 1) % M, b))
    L = {0: I(m)}
    for l in range(k):
        L[2 * l + 1] = I(l)
    for l in range(1, k + 2):
        L[2 * l] = J(l, "b")
    for l in range(k + 1, m):
        L[2 * l + 1], L[2 * l + 2] = J(l, "c"), I(l)
    return L


# 1. The example: Delta_6 without v3, and the small odd cases
ex = {1: "012", 2: "12b", 4: "23b", 5: "23c", 6: "234", 7: "34c", 8: "340", 0: "401"}
ex = {v: frozenset(t) for v, t in ex.items()}
need(is_labelling(ex, without(delta(6), 3)), "the example")
need(ex == {v: frozenset(map(str, t)) for v, t in even_minus(6, 3).items()}, "the example is the general construction")
print("Delta_6 without v3: the labelling in the README is correct")
need(is_labelling({v: frozenset(t) for v, t in {1: "12", 2: "13", 3: "14", 0: "24"}.items()}, delta(1)), "Delta_1")
need(is_labelling({v: frozenset(t) for v, t in {1: "12", 2: "13", 3: "14", 4: "34", 5: "45", 0: "25"}.items()}, delta(3)), "Delta_3")
print("Delta_1 and Delta_3: labellings with pairs are correct")

# 2. The construction for odd i
for i in range(5, 200, 2):
    need(is_labelling(odd(i), delta(i)), f"odd i = {i}")
print("Delta_i for odd i = 5 to 199: the construction is correct")

# 3. Complete search for small i
for i in range(1, 9):
    found = find_labelling(delta(i)) is not None
    print(f"complete search, Delta_{i}:", "labellable" if found else "not labellable")
    need(found == (i % 2 == 1), "the parity theorem for small i")

# 4. Small graphs named in the paper of DeVos, Dyck, Jedwab and Simon


def isomorphic(A, B):
    (V, E), (X, F) = A, B
    return len(V) == len(X) and len(E) == len(F) and any(
        all((frozenset((p[a], p[b])) in F) == (frozenset((V[a], V[b])) in E) for a, b in combinations(range(len(V)), 2))
        for p in permutations(X))


def graph(edges):
    E = {frozenset(e.split("-")) for e in edges.split()}
    return sorted({v for e in E for v in e}), E


need(isomorphic(delta(2), graph("Y1-Y3 Y1-Y4 Y1-Y5 Y2-Y3 Y2-Y4 Y2-Y5 Y3-Y4")), "graph (iii) of Theorem 3.3")
six = graph("U1-U2 U1-U3 U2-U3 U2-U4 U3-U4 U1-U5 U5-U6 U6-U4")
need(isomorphic(without(delta(4), 5), six) and isomorphic(without(delta(4), 2), six), "graph (ii) of Claim 3.6")
need(all(find_labelling(without(six, v)) for v in six[0]), "graph (ii) is minimal")
print("Delta_2 is graph (iii) of Theorem 3.3, and Delta_4 without v5 (or v2) is graph (ii) of Claim 3.6")

# 5. Which vertex-deleted subgraphs of Delta_i, i even, are still not labellable?
for i in (2, 4, 6):
    G = delta(i)
    bad = [v for v in G[0] if find_labelling(without(G, v)) is None]
    print(f"complete search, i = {i}: vertices whose removal does not help:", *(bad or ["none"]))
    need(bad == ([2, 5] if i == 4 else []), "the theorem for small i")
for i in range(6, 100, 2):
    G, N = delta(i), i + 2
    for j in range(2, N):
        need(is_labelling(even_minus(i, j), without(G, j)), f"i = {i}, without {j}")
    big = odd(i + 1)                              # vertices 0..N+1
    need(is_labelling({v: big[v] for v in range(1, N + 1)}, without(G, 0)), "without w")
    last = {v: big[v + 1] for v in range(2, N + 1)}
    last[0] = big[0]
    need(is_labelling(last, without(G, 1)), "without the first vertex")
    need(is_labelling({(0 if v == 0 else N + 1 - v): s for v, s in last.items()}, without(G, N)), "without the last vertex")
print("Delta_i for even i = 6 to 98: every graph with one vertex removed has a correct labelling")
print("ALL CHECKS PASS")
