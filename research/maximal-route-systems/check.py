"""Checks for PROOF.md: route systems of a graph and the set S(G) of all shortest paths.
Exact and exhaustive, standard Python only.   Run: python3 check.py [N]   (N = largest order in part 3; 6 if left out)
A graph is a dict: vertex -> set of neighbours. A path is a tuple of different vertices.
"S(G) is maximal" is decided like this. A larger route system contains a path p outside S(G) of smallest length, and then
p without its last vertex and p without its first vertex are in S(G) (Axioms II and III). So it is enough to add each such p to
S(G) and to apply Axioms II, III, IV until nothing changes or until a sequence with a repeated vertex appears."""
import sys
from itertools import combinations, permutations, product

N = int(sys.argv[1]) if len(sys.argv) > 1 else 6


def graph(vertices, edges):
    g = {v: set() for v in vertices}
    for a, b in edges:
        g[a].add(b)
        g[b].add(a)
    return g


def all_paths(g):
    out, todo = [], [(v,) for v in g]
    while todo:
        p = todo.pop()
        out.append(p)
        todo += [p + (w,) for w in g[p[-1]] if w not in p]
    return out


def shortest(g):
    out = set()
    for v in g:
        dist, level = {v: 0}, [(v,)]
        while level:
            out.update(level)
            for p in level:
                for w in g[p[-1]]:
                    dist.setdefault(w, len(p))
            level = [p + (w,) for p in level for w in g[p[-1]] if dist[w] == len(p)]
    return out


def is_path(p):
    return len(set(p)) == len(p)


def put(p, q):
    """Axiom IV: replace the part of p between the ends of q by q; None if p does not have these ends in this order"""
    if q[0] in p and q[-1] in p:
        i, j = p.index(q[0]), p.index(q[-1])
        if i < j:
            return p[:i] + q + p[j + 1:]
    return None


def close(s, p):
    """the closure of s and p under Axioms II, III, IV; or the first sequence found that is not a path"""
    r, todo = set(s), [p]
    while todo:
        p = todo.pop()
        if p in r:
            continue
        r.add(p)
        new = [p[::-1]] + ([p[:-1]] if len(p) > 1 else [])
        for q in r:
            new += [x for x in (put(p, q), put(q, p)) if x is not None]
        for x in new:
            if not is_path(x):
                return None, x
            if x not in r:
                todo.append(x)
    return r, None


def is_route_system(g, r):
    """all five axioms, directly from their wording"""
    return (all(is_path(p) and all(b in g[a] for a, b in zip(p, p[1:])) for p in r)
            and all((u, v) in r for u in g for v in g[u])
            and all(p[::-1] in r for p in r)
            and all(p[:-1] in r for p in r if len(p) > 1)
            and all(put(p, q) is None or put(p, q) in r for p in r for q in r)
            and {(p[0], p[-1]) for p in r} == {(u, v) for u in g for v in g})


def first_paths(g, s):
    """the paths p outside s such that p without its last vertex and p without its first vertex are in s"""
    return [q for p in s for w in g[p[-1]] if w not in p for q in [p + (w,)] if q not in s and q[1:] in s]


def larger(g):
    """a route system that is larger than S(g), or None if S(g) is maximal"""
    s = shortest(g)
    for p in first_paths(g, s):
        r, _ = close(s, p)
        if r is not None:
            return r
    return None


def bipartite(g):
    colour = {}
    for start in g:
        if start in colour:
            continue
        colour[start], todo = 0, [start]
        while todo:
            v = todo.pop()
            for w in g[v]:
                if w not in colour:
                    colour[w] = 1 - colour[v]
                    todo.append(w)
                elif colour[w] == colour[v]:
                    return False
    return True


def connected(g):
    seen = {next(iter(g))}
    todo = list(seen)
    while todo:
        for w in g[todo.pop()]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == len(g)


def induced(g, vs):
    return {v: g[v] & set(vs) for v in vs}


def canonical(g):
    """a name that is the same for isomorphic graphs"""
    col = {v: 0 for v in g}
    for _ in g:
        key = {v: (col[v], sorted(col[w] for w in g[v])) for v in g}
        ranks = sorted(map(repr, key.values()))
        col = {v: ranks.index(repr(key[v])) for v in g}
    classes = [[v for v in g if col[v] == c] for c in sorted(set(col.values()))]
    best = None
    for choice in product(*(permutations(c) for c in classes)):
        order = [v for c in choice for v in c]
        name = tuple(b in g[a] for a, b in combinations(order, 2))
        if best is None or name > best:
            best = name
    return len(g), best


def connected_graphs(n):
    """all connected graphs with n vertices, one for each isomorphism class; each one has a vertex that is not a cut vertex"""
    level = [graph([0], [])]
    for k in range(1, n):
        names = {}
        for g in level:
            for m in range(1, k + 1):
                for nb in combinations(range(k), m):
                    h = {v: set(g[v]) for v in g}
                    h[k] = set(nb)
                    for v in nb:
                        h[v].add(k)
                    names.setdefault(canonical(h), h)
        level = list(names.values())
    return level


def blocks(g):
    """maximal connected subgraphs without a cut vertex, straight from the definition"""
    out = []
    for m in range(len(g), 1, -1):
        for vs in combinations(g, m):
            if any(set(vs) <= b for b in out):
                continue
            h = induced(g, vs)
            if connected(h) and (m == 2 or all(connected(induced(h, set(vs) - {v})) for v in vs)):
                out.append(set(vs))
    return [induced(g, b) for b in out]


def multipartite(parts):
    return graph([v for p in parts for v in p], [(u, v) for p, q in combinations(parts, 2) for u in p for v in q])


def edges(g):
    return sum(map(len, g.values())) // 2


print("1. The graph K(1,2,3): parts d | a b | x y z")
K = multipartite(["d", "ab", "xyz"])
P = all_paths(K)
S = shortest(K)
assert S == {p for p in P if len(p) == min(len(q) for q in P if (q[0], q[-1]) == (p[0], p[-1]))}
first = first_paths(K, S)
assert set(first) == {p for p in P if p not in S and p[:-1] in S and p[1:] in S}
print("   vertices", len(K), " edges", edges(K), " bipartite", bipartite(K))
print("   paths", len(P), " shortest paths", len(S), " S(K) is a route system:", is_route_system(K, S))
print("   paths outside S(K) whose two shorter parts are in S(K):", len(first), " with 3 vertices",
      sum(len(p) == 3 for p in first), " with 4 vertices", sum(len(p) == 4 for p in first))
bad = [p for p in P if p not in S and close(S, p)[0] is None]
print("   for", len(bad), "of all", len(P) - len(S), "paths outside S(K) the axioms lead to a sequence that is not a path")
assert larger(K) is None and len(bad) == len(P) - len(S)

print("2. The steps of the proof by hand")
R = set(S)


def step(text, wanted):
    """text: 'start pqr', 'reverse p', 'drop p' (without the last vertex), 'behead p' (without the first) or 'in p put q'"""
    w = text.split()
    if w[0] == "start":
        R.clear()
        R.update(S)
        x = tuple(w[1])
        assert x not in S and is_path(x)
    elif w[0] == "in":
        assert tuple(w[1]) in R and tuple(w[3]) in R, text
        x = put(tuple(w[1]), tuple(w[3]))
    else:
        x = tuple(w[1])
        assert x in R, text
        x = {"reverse": x[::-1], "drop": x[:-1], "behead": x[1:]}[w[0]]
    assert x == tuple(wanted), (text, x)
    if is_path(x):
        R.add(x)
    print("  ", text.ljust(18), "->", wanted, "" if is_path(x) else "  NOT A PATH")
    return is_path(x)


def by_hand(a, d):
    """the route a d x, for two neighbours a, d outside the part x y z"""
    done = [step(*s) for s in (
        (f"start {a}{d}x", f"{a}{d}x"), (f"in z{a}x put {a}{d}x", f"z{a}{d}x"), (f"drop z{a}{d}x", f"z{a}{d}"),
        (f"reverse {a}{d}x", f"x{d}{a}"), (f"in x{a}y put x{d}{a}", f"x{d}{a}y"), (f"behead x{d}{a}y", f"{d}{a}y"),
        (f"in z{d}y put z{a}{d}", f"z{a}{d}y"), (f"in z{a}{d}y put {d}{a}y", f"z{a}{d}{a}y"))]
    assert all(done[:-1]) and not done[-1]


by_hand("a", "d")
by_hand("d", "a")
print("   the route a x d gives x d b, which ends in the part x y z:")
step("start axd", "axd")
step("in adb put axd", "axdb")
step("behead axdb", "xdb")
squares = [p for p in first if len(p) == 4]
for u, v, w, z in squares:
    assert z in K[u] and (u, z, w) in S and put((u, z, w), (u, v, w, z)) == (u, v, w, z, w)
print("   the", len(squares), "paths u v w z with 4 vertices: u z w is in S(K), and it becomes u v w z w, not a path")

print("3. All connected graphs with at most", N, "vertices, up to isomorphism")
print("   vertices  graphs  bipartite  not bipartite  of these S(G) maximal")
found, cut = {}, 0
for n in range(1, N + 1):
    graphs, count = connected_graphs(n), [0, 0, 0]
    maximal = {}
    for g in graphs:
        s = shortest(g)
        r = larger(g)
        maximal[canonical(g)] = r is None
        assert is_route_system(g, s)
        if r is not None and n < 7:
            assert s < r and is_route_system(g, r)
        if bipartite(g):
            count[0] += 1
            assert r is None  # Theorem 3 of the paper
        else:
            count[1] += 1
            if r is None:
                count[2] += 1
                found.setdefault(n, []).append(g)
    print(f"   {n:8}  {len(graphs):6}  {count[0]:9}  {count[1]:13}  {count[2]:21}")
    if n <= 6:
        for g in graphs:
            if n > 1:
                assert maximal[canonical(g)] == all(larger(b) is None for b in blocks(g))
                cut += len(blocks(g)) > 1
print("   bipartite: always maximal (Theorem 3 of the paper). For every graph with at most 6 vertices, S(G) is maximal")
print("   exactly if S(B) is maximal for every block B. Each larger route system with at most 6 vertices satisfies I to V.")
print("  ", cut, "of the graphs with at most 6 vertices have more than one block")
if N >= 6:
    assert canonical(K) in map(canonical, found[6])
    assert len(found[6]) == 2
    for g in found[6]:
        rest = [f"{a}{b}" for a, b in combinations(g, 2) if b not in g[a]]
        print("   order 6:", edges(g), "edges; pairs that are not adjacent:", " ".join(rest),
              "= K(1,2,3)" if canonical(g) == canonical(K) else "= K(1,2,3) without the edge dx")
    no_dx = graph(K, [(u, v) for u, v in combinations(K, 2) if v in K[u] and {u, v} != {"d", "x"}])
    assert canonical(no_dx) in map(canonical, found[6])

print("4. Theorem 2: complete multipartite graphs with at least 3 parts")


def sizes(n, m, low=1):
    if m == 0:
        return [()] if n == 0 else []
    return [(k,) + rest for k in range(low, n // m + 1) for rest in sizes(n - k, m - 1, k)]


def built(parts):
    """the larger route system of the proof, for sizes that do not fulfil the condition"""
    new = set()
    if len(parts[0]) == len(parts[1]) == 1:
        new.add((parts[0][0], parts[2][0], parts[1][0]))
    else:
        cycle = [parts[k % 3][k // 3] if k // 3 < len(parts[k % 3]) else None for k in range(6)]
        for length, start in product((3, 4), range(6)):
            p = tuple(cycle[(start + k) % 6] for k in range(length))
            if None not in p:
                new.add(p)
    return shortest(multipartite(parts)) | new | {p[::-1] for p in new}


for n in range(3, 10):
    yes, no = [], []
    for m in range(3, n + 1):
        for size in sizes(n, m):
            parts = [[(i, j) for j in range(k)] for i, k in enumerate(size)]
            g = multipartite(parts)
            if size.count(1) <= 1 and sum(k <= 2 for k in size) <= 2:
                yes.append("(" + ",".join(map(str, size)) + ")")
                assert larger(g) is None
            else:
                no.append(size)
                assert shortest(g) < built(parts) and is_route_system(g, built(parts))
    print(f"   {n} vertices: not maximal for {len(no):2} graphs, maximal for {len(yes)}:", *yes)

print("5. Planted errors: false statements that must be recognised")
print("   S(G) maximal for K(1,2,2):", larger(multipartite(["d", "ab", "xy"])) is None,
      "| for K(1,1,3):", larger(multipartite(["d", "a", "xyz"])) is None)
print("   S(K) without the path xay is a route system:", is_route_system(K, S - {tuple("xay")}))
print("   S(K) with adx and xda is a route system:", is_route_system(K, S | {tuple("adx"), tuple("xda")}))
print("   the set of all paths of K is a route system:", is_route_system(K, set(P)))


def words(text):
    return {tuple(p) for p in text.split()}


tri, square = graph("abc", ["ab", "bc", "ac"]), graph("abcd", ["ab", "bc", "cd", "ad"])
line, tail = graph("abc", ["ab", "bc"]), graph("abcde", ["ab", "bc", "cd", "ad", "ce"])
K_minus = graph(K, [(u, v) for u, v in combinations(K, 2) if v in K[u] and {u, v} != {"d", "x"}])
print("   sets that break only one condition (paths of the graph, I, II, III, IV, V):",
      is_route_system(K_minus, S), is_route_system(tri, shortest(tri) - words("ab ba") | words("acb bca")),
      is_route_system(square, shortest(square) - words("cba")), is_route_system(tail, shortest(tail) - words("abc cba")),
      is_route_system(tri, set(all_paths(tri))), is_route_system(line, shortest(line) - words("abc cba")))
print("ALL CHECKS PASS")
