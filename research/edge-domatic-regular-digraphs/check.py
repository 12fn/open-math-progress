"""Exact checks for the page on regular digraphs with an MM-partition. Standard Python only.
A digraph is a list of edges (x, y, c): a street from x to y with colour c. Run: python3 check.py"""
import random
from itertools import combinations, permutations
from math import comb, factorial


def is_mm(k, edges, colours=None):
    """The definition, word for word; returns 'yes' or the first condition that fails."""
    colours = set(range(1, 2 * k + 2)) if colours is None else set(colours)
    out, inn = {}, {}
    for x, y, c in edges:
        for v in (x, y):
            out.setdefault(v, [])
            inn.setdefault(v, [])
        out[x].append((y, c))
        inn[y].append((x, c))
    arcs = {(x, y) for x, y, c in edges}
    if len(arcs) != len(edges):
        return "two equal edges"
    if any(x == y for x, y in arcs):
        return "loop"
    if any((y, x) in arcs for x, y in arcs):
        return "opposite edges"
    if any(len(out[v]) != k or len(inn[v]) != k for v in out):
        return "not regular"
    if {c for x, y, c in edges} != colours or len(colours) != 2 * k + 1:
        return "wrong colours"
    for v in out:
        here = [c for w, c in out[v] + inn[v]]
        if len(set(here)) != len(here):
            return "a colour is not a matching"
    for x, y, c in edges:
        if not {d for w, d in inn[x]} | {d for w, d in out[y]} >= colours - {c}:
            return "an edge misses a colour"
    return "yes"


def number(edges):
    return len({v for x, y, c in edges for v in (x, y)})


def connected(edges):
    nb = {}
    for x, y, c in edges:
        nb.setdefault(x, []).append(y)
        nb.setdefault(y, []).append(x)
    start = next(iter(nb))
    seen, todo = {start}, [start]
    while todo:
        for w in nb[todo.pop()]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == len(nb)


def out_sets(edges):
    """How often each set of colours is the set of outgoing colours."""
    out = {}
    for x, y, c in edges:
        out.setdefault(x, set()).add(c)
    count = {}
    for s in out.values():
        count[frozenset(s)] = count.get(frozenset(s), 0) + 1
    return count


def bracket(a, k):
    """Colours 1..2k+1 on a circle, '(' for the members of a and ')' for the others: the one free ')'."""
    waiting, free = 0, None
    for r in range(2):                      # the second round knows what is open from the first one
        for c in range(1, 2 * k + 2):
            if c in a:
                waiting += 1
            elif waiting:
                waiting -= 1
            elif r == 1:
                assert free is None
                free = c
    return free


def from_matching(k, m):
    """The construction: from a go to every other k-subset of a + m(a); the colour is the one left out."""
    return [(a, (a | {m[a]}) - {c}, c) for a in m for c in a]


def k_sets(k):
    return [frozenset(s) for s in combinations(range(1, 2 * k + 2), k)]


def cover(edges, t, shift):
    """t copies; the edge with number i goes from copy j to copy shift(i, x)[j]."""
    return [((x, j), (y, shift(i, x)[j]), c) for i, (x, y, c) in enumerate(edges) for j in range(t)]


def alternating(k):
    """The larger example on the even arrangements of the 2k+1 colours."""
    n, edges = 2 * k + 1, []
    for p in permutations(range(1, n + 1)):
        if sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n)) % 2 == 0:
            for j in range(k):
                q = list(p)
                q[j], q[k], q[k + 1 + j] = p[k], p[k + 1 + j], p[j]
                edges.append((p, tuple(q), p[j]))
    return edges


print("1. The construction with the bracket rule")
for k in range(1, 7):
    m = {a: bracket(a, k) for a in k_sets(k)}
    assert len({a | {m[a]} for a in m}) == comb(2 * k + 1, k + 1)
    e = from_matching(k, m)
    assert is_mm(k, e) == "yes" and connected(e) and number(e) == comb(2 * k + 1, k)
    print(f"   k = {k}: {number(e)} vertices, {len(e)} edges, all conditions hold, connected")
    if k == 2:
        two = e
        print("     ", ", ".join("".join(map(str, sorted(a))) + "+" + str(m[a]) for a in m))

print("2. The example with 10 vertices in the paper (matrix on p. 454)")
M = """0 +2 0 -5 +1 0 0 0 0 -4
-2 0 +3 0 0 +1 0 0 -5 0
0 -3 0 +4 0 0 +1 0 0 -2
+5 0 -4 0 0 0 0 +1 -3 0
-1 0 0 0 0 +2 0 -5 0 +3
0 -1 0 0 -2 0 +3 0 +4 0
0 0 -1 0 0 -3 0 +4 0 +5
0 0 0 -1 +5 0 -4 0 +2 0
0 +5 0 +3 0 -4 0 -2 0 0
+4 0 +2 0 -3 0 -5 0 0 0"""
M = [[int(s) for s in row.split()] for row in M.splitlines()]
assert all(M[i][j] == -M[j][i] for i in range(10) for j in range(10))
paper = [(i, j, M[i][j]) for i in range(10) for j in range(10) if M[i][j] > 0]
print("   conditions:", is_mm(2, paper), "| different sets of outgoing colours:", len(out_sets(paper)))


def matching_of(edges, k):
    """vertex -> (outgoing colours, missing colour)"""
    out, inn = {}, {}
    for x, y, c in edges:
        out.setdefault(x, set()).add(c)
        inn.setdefault(y, set()).add(c)
    return {frozenset(out[x]): (set(range(1, 2 * k + 2)) - out[x] - inn[x]).pop() for x in out}


print("3. All examples with 10 vertices for k = 2, as perfect matchings")


def matchings(sets, used, m):
    if len(m) == len(sets):
        yield dict(m)
        return
    a = sets[len(m)]
    for c in range(1, 6):
        if c not in a and a | {c} not in used:
            m[a] = c
            yield from matchings(sets, used | {a | {c}}, m)
            del m[a]


allm = list(matchings(k_sets(2), frozenset(), {}))
assert all(is_mm(2, from_matching(2, m)) == "yes" for m in allm)


def canonical(m):
    best = None
    for p in permutations(range(1, 6)):
        q = tuple(sorted((tuple(sorted(p[c - 1] for c in a)), p[d - 1]) for a, d in m.items()))
        best = q if best is None or q < best else best
    return best


kinds = {}
for m in allm:
    kinds.setdefault(canonical(m), []).append(m)
print(f"   {len(allm)} perfect matchings, all give examples; {len(kinds)} kinds up to renaming the colours, sizes",
      sorted(map(len, kinds.values())))
order = sorted(kinds, key=lambda q: len(kinds[q]))
print("   kind of the paper's example has size", len(kinds[canonical(matching_of(paper, 2))]),
      "| kind of the bracket rule has size", len(kinds[canonical(matching_of(two, 2))]),
      "| the same kind:", canonical(matching_of(paper, 2)) == canonical(matching_of(two, 2)))

print("4. Every set of k colours is the outgoing set equally often")
rng = random.Random(1)
tests = [(f"even arrangements, k = {k}", k, alternating(k)) for k in (1, 2, 3)]
for k in (1, 2, 3):
    base = from_matching(k, {a: bracket(a, k) for a in k_sets(k)})
    x0 = base[0][0]
    for t in (2, 3, 4):
        turn = [(j + 1) % t for j in range(t)]
        stay = list(range(t))
        e = cover(base, t, lambda i, x: turn if x == x0 else stay)
        assert connected(e)
        tests.append((f"connected cover, k = {k}, t = {t}", k, e))
        perms = [rng.sample(range(t), t) for _ in base]
        tests.append((f"random cover, k = {k}, t = {t}", k, cover(base, t, lambda i, x: perms[i])))
for name, k, e in tests:
    s = out_sets(e)
    assert is_mm(k, e) == "yes" and len(s) == comb(2 * k + 1, k) and len(set(s.values())) == 1
    print(f"   {name}: {number(e)} = {number(e) // len(s)} * {len(s)}")
assert number(alternating(3)) == comb(7, 3) * factorial(3) * factorial(4) // 2

print("5. The description of all examples, for random choices")
for k, t in ((1, 3), (2, 2), (2, 3), (2, 5), (3, 2), (3, 3)):
    states = []                             # (outgoing colours, colours that do not enter)
    for copy in range(t):                   # each copy: a matching with the colours renamed at random
        p = rng.sample(range(1, 2 * k + 2), 2 * k + 1)
        for a in k_sets(k):
            b = frozenset(p[c - 1] for c in a)
            states.append((b, b | {p[bracket(a, k) - 1]}))
    e = []
    for q in combinations(range(1, 2 * k + 2), k + 1):
        q = frozenset(q)
        for c in q:
            left = [x for x, (o, p) in enumerate(states) if p == q and c in o]
            right = [y for y, (o, p) in enumerate(states) if o == q - {c} and p != q]
            assert len(left) == len(right)
            rng.shuffle(right)
            e += [(x, y, c) for x, y in zip(left, right)]
    assert is_mm(k, e) == "yes" and number(e) == t * comb(2 * k + 1, k)
    print(f"   k = {k}, t = {t}: {number(e)} vertices, all conditions hold")

print("6. A search that uses only the definition: all connected examples with few vertices")


def search(k, limit):
    """Starts at one vertex and adds missing outgoing edges, to old vertices or to the next new one.
    Returns {number of vertices: number of completions} and the number of steps."""
    full = frozenset(range(1, 2 * k + 2))
    found, steps = {}, [0]
    out, inn = [dict() for _ in range(limit)], [dict() for _ in range(limit)]

    def fits(x, y, c):
        """Every edge has just 2k edges next to it, so they must show the 2k other colours once each."""
        def edge_ok(u, v, d):
            a, b = set(inn[u]), set(out[v])
            return d not in a and d not in b and not a & b
        return (all(edge_ok(x, w, d) for d, w in out[x].items()) and all(edge_ok(w, y, d) for d, w in inn[y].items())
                and all(edge_ok(w, x, d) for d, w in inn[x].items())
                and all(edge_ok(y, w, d) for d, w in out[y].items()))

    def go(size):
        steps[0] += 1
        v = next((v for v in range(size) if len(out[v]) < k), None)
        if v is None:       # as many edges enter as leave, at most k at each vertex: nothing is missing
            edges = [(v, w, c) for v in range(size) for c, w in out[v].items()]
            assert is_mm(k, edges) == "yes"
            found[size] = found.get(size, 0) + 1
            return
        # an edge that leaves v: its colour is larger than the colours chosen before at v
        low = max(out[v], default=0)
        for c in full - set(out[v]) - set(inn[v]):
            if c > low:
                for u in range(min(size + 1, limit)):
                    try_edge(v, u, c, max(size, u + 1))

    def try_edge(x, y, c, size):
        if x == y or len(out[x]) == k or len(inn[y]) == k:
            return
        if c in out[x] or c in inn[x] or c in out[y] or c in inn[y]:
            return
        if y in out[x].values() or x in out[y].values():
            return
        out[x][c] = y
        inn[y][c] = x
        if fits(x, y, c):
            go(size)
        del out[x][c], inn[y][c]

    # by symmetry the first vertex has the outgoing colours 1, ..., k
    for c in range(1, k + 1):
        out[0][c] = c
        inn[c][c] = 0
    go(k + 1)
    return found, steps[0]


for k, limit in ((1, 12), (2, 10)):
    found, steps = search(k, limit)
    print(f"   k = {k}, at most {limit} vertices: examples only with", sorted(found), f"vertices ({steps} steps)")
    assert sorted(found) == [n for n in range(1, limit + 1) if n % comb(2 * k + 1, k) == 0]

print("7. Planted errors")
wrong = [(x, y, 3 if (c == 1 and i == 0) else c) for i, (x, y, c) in enumerate(two)]
print("   one colour changed:", is_mm(2, wrong))
print("   one street turned:", is_mm(2, [(two[0][1], two[0][0], two[0][2])] + two[1:]))
print("   circle with 4 streets:", is_mm(1, [(0, 1, 1), (1, 2, 2), (2, 3, 3), (3, 0, 2)]))
bad = {a: min(set(range(1, 6)) - a) for a in k_sets(2)}
print("   'smallest missing colour' instead of brackets:", is_mm(2, from_matching(2, bad)))
print("ALL CHECKS PASS")
