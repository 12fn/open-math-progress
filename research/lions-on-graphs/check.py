"""Checks for lions-on-graphs. Standard Python only, exact, a few seconds.
A state is (positions of the lions, set of clean vertices). All states that can be reached are searched."""
from itertools import combinations, combinations_with_replacement, permutations, product

errors = 0


def need(ok, text):
    global errors
    if not ok:
        errors += 1
        print("WRONG:", text)


def graph(n, edges):
    nb = [set() for _ in range(n)]
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    return nb


def step(nb, clean, old, new):
    """One step: lion i goes from old[i] to new[i], all at the same time. Returns the clean set afterwards."""
    used = {frozenset((a, b)) for a, b in zip(old, new) if a != b}
    return frozenset(new) | {z for z in clean
                             if all(d in clean or frozenset((z, d)) in used for d in nb[z])}


def search(nb, k, polite=False, stack=True):
    """A shortest clearing with k lions as a list of states, or None if there is none."""
    n = len(nb)
    everything = frozenset(range(n))
    start = combinations_with_replacement(range(n), k) if stack else combinations(range(n), k)
    before = {(p, frozenset(p)): None for p in start}
    queue = list(before)
    for state in queue:
        p, clean = state
        if clean == everything:
            path = []
            while state:
                path.append(state)
                state = before[state]
            return path[::-1]
        if polite:
            moves = [p] + [p[:i] + (w,) + p[i + 1:] for i in range(k) for w in nb[p[i]]]
        else:
            moves = product(*[[v, *nb[v]] for v in p])
        for q in moves:
            if not stack and len(set(q)) < k:
                continue
            new = (tuple(sorted(q)), step(nb, clean, p, q))
            if new not in before:
                before[new] = state
                queue.append(new)
    return None


def family(k):
    """x = 0, y = 1, the numbers 1, 2, 3 = 2, 3, 4, and k - 2 more vertices joined to everything."""
    n = k + 3
    missing = {(0, 1), (2, 3), (2, 4), (3, 4)}
    return graph(n, [e for e in combinations(range(n), 2) if e not in missing])


# 1. the clearing of the page
name = "xy123"
for k in range(2, 9):
    nb, rest = family(k), tuple(range(5, k + 3))
    walk = [(0, 2), (3, 1), (0, 4), (2, 1)]
    clean = frozenset(walk[0] + rest)
    sizes = [len(clean)]
    for a, b in zip(walk, walk[1:]):
        need(all(v in nb[u] for u, v in zip(a, b)) and len(set(b + rest)) == k, "legal step")
        clean = step(nb, clean, a + rest, b + rest)
        sizes.append(len(clean))
        if k == 2:
            print("   lions on", " and ".join(name[v] for v in b), "- clean:", " ".join(name[v] for v in sorted(clean)))
    need(len(clean) == k + 3, "all clean at the end")
print("1. the three steps clear the graph for k = 2, ..., 8")

# one lion walks along a path with three vertices in two steps; with a wrong start it would be faster
need(len(search(graph(3, [(0, 1), (1, 2)]), 1)) == 3, "start position")

# 2. complete search
for k in range(2, 6):
    nb = family(k)
    need(search(nb, k, polite=True) is None, "no polite clearing")
    need(search(nb, k, stack=False) is not None, "non-stacked clearing")
    need(search(nb, k + 1, polite=True, stack=False) is not None, "polite clearing with one more lion")
    if k < 5:
        need(search(nb, k - 1) is None, "k - 1 lions are too few")
print("2. k = 2, ..., 5: k lions clear G_k without stacking, never politely; k + 1 polite lions do;",
      "k = 2, 3, 4: k - 1 lions never do")

# 3. the backward argument of PROOF.md, on all pairs (state, polite step), also states that cannot be reached.
# C: the states of the kind T that are not of the kind A.
def kinds(k):
    n, W = k + 3, set(range(5, k + 3))
    full = frozenset(range(n))
    Q = frozenset(W | {0, 1})
    S = {(tuple(sorted(Q)), full - {i}) for i in (2, 3, 4)}
    A = {(tuple(sorted(W | {q, i})), full - {j}) for q in (0, 1) for i, j in permutations((2, 3, 4), 2)}
    B = {(tuple(sorted(W | {i, j})), full - {q}) for q in (0, 1) for i, j in combinations((2, 3, 4), 2)}
    C = {(tuple(sorted([*(Q - {v}), u])), full - {j}) for v in Q for j in (2, 3, 4) for u in (Q - {v}) | {2, 3, 4} - {j}} - A
    return full, S, A, B, C


for k in (2, 3, 4):
    nb = family(k)
    full, S, A, B, C = kinds(k)
    into = {"full": set(), "S": set(), "A": set(), "B": set(), "C": set()}
    n = k + 3
    for p in combinations_with_replacement(range(n), k):
        others = [v for v in range(n) if v not in p]
        for r in range(len(others) + 1):
            for extra in combinations(others, r):
                clean = frozenset(p + extra)
                if clean == full:
                    continue
                for q in {p} | {p[:i] + (w,) + p[i + 1:] for i in range(k) for w in nb[p[i]]}:
                    new = (tuple(sorted(q)), step(nb, clean, p, q))
                    for key, group in (("S", S), ("A", A), ("B", B), ("C", C)):
                        if new in group:
                            into[key].add((p, clean))
                    if new[1] == full:
                        into["full"].add((p, clean))
    need(into["full"] == S, "before the end: only S")
    need(into["S"] <= S | A | C, "before S")
    need(not into["C"], "nothing before C")
    need(into["A"] <= B, "before A")
    need(into["B"] <= A, "before B")
    need(all(c != frozenset(p) for p, c in S | A | B | C), "none of these states is a start")
print("3. k = 2, 3, 4: all clean <- S <- S, A or C; C <- nothing; A <- B; B <- A; no start among them")

# 4. smallest example: all connected graphs with at most five vertices
found = []
for n in range(2, 6):
    pairs = list(combinations(range(n), 2))
    seen, count = set(), 0
    for bits in range(1 << len(pairs)):
        E = frozenset(e for i, e in enumerate(pairs) if bits >> i & 1)
        if E in seen:
            continue
        for s in permutations(range(n)):
            seen.add(frozenset(tuple(sorted((s[a], s[b]))) for a, b in E))
        nb = graph(n, E)
        reach = {0}
        for _ in range(n):
            reach |= {w for v in reach for w in nb[v]}
        if len(reach) < n:
            continue
        count += 1
        a = next(k for k in range(1, n + 1) if search(nb, k, stack=False))
        b = next(k for k in range(1, n + 1) if search(nb, k, polite=True))
        need(a <= b, "Theorem 3.6 of the paper")
        if a < b:
            found.append((n, len(E), a, b))
    print("4." if n == 2 else "  ", "connected graphs with", n, "vertices:", count,
          "| polite needs more lions:", sum(f[0] == n for f in found))
need(found == [(5, 6, 2, 3), (5, 7, 2, 3)], "two graphs with five vertices")

# 5. planted errors
bad = 0
nb = family(2)
bad += search(nb, 3, polite=True) is not None                              # three lions suffice
bad += search(graph(5, [(0, 2), (0, 3), (1, 2), (1, 3), (0, 4)]), 2, polite=True) is not None  # an edge removed
bad += len(step(nb, frozenset({0, 1, 3, 4}), (0, 4), (2, 4))) < 5          # the other lion stays: not all clean
need(bad == 3, "planted errors")
print("5.", bad, "planted errors are caught")
print("ALL TESTS PASS" if not errors else f"{errors} ERRORS")
raise SystemExit(errors > 0)
