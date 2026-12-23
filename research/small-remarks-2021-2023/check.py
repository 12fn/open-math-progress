"""Checks for the page of small remarks. Standard library only, exact arithmetic (integers and fractions)."""
import itertools
import random
import sys
from collections import defaultdict
from fractions import Fraction as Q


def need(ok, words):
    if not ok:
        print("ERROR:", words)
        sys.exit(1)


# ============================================================ Remark 1: bets on edge directions
def orientations(points, edges):
    """All ways to direct the edges without a directed cycle and without a new collider: the DAGs of the class of
    a graph that has undirected edges only (a -> c <- b with a, b not joined is a collider)."""
    joined = {frozenset(e) for e in edges}
    out = []
    for choice in itertools.product((0, 1), repeat=len(edges)):
        arrows = {e if c else e[::-1] for e, c in zip(edges, choice)}
        if any(a[1] == b[1] and a[0] < b[0] and frozenset((a[0], b[0])) not in joined for a in arrows for b in arrows):
            continue
        left, rest = set(points), set(arrows)
        while left:
            top = {p for p in left if not any(b == p for a, b in rest)}
            if not top:
                break
            left -= top
            rest = {a for a in rest if a[0] in left}
        if not left:
            out.append(arrows)
    return out


def book(pairs, dags, belief, tries=20000):
    """Bets (pair, R, L) as in the proof, or None. The nearest point of the hull is approached with floating point
    numbers, then the direction w is rounded to a fraction and everything is tested exactly by the caller."""
    U = [[int(p in d) for p in pairs] for d in dags]
    q = [float(belief[p]) for p in pairs]
    z = [float(x) for x in U[0]]
    for k in range(tries):
        w = [a - b for a, b in zip(q, z)]
        size = sum(a * a for a in w)
        if size < 1e-12:
            return None
        far = max(U, key=lambda u: sum(a * b for a, b in zip(w, u)))
        if sum(a * (b - c) for a, b, c in zip(w, far, q)) < -1e-9:
            w = [Q(a).limit_denominator(10 ** 6) for a in w]
            if max(sum(a * b for a, b in zip(w, u)) for u in U) < sum(a * belief[p] for a, p in zip(w, pairs)):
                return [(p, a * (1 - belief[p]), -a * belief[p]) for a, p in zip(w, pairs) if a]
        step = [b - a for a, b in zip(z, far)]
        t = min(1, sum(a * b for a, b in zip(w, step)) / sum(a * a for a in step)) if any(step) else 0
        z = [a + t * b for a, b in zip(z, step)]
    return None


def pays(bets, dag):
    return sum(R if p in dag else L for p, R, L in bets)


def expected(bets, belief):
    return sum(belief[p] * R + (1 - belief[p]) * L for p, R, L in bets)


# the example by hand
path = orientations("ABC", [("A", "B"), ("B", "C")])
need(len(path) == 3 and {("A", "B"), ("C", "B")} not in path, "path A - B - C: three DAGs")
belief = {("A", "B"): Q(9, 10), ("B", "C"): Q(2, 10)}
bets = [(("A", "B"), 1, -9), (("B", "C"), -8, 2)]
need(expected(bets, belief) == 0 and sorted(pays(bets, d) for d in path) == [-17, -7, -7], "example by hand")
print("1. Example by hand: expected value 0, results -7, -7, -17")

random.seed(20261223)
GRAPHS = {"edge": ("AB", [("A", "B")]), "path of 3": ("ABC", [("A", "B"), ("B", "C")]),
          "triangle": ("ABC", [("A", "B"), ("B", "C"), ("A", "C")]),
          "path of 4": ("ABCD", [("A", "B"), ("B", "C"), ("C", "D")]),
          "star": ("ABCD", [("A", "B"), ("A", "C"), ("A", "D")]),
          "two triangles": ("ABCD", [("A", "B"), ("B", "C"), ("A", "C"), ("B", "D"), ("C", "D")]),
          "complete, 4 points": ("ABCD", list(itertools.combinations("ABCD", 2)))}
SIZES = {"edge": 2, "path of 3": 3, "triangle": 6, "path of 4": 4, "star": 4, "two triangles": 12 - 2,
         "complete, 4 points": 24}
for name, (points, edges) in GRAPHS.items():
    dags = orientations(points, edges)
    need(len(dags) == SIZES[name], name + ": number of DAGs")
    pairs = edges + [e[::-1] for e in edges]
    booked = 0
    for k in range(60):
        # beliefs on ordered pairs; in half of the cases P(B, A) = 1 - P(A, B)
        belief = {e: Q(random.randint(0, 20), 20) for e in edges}
        belief.update({e[::-1]: 1 - belief[e] if k % 2 else Q(random.randint(0, 20), 20) for e in edges})
        bets = book(pairs, dags, belief)
        if bets:
            booked += 1
            need(expected(bets, belief) == 0 and all(pays(bets, d) < 0 for d in dags), name + ": Dutch book")
            loss = min(-pays(bets, d) for d in dags)
            eps = loss / (2 * len(bets))
            more = [(p, R + eps, L + eps) for p, R, L in bets]
            need(expected(more, belief) > 0 and all(pays(more, d) < 0 for d in dags), name + ": positive value")
        else:
            need(all(belief[e] + belief[e[::-1]] == 1 for e in edges), name + ": not booked, but P(A,B) + P(B,A) != 1")
        # beliefs that come from a distribution: no book, and some DAG does not lose
        mass = [random.randint(0, 5) for _ in dags]
        mass[0] += 1
        good = {p: Q(sum(m for m, d in zip(mass, dags) if p in d), sum(mass)) for p in pairs}
        if k < 5:
            need(book(pairs, dags, good, 300) is None, name + ": a book against consistent beliefs")
        any_bets = [(p, random.randint(-9, 9), random.randint(-9, 9)) for p in random.choices(pairs, k=4)]
        mean = Q(sum(m * pays(any_bets, d) for m, d in zip(mass, dags)), sum(mass))
        need(mean == expected(any_bets, good) and max(pays(any_bets, d) for d in dags) >= mean, name + ": mean")
    print(f"   {name}: {len(dags)} DAGs, 60 random beliefs, {booked} booked, all books tested exactly")


# ============================================================ Remark 2: twisted Klein bottle grids
def grid(m, n, p):
    """The list of edges with repetitions. Point (i, j): row i mod m, column j = 0 .. n-1.
    The column n is glued: D_r = B_(p+1-r)."""
    out = defaultdict(int)
    for j in range(n):
        for i in range(m):
            out[frozenset([(i, j), ((i + 1) % m, j)])] += 1
            out[frozenset([(i, j), (i, j + 1) if j + 1 < n else ((p + 1 - i) % m, 0)])] += 1
    return out


for m in range(3, 11):
    for n in range(1, 7):
        for p in range(m):
            G = grid(m, n, p)
            for s in range(m):
                moved = defaultdict(int)
                for e, k in G.items():
                    moved[frozenset(((i + s) % m, j) for i, j in e)] += k
                need(moved == grid(m, n, (p + 2 * s) % m), f"turning by {s}: m={m}, n={n}, p={p}")
    reached = {frozenset((p + 2 * s) % m for s in range(m)) for p in range(m)}
    need(len(reached) == (1 if m % 2 else 2), "twists that are reached")
print("2. Turning the cylinder by s rows changes the twist p into p + 2s: tested for 3 <= m <= 10, 1 <= n <= 6")


def two_factors(m, N):
    """Numbers of 2-factors for n = 1 .. N and p = 0 .. m-1. A state says which rows have a horizontal edge."""
    S = list(itertools.product((0, 1), repeat=m))
    step = defaultdict(int)
    for v in S:                                     # v[i]: the edge between the rows i and i+1 of one column
        need_h = [2 - v[i] - v[i - 1] for i in range(m)]
        for a in itertools.product(*[(0, 1) if h == 1 else (h // 2,) for h in need_h]):
            step[a, tuple(h - x for h, x in zip(need_h, a))] += 1
    after = defaultdict(list)
    for (a, b), k in step.items():
        after[a].append((b, k))
    table = [[0] * N for _ in range(m)]
    for a in S:                                     # a enters the first column
        now = {a: 1}
        for n in range(N):
            new = defaultdict(int)
            for b, x in now.items():
                for c, k in after[b]:
                    new[c] += x * k
            now = new
            for p in range(m):                      # row r of the last column is row p + 1 - r of the first
                table[p][n] += now.get(tuple(a[(p + 1 - r) % m] for r in range(m)), 0)
    return table


def by_hand(m, n, p):
    """The same number by trying all sets of edges."""
    E = [tuple(e) if len(e) == 2 else tuple(e) * 2 for e, k in grid(m, n, p).items() for _ in range(k)]
    count = 0
    for bits in range(1 << len(E)):
        if bin(bits).count("1") != m * n:
            continue
        deg = defaultdict(int)
        for k, (a, b) in enumerate(E):
            if bits >> k & 1:
                deg[a] += 1
                deg[b] += 1
        count += len(deg) == m * n and set(deg.values()) == {2}
    return count


for m, n in ((3, 1), (3, 2), (4, 1), (4, 2)):
    t = two_factors(m, n)
    need(all(t[p][n - 1] == by_hand(m, n, p) for p in range(m)), "the two ways to count differ")
t4 = two_factors(4, 8)
need(t4[1] == [6, 102, 258, 2934, 10506, 98334, 426642, 3500454], "m = 4, p = 1: the eight values of the paper")
print("   m = 4, p = 1: the eight values printed in the paper come out again")
for m in range(3, 9):
    t = two_factors(m, 5)
    need(all(t[p] == t[p % 2 if m % 2 == 0 else 0] for p in range(m)), "Conjecture 1")
    need(m % 2 or all(x != y for x, y in zip(t[0], t[1])), "even and odd twists give the same number")
    print(f"   m = {m}, n = 1..5:", f"every p: {t[0]}" if m % 2 else f"p even: {t[0]}, p odd: {t[1]}")
print("ALL CHECKS PASS")
