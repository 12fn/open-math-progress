"""Checks for PROOF.md: random greedy colouring of trees, the first two colour classes.
Everything is exact: integers and fractions. Standard Python, no packages.
Run: python3 check.py [N]   (N = largest order for the list of all trees, 14 if it is left out)
A polynomial in t is kept as the list c with value c[0] + c[1] t/1! + c[2] t^2/2! + ...; so all numbers are integers."""
import sys
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial

N = int(sys.argv[1]) if len(sys.argv) > 1 else 14


# ---------- polynomials ----------
def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b * comb(i + j, i)
    return r


def lin(k0, a, p, b=0, q=()):
    """k0 + a p + b q"""
    r = [a * x for x in p] + [0] * (len(q) - len(p))
    for i, x in enumerate(q):
        r[i] += b * x
    r[0] += k0
    return r


def I(p):
    """integral from 0 to t"""
    return [0] + list(p)


def one(p):
    """integral from 0 to 1"""
    return sum(F(a, factorial(i + 1)) for i, a in enumerate(p))


# ---------- the recursion of Section 2 for one tree, given by lists of neighbours ----------
def classes(adj):
    """For every vertex: probability of colour 1, probability of colour 2."""
    memo = {}

    def density(v, parent):
        if (v, parent) not in memo:
            X = Y = Z = [1]
            for c in adj[v]:
                if c != parent:
                    a, b = density(c, v)
                    X = mul(X, lin(1, -1, I(a)))
                    Y = mul(Y, lin(1, -1, I(b)))
                    Z = mul(Z, lin(1, -1, I(a), -1, I(b)))
            memo[v, parent] = X, lin(0, 1, Y, -1, Z)
        return memo[v, parent]
    return [tuple(map(one, density(v, None))) for v in range(len(adj))]


def two(adj):
    return sum(a + b for a, b in classes(adj))


def by_orders(adj):
    """The same by going through all orders: for every vertex, number of orders in which it gets colour 1, colour 2."""
    n = len(adj)
    cnt = [[0, 0] for _ in range(n)]
    for order in permutations(range(n)):
        col = [0] * n
        for v in order:
            used, c = {col[u] for u in adj[v]}, 1
            while c in used:
                c += 1
            col[v] = c
        for v in range(n):
            if col[v] <= 2:
                cnt[v][col[v] - 1] += 1
    return [tuple(F(x, factorial(n)) for x in c) for c in cnt]


def spider(*legs):
    adj = [[]]
    for leg in legs:
        p = 0
        for _ in range(leg):
            adj.append([p])
            adj[p].append(len(adj) - 1)
            p = len(adj) - 1
    return adj


def path(n):
    return spider(n - 1)


# ---------- all trees: rooted trees are numbered, equal subtrees are computed once ----------
number, sub, size, prods, factors, values = {}, [], [], [], [], []
SCALE = factorial(max(N, 7))


def rid(children):
    c = tuple(sorted(children))
    if c not in number:
        if c:
            old, new = prods[rid(c[:-1])], factors[c[-1]]
            x = tuple(mul(p, q) for p, q in zip(old, new))
        else:
            x = ([1], [1], [1])
        number[c] = len(sub)
        sub.append(c)
        size.append(1 + sum(size[i] for i in c))
        prods.append(x)
        X, Y, Z = x
        A, B = I(X), I(lin(0, 1, Y, -1, Z))
        factors.append((lin(1, -1, A), lin(1, -1, B), lin(1, -1, A, -1, B)))
        p = lin(0, 1, X, 1, lin(0, 1, Y, -1, Z))
        values.append(sum(a * (SCALE // factorial(i + 1)) for i, a in enumerate(p)))
    return number[c]


def forests(total, pool, start=0):
    if total == 0:
        yield ()
        return
    for k in range(start, len(pool)):
        if size[pool[k]] > total:
            break
        for rest in forests(total - size[pool[k]], pool, k):
            yield (pool[k],) + rest


by_size = {1: [rid(())]}


def rooted(n):
    if n not in by_size:
        pool = [i for m in range(1, n) for i in rooted(m)]
        by_size[n] = [rid(c) for c in list(forests(n - 1, pool))]
    return by_size[n]


def trees(n):
    """every tree on n vertices once, rooted at its centroid, or at an end of the middle edge"""
    pool = [i for m in range(1, (n - 1) // 2 + 1) for i in rooted(m)]
    for c in list(forests(n - 1, pool)):
        yield rid(c)
    if n % 2 == 0:
        half = rooted(n // 2)
        for i, a in enumerate(half):
            for b in half[i:]:
                yield rid(sub[a] + (b,))


def total(r):
    """SCALE times the expected number of vertices with colour 1 or 2: every vertex once as the root"""
    s, stack = 0, [(r, ())]
    while stack:
        v, parent = stack.pop()
        around = sub[v] + parent
        s += values[rid(around)]
        for i, c in enumerate(sub[v]):
            stack.append((c, (rid(around[:i] + around[i + 1:]),)))
    return s


def adjacency(r):
    adj = []

    def walk(v, parent):
        k = len(adj)
        adj.append([] if parent is None else [parent])
        if parent is not None:
            adj[parent].append(k)
        for c in sub[v]:
            walk(c, k)
    walk(r, None)
    return adj


def show(adj):
    """names: spider(legs), or the edges"""
    big = [v for v in range(len(adj)) if len(adj[v]) > 2]
    if len(big) == 1:
        legs = []
        for u in adj[big[0]]:
            p, k = big[0], 1
            while len(adj[u]) == 2:
                p, u, k = u, next(w for w in adj[u] if w != p), k + 1
            legs.append(k)
        return "spider " + ",".join(map(str, sorted(legs)))
    if not big:
        return "path"
    return "edges " + " ".join(f"{a}-{b}" for a in range(len(adj)) for b in adj[a] if a < b)


# ---------- 1. recursion against all orders ----------
count = 0
for n in range(1, 8):
    for r in trees(n) if n > 1 else [rid(())]:
        adj = adjacency(r)
        assert classes(adj) == by_orders(adj)
        assert F(total(r), SCALE) == two(adj)
        count += 1
print(f"1. all {count} trees with up to 7 vertices: the recursion agrees with going through all orders, vertex by vertex")

# ---------- 2. the examples ----------
P6, S6 = by_orders(path(6)), by_orders(spider(1, 2, 2))
third = [[int(720 * (1 - a - b)) for a, b in t] for t in (P6, S6)]
assert sum(map(sum, P6)) == F(397, 72) and sum(map(sum, S6)) == F(131, 24)
assert two(path(4)) == F(15, 4) and two(spider(1, 1, 1)) == 4
print("2. orders of 720 in which a vertex gets colour 3 or more: path of 6", third[0], "sum", sum(third[0]),
      "| spider 1,2,2 (centre, leg 1, legs 2)", third[1], "sum", sum(third[1]))
assert two(spider(2, 2, 2)) - two(path(7)) == F(-5, 168)


# ---------- 3. the family of Section 4 ----------
def R(n):
    return n**4 + 2 * n**3 - 5 * n**2 - 22 * n + 56


def step(n):
    return F((-1)**n * (R(n) - 2 * (n * n - 5 * n + 8) * 2**n), 8 * factorial(n))


D, prev = {}, F(0)
assert two(spider(1, 2, 1)) == two(path(5)) == F(14, 3)
for n in range(6, 31):
    D[n] = prev = prev + step(n)
for n in D:
    assert D[n] == two(spider(1, 2, n - 4)) - two(path(n))
print("3. difference spider 1,2,n-4 minus path, formula = recursion for n = 6, ..., 30:",
      ", ".join(f"{n}: {D[n]}" for n in range(6, 11)), "... 30:", f"{float(D[30]):.12f}")
assert D[7] > 0 and all(D[n] < 0 for n in D if n != 7)


# the pieces of the step in Section 4, as whole numbers times (-1)^n / n!
def pieces(n):
    n1, C = n * (n - 1), comb
    s = {k: sum(C(k, i) for i in range(2, n - 4)) for k in (n - 3, n - 2, n - 1)}
    assert s[n - 3] == 2**(n - 3) - 2 * (n - 2)
    assert s[n - 2] == 2**(n - 2) - 2 * (n - 1) - C(n - 2, 2)
    assert s[n - 1] == 2**(n - 1) - 2 * n - C(n - 1, 2) - C(n - 1, 3)
    a = 2 * s[n - 3] * n1 - 4 * s[n - 2] * n + 4 * s[n - 1]
    b = (n - 3) * n1 - 2 * (n - 2) * n + 2 * (n - 1)
    c = -3 * C(n - 1, 4)
    d = 2 * (n - 3) * n1 - 4 * C(n - 2, 2) * n + 3 * C(n - 1, 3)
    e = -(n - 2) * n
    f = (n - 1) - (n - 2) * n + 2 * C(n - 1, 2) + (n - 3) * n1 - 2 * C(n - 2, 2) * n + 2 * C(n - 1, 3)
    return a, b, c, d, e, f


for n in range(6, 61):
    a, b, c, d, e, f = pieces(n)
    assert F((-1)**n * -(a + b + c + d + e - f), factorial(n)) == step(n)
print("   the six pieces of the step add up to the formula for n = 6, ..., 60")

# signs for all n: the rest after n = 10 is small
bound = F(11**2 * 2**11, 4 * factorial(11)) / (1 - F(1, 5))
assert F(12, 11)**2 * F(2, 12) < F(1, 5) and bound < F(1, 500) < F(1, 100) < -D[10]
assert all(abs(step(k)) <= F(k * k * 2**k, 4 * factorial(k)) for k in range(11, 61))


# the limit -367/120 + 81/(8e) - 5/e^2, with rational bounds for 1/e and 1/e^2
def expo(x, k=40):
    return sum(F(x**i, factorial(i)) for i in range(k))


L = F(-367, 120) + F(81, 8) * expo(-1) - 5 * expo(-2)
assert abs(L - D[30]) < F(1, 10**20)
print(f"   negative for n = 6 and all n >= 8; the limit is -367/120 + 81/(8e) - 5/e^2 = {float(L):.12f}")

# ---------- 4. all trees ----------
print("4. all trees: order, number of trees, value of the path, smallest value, difference, trees below the path, best tree")
p = rid(())
for n in range(2, N + 1):
    p = rid((p,))
    vals = [(total(r), r) for r in trees(n)]
    P, m = total(p), min(vals)[0]
    best = [r for v, r in vals if v == m]
    assert len(vals) == [0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867][n]
    print(f"   {n} {len(vals)} {F(P, SCALE)} {F(m, SCALE)} {float(F(m - P, SCALE)):.6f} {sum(v < P for v, _ in vals)} "
          + " and ".join(sorted(show(adjacency(r)) for r in best)), flush=True)

# two families: a leaf at every vertex of a path (comb), and a path with legs 2, 2 at both ends
def tree(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj


def comb_tree(n):
    m = n // 2
    return tree(n, [(i, i + 1) for i in range(m - 1)] + [(i, i + m) for i in range(m)])


def forked(n):
    k = n - 8
    return tree(n, [(i, i + 1) for i in range(k - 1)] + [(0, k), (k, k + 1), (0, k + 2), (k + 2, k + 3)]
                + [(k - 1, k + 4), (k + 4, k + 5), (k - 1, k + 6), (k + 6, k + 7)])


for n in (6, 10, 12, 14, 16):
    if n <= N:
        assert two(comb_tree(n)) == F(min(total(r) for r in trees(n)), SCALE)
print("   the comb has the smallest value for 6, 10, 12, 14 vertices; minus the path, comb and path forked at both ends:")
print("   " + ", ".join(f"{n}: {float(two(comb_tree(n)) - two(path(n))):.6f} {float(two(forked(n)) - two(path(n))):.6f}"
                      for n in (12, 16, 18, 26, 28)))

# ---------- 5. planted errors ----------
caught = 0
caught += two(spider(1, 2, 3)) > two(path(7))                       # "for all n >= 6" would be false
caught += two(spider(1, 1, 3)) > two(path(6))                       # another spider does not work
wrong = [(1 - a, 1 - b) for a, b in P6]
caught += wrong != classes(path(6))
caught += D[8] != D[7] + step(9)
caught += F(397, 72) != two(spider(1, 2, 2))
caught += sum(a for a, b in S6) > sum(a for a, b in P6)             # for the first class alone the path is smaller
assert caught == 6
print("5. 6 planted errors are caught")
print("ALL TESTS PASS")
