"""Independent tests for signed.py. Run with Python 3 and no arguments."""

from collections import Counter, defaultdict, deque
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path
from time import perf_counter

import signed

BASE = Path("base/certificates")
JOINT = Path("certificates/joint64.tsv")


def equal(actual, expected, label):
    if actual != expected:
        raise ValueError(f"mismatch at {label}")


def literal(limit):
    """Enumerate rooted words. Each edge is represented by its sorted ends."""
    for n in range(1, limit+1):
        hist = Counter()
        small = n <= 6
        matchings = set()
        for order in permutations(range(1, n)):
            for bits in product((0, 1), repeat=n-1):
                enter = [0] + [2*i + b for i, b in zip(order, bits)]
                mate = [0] * (2*n)
                for i, v in enumerate(enter):
                    u = enter[i-1] ^ 1
                    mate[u], mate[v] = v, u
                if small:
                    matching = tuple((u,v) for u,v in enumerate(mate) if u < v)
                    if matching in matchings:
                        raise ValueError("duplicate rooted word")
                    matchings.add(matching)
                lengths = []
                for start in range(2*n):
                    v, length = start, 0
                    while mate[v] >= 0:
                        w = mate[v]
                        mate[v] = mate[w] = -1
                        length += 1
                        v = (w + (1 if w % 2 else -1)) % (2*n)
                    if length:
                        lengths.append(length)
                hist[marks(lengths)] += 1
        _, row3, row4, observed = next(signed.series(n, joint=True))
        equal(observed, dict(hist), ("rooted words", n))
        if small:
            for k, row in [(3, row3), (4, row4)]:
                distances = bfs(n, k)
                counts = Counter(distances[g] for g in matchings)
                equal(dict(counts), {i:x for i,x in enumerate(row) if x}, ("BFS", n, k))
        print(f"PASS n={n} literal {hist.total()} words" + (" + both BFS" if small else ""))


def all_matchings(vertices):
    if not vertices:
        yield ()
        return
    for i in range(1, len(vertices)):
        for rest in all_matchings(vertices[1:i] + vertices[i+1:]):
            yield ((vertices[0], vertices[i]),) + rest


def bfs(n, k):
    """Allow every perfect matching. A move retains at least n-k edges."""
    keep = max(0, n-k)
    buckets = defaultdict(list)
    for matching in all_matchings(tuple(range(2*n))):
        for sub in combinations(matching, keep):
            buckets[sub].append(matching)
    start = ((0, 2*n-1),) + tuple((i,i+1) for i in range(1, 2*n-1, 2))
    distances = {start: 0}
    queue = deque([start])
    while queue:
        g = queue.popleft()
        for sub in combinations(g, keep):
            # The first encounter of a bucket has smallest possible distance.
            for nxt in buckets.pop(sub, ()):
                if nxt not in distances:
                    distances[nxt] = distances[g] + 1
                    queue.append(nxt)
    equal(len(distances), prod(range(1, 2*n, 2)), ("reachability", n, k))
    return distances


def marks(p):
    return (sum(j%2 for j in p), sum(j%3 == 1 for j in p), sum(j%3 == 2 for j in p))


def direct_step(e, old):
    """The unsummed quotient formula, without prefix optimization."""
    h = [1, 1, -2]
    v = 0
    for i, a in enumerate(e):
        if a:
            key = list(e)
            key[i] -= 1
            v += ((2//h[i])*a*(a-1) + h[i]*a) * old[tuple(key)]
        for k in range(i+1, 3):
            coeff = 2*(h[k]*a - h[i]*e[k])
            for r in range(a):
                key = list(e)
                key[i] -= 1 + r
                key[k] += r
                v += coeff * old[tuple(key)]
    return v


def cycle_count(p, weights):
    """Expand the product of the R_j directly, testing the single-type formula."""
    poly = {(0, 0): 1}  # z degree follows from homogeneity
    for j in p:
        nxt = defaultdict(int)
        for (a,b), x in poly.items():
            nxt[a+j,b] += x
            nxt[a,b+j] += x
            nxt[a,b] -= 2*x
        poly = nxt
    n = sum(p)
    z = prod(j**m * factorial(m) for j,m in Counter(p).items())
    denom = factorial(n-1) * (1 << len(p)) * z
    num = sum(v * weights[a,b,n-a-b] for (a,b),v in poly.items())
    q, rem = divmod(num, denom)
    equal(rem, 0, ("single type remainder", p))
    return q


def read_rows(k):
    path = BASE / ("A264615.txt" if k == 3 else "A264617.txt")
    rows = [None]
    for n, line in enumerate(path.read_text().splitlines(), 1):
        index, *row = map(int, line.split())
        equal(index, n, ("size", path))
        equal(len(row), 1 + (n//2 if k == 3 else (n+1)//3), ("width", n, k))
        rows.append(row)
    equal(len(rows), 65, path)
    return rows


def check():
    literal(8)
    r3, r4 = read_rows(3), read_rows(4)
    sizes = 64
    types = defaultdict(dict)
    with (BASE / "cycles.tsv").open() as f:
        next(f)
        for line in f:
            size, seq, _, value = line.split()
            n, p = int(size), tuple(map(int, seq.split(",")))
            if not (1 <= n <= 30 and sum(p) == n and p not in types[n]):
                raise ValueError((n,p))
            types[n][p] = int(value)
    equal(sum(map(len,types.values())), 28628, "cycle file")
    hist = defaultdict(Counter)
    for n, weights in enumerate(signed.moments(sizes), 1):
        if n > 1:
            for e in weights:
                equal(weights[e], direct_step(e, prev), ("moment", n, e))
        if n <= 30:
            for p, x in types[n].items():
                equal(cycle_count(p, weights), x, ("cycle type", n,p))
                hist[n][marks(p)] += x
        prev = weights
    print("PASS direct monomial formula through 64, all 28628 signed type counts through 30")
    for n, a, b, joint in signed.series(30, joint=True, all_sizes=True):
        equal((a,b), (r3[n],r4[n]), ("trivariate projections", n))
        equal(joint, dict(hist[n]), ("joint marks", n))
    print("PASS complete joint marks and projections through 30")
    for n, a, b, _ in signed.series(sizes, all_sizes=True):
        equal((a,b), (r3[n],r4[n]), ("direct projections", n))
    entries = sum(len(t) for rows in (r3,r4) for t in rows[1:])
    print(f"PASS both univariate algorithms through 64, all {entries} signed distance cells")
    n, a, b, joint = next(signed.series(sizes, joint=True))
    equal((a,b), (r3[n],r4[n]), ("trivariate projections", n))
    expected = "odd\tr1\tr2\tcount\n" + "".join(
        f"{o}\t{r}\t{s}\t{joint[o,r,s]}\n" for o,r,s in sorted(joint))
    equal(JOINT.read_text(), expected, JOINT)
    print(f"PASS joint certificate n={n}, {len(joint)} nonzero entries and both projections")


if __name__ == "__main__":
    start = perf_counter()
    check()
    print(f"Elapsed {perf_counter()-start:.2f}s")
