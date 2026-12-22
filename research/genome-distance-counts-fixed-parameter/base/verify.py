"""Independent finite checks and exact replay of the stored rows.

Use python3 -B verify.py from the project directory. No third-party modules.
"""
import argparse
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path
from time import monotonic

import distances as fast

DATA = Path("certificates/rows.tsv")


def equal(x, y, label):
    if x != y:
        raise ValueError(f"mismatch at {label}")


def pairings(v):
    if not v:
        yield ()
        return
    for i in range(1, len(v)):
        edge = v[0], v[i]
        for rest in pairings(v[1:i] + v[i+1:]):
            yield (edge,) + rest


def components(g, offset):
    """Lengths against I (offset 0) or the fixed circle B (offset 1)."""
    two_n = 2*len(g)
    mate = [-1] * two_n
    for u, v in g:
        mate[u], mate[v] = v, u
    parts = []
    for v in range(two_n):
        size = 0
        while mate[v] != -1:
            u = mate[v]
            mate[v] = mate[u] = -1
            size += 1
            v = (((u-offset) ^ 1) + offset) % two_n
        if size:
            parts.append(size)
    return tuple(sorted(parts))


def bfs(n, k, gs):
    """All moves join members of a clique defined by n-k preserved edges."""
    keep = max(n-k, 0)
    cliques = defaultdict(list)
    for i, g in enumerate(gs):
        for fixed in combinations(g, keep):
            cliques[fixed].append(i)
    ref = ((0,2*n-1),) + tuple((i,i+1) for i in range(1, 2*n-1, 2))
    root = gs.index(ref)
    dist = [-1] * len(gs)
    dist[root] = 0
    todo = deque([root])
    while todo:
        i = todo.popleft()
        for fixed in combinations(gs[i], keep):
            # The first dequeued member minimizes distance within its clique.
            for j in cliques.pop(fixed, ()):
                if dist[j] == -1:
                    dist[j] = dist[i] + 1
                    todo.append(j)
    equal(min(dist), 0, ("reachability", n, k))
    return dist


def graph_check(n, types):
    gs = list(pairings(tuple(range(2*n))))
    equal(len(gs), prod(range(1, 2*n, 2)), "pairing count")
    equal(len(set(gs)), len(gs), "unique pairings")
    meta = [(len(components(g,0)), components(g,1)) for g in gs]
    literal = Counter((p,h) for h,p in meta)
    equal(literal, types, ("joint literal types", n))
    for k in range(2, n+2):
        dist = bfs(n, k, gs)
        out = [[0]*n for _ in range(n)]
        q = k-1
        pack = fast.packing(n,q) if q > 1 else None
        predicted = {}
        for h,p in meta:
            if p not in predicted:
                b = residue(p,q)
                predicted[p] = fast.distance(n,q,b[1:] if q > 1 else b,pack)
        for (h,p),d in zip(meta, dist):
            equal(d, predicted[p], ("BFS by cycle type",n,k,h,p))
            out[h-1][d] += 1
        equal(fast.rows(n,k), out, ("BFS table",n,k))
    print(f"PASS n={n}, {len(gs)} matchings, types and BFS k=2..{n+1}", flush=True)


def insert(old, m):
    """Append a gene using the full cycle insertion recurrence (proof §6)."""
    numerator = Counter()
    for (p,h), count in old.items():
        for i, a in enumerate(p):
            other = p[:i] + p[i+1:]
            grown = tuple(sorted(other + (a+1,)))
            numerator[grown,h+1] += count*a
            numerator[grown,h] += count*a*a
            for j in range(1, a+1):
                split = tuple(sorted(other + (j,a+1-j)))
                numerator[split,h] += count*a
            for r, b in enumerate(other):
                joined = tuple(sorted(other[:r] + other[r+1:] + (a+b+1,)))
                numerator[joined,h] += 2*a*b*count
    for key,x in numerator.items():
        numerator[key], rem = divmod(x,m)
        equal(rem, 0, ("insertion division", m, key))
    equal(sum(numerator.values()), prod(range(1, 2*m+2, 2)), ("insertion mass",m))
    return numerator


def residue(p, q):
    b = [0] * q
    for a in p:
        b[a%q] += 1
    return tuple(b)


def brute_scores(q):
    """Independent unpruned packing. Use actual lengths, no short group lemma."""
    @lru_cache(None)
    def score(p):
        if not p:
            return 0
        first, *rest = p
        # Either omit first or join it with any submultiset of the others.
        best = score(tuple(rest))
        freq = Counter(rest)
        for sub in product(*(range(m+1) for m in freq.values())):
            if (first - 1 + sum(a*i for a,i in zip(freq, sub))) % q:
                continue
            unused = tuple(a for (a,m),i in zip(freq.items(), sub) for _ in range(m-i))
            best = max(best, 1 + score(unused))
        return best
    return score


def compare(n, k, types, weights, full, rows):
    q = k-1
    scorer = brute_scores(q)
    hist = defaultdict(lambda: [0]*n)
    oracle = [[0]*n for _ in range(n)]
    for (p,h), x in types.items():
        hist[residue(p,q)][h-1] += x
        d = -((scorer(p)-n)//q)
        oracle[h-1][d] += x
    if full:
        got = fast.inventory(n,q,weights=weights)
        equal(got, {b:tuple(x) for b,x in hist.items()}, ("full inventory",n,k))
    equal(rows, oracle, ("independent insertion and packing",n,k))
    scorer.cache_clear()


def base_rows(k):
    name = {3:"A264615", 4:"A264617"}[k]
    records = {}
    for line in Path("base/base/certificates",name+".txt").read_text().splitlines():
        n,*row = map(int, line.split())
        records[n] = row + [0]*(n-len(row))
    equal(sorted(records), list(range(1,65)), name)
    return records


def check_base():
    base3, base4 = base_rows(3), base_rows(4)
    # In the h=1 column of (9), no closing ever contributes. Its prefix
    # implementation is checked against the precomputed rows at selected sizes.
    for n in [1,2,3,4,7,8,10,12,16,20,24,30,40,48,64]:
        w = fast.moments(n)
        for k, expected in [(3,base3[n]),(4,base4[n])]:
            equal(fast.rows(n,k,weights=w)[0], expected, ("base",n,k))
        print(f"PASS h=1 regression n={n}, k=3,4", flush=True)


def selected(n):
    if n in (8,12,16,20):
        return range(2,n+2)
    return {32:(2,3,4,5,6), 64:(2,3,4)}.get(n, ())


def certificates():
    yield "n\tk\th\tcounts_for_d_0_through_n_minus_1\n"
    for n in (8,12,16,20,32,64):
        w = fast.moments(n)
        for k in selected(n):
            rows = fast.rows(n,k,weights=w)
            for h, row in enumerate(rows, 1):
                yield "\t".join(map(str, (n,k,h,*row))) + "\n"


def check_certificates():
    expected = "".join(certificates())
    equal(DATA.read_text(), expected, DATA)
    print(f"PASS exact replay of {expected.count(chr(10))-1} rows in {DATA}", flush=True)


def check():
    types = Counter({((1,),1):1})
    for n in range(1,21):
        if n > 1:
            types = insert(types, n-1)
        if n <= 7:
            graph_check(n, types)
        weights = fast.moments(n)
        for k in range(2,n+2):
            rows = fast.rows(n,k,weights=weights)
            compare(n, k, types, weights, n <= 12 or k <= 6 or n == 20, rows)
        equal(fast.rows(n, 10**20), fast.rows(n, max(2,n)), ("large k",n))
        print(f"PASS n={n} insertion, packing and joint rows k=2..{n+1}", flush=True)
    check_base()
    check_certificates()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="write TSV to stdout")
    parser.add_argument("--replay", action="store_true", help="only replay stored TSV")
    args = parser.parse_args()
    begin = monotonic()
    if args.emit:
        for line in certificates():
            print(line,end="")
    else:
        if args.replay:
            check_certificates()
        else:
            check()
        print(f"Elapsed {monotonic()-begin:.2f}s")
