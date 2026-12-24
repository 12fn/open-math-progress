"""The hypothesis of Theorem 1. Local pooling: every non-empty set B has weights >= 0 with sum 1 on every maximal independent set of G[B].
Exact, by listing all sets B and all maximal independent sets."""
import itertools


def neighbours(n, edges):
    near = [1 << x for x in range(n)]
    for a, b in edges:
        near[a] |= 1 << b
        near[b] |= 1 << a
    return near


def maximal_independent(near, b):
    sites, out = [x for x in range(len(near)) if b >> x & 1], []
    for k in range(1, len(sites) + 1):
        for chosen in itertools.combinations(sites, k):
            s = sum(1 << x for x in chosen)
            cover = 0
            for x in chosen:
                cover |= near[x]
            if all(near[x] & s == 1 << x for x in chosen) and b & ~cover == 0:
                out.append(s)
    return out


def clique(near, s):
    return all(s & ~near[x] == 0 for x in range(len(near)) if s >> x & 1)


def simplicial(near, b):
    "Closed neighbourhood in B of a simplicial vertex of G[B], or 0"
    for x in range(len(near)):
        if b >> x & 1 and clique(near, near[x] & b):
            return near[x] & b
    return 0


# every graph on five labelled sites: if every B has a simplicial vertex (chordal graph), its neighbourhood meets every maximal independent set once
n, pairs = 5, list(itertools.combinations(range(5), 2))
chordal = 0
for bits in range(1 << len(pairs)):
    near = neighbours(n, [e for i, e in enumerate(pairs) if bits >> i & 1])
    cliques = {b: simplicial(near, b) for b in range(1, 1 << n)}
    if all(cliques.values()):
        chordal += 1
        for b, k in cliques.items():
            assert all(bin(s & k).count("1") == 1 for s in maximal_independent(near, b))
assert chordal == 822    # the number of labelled chordal graphs on five vertices, OEIS A058862
print(f"{chordal} chordal graphs on five labelled sites: the simplicial weights work for every B")

# cycles: by symmetry equal weights are enough for B = all sites, so the condition is that all sizes agree. Smaller B are paths.
good = []
for n in range(3, 15):
    near = neighbours(n, [(i, (i + 1) % n) for i in range(n)])
    sizes = sorted({bin(s).count("1") for s in maximal_independent(near, (1 << n) - 1)})
    if len(sizes) == 1:
        good.append(n)
    print(f"cycle {n}: sizes of maximal independent sets {sizes}")
assert good == [3, 4, 5, 7]
print("pooling: ok")
