"""The table of all trees with at most 14 vertices, read from data/optima.tsv.

Checks the list of trees, every stored pair, the construction of the paper on every tree,
and the entries that follow from earlier work. For upper bounds see exact.cpp and optima2.py."""
from collections import Counter
from runpy import run_path

check = run_path('verify.py')
build = run_path('construct.py')
known = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159]    # unlabelled trees, OEIS A000055


def code(g, v, p):
    return '('+''.join(sorted(code(g, w, v) for w in g[v] if w != p))+')'


def canonical(g):
    """Code from the one or two central vertices. Another choice than in exact.cpp, which tries all roots."""
    far = [max(check['distances'](g, v)) for v in range(len(g))]
    return min(code(g, v, -1) for v in range(len(g)) if far[v] == min(far))


trees, best, codes, earlier = Counter(), {}, set(), 0
short = Counter()
for line in open('data/optima.tsv').read().splitlines()[1:]:
    n, _, P, h, A, B = line.split('\t')
    n, h = int(n), int(h)
    p = [-1]+([int(y) for y in P.split(',')] if P else [])
    g = [[] for _ in range(n)]
    for i in range(1, n):
        g[i].append(p[i])
        g[p[i]].append(i)
    codes.add(canonical(g))
    trees[n] += 1
    best.setdefault(n, Counter())[h] += 1
    pair = [[i for i in range(n) if int(mask) >> i & 1] for mask in (A, B)]
    assert check['profiles'](g, pair, False)[0] == h
    rooted, halves, _ = build['solve'](p)
    k = max(check['profiles'](g, rooted, True)[0], check['profiles'](g, halves, False)[0])
    assert k <= h
    short[h-k] += 1
    # Entries known before: paths, stars, and a path of m >= 3 vertices with t >= 2 more leaves at one end.
    deg = sorted(map(len, g))
    branch = [v for v in range(n) if len(g[v]) > 2]
    if n >= 2 and not branch:
        assert h == n//2
        earlier += 1
    elif n >= 4 and deg[-1] == n-1:
        assert h == (n-1)//2
        earlier += 1
    elif len(branch) == 1:
        v = branch[0]
        t = sum(len(g[w]) == 1 for w in g[v])
        if t == len(g[v])-1:
            m = n-t
            k = max((m+1)//2, (t+1)//2)
            if k >= 3:
                assert h == k
                earlier += 1
assert [trees[n] for n in range(1, 15)] == known and len(codes) == sum(known)
print('n   trees  minimum  trees by value of h')
for n in range(1, 15):
    print(f'{n:<3d} {trees[n]:5d}  {min(best[n]):4d}     ', ', '.join(f'{h}: {c}' for h, c in sorted(best[n].items())))
print(len(codes), 'pairwise non-isomorphic trees, as many as there are; every stored pair is correct')
print('optimum minus size found by the construction from vertex 0:', dict(sorted(short.items())))
print(earlier, 'entries follow from earlier work (13 paths, 11 stars, 49 others)')
