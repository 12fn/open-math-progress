"""Theorem 2: run both halves of the proof on small examples, in exact integers."""
import random
from itertools import accumulate, product
from math import log

random.seed(1)

def sizes(G):
    return max(len({a for a, b in G}), len({b for a, b in G}), len({a+b for a, b in G})), len({b-a for a, b in G})

def select(G, t):
    """Lemma 4: triples in Z^2 from the t-th power of G, by two random linear forms."""
    G = list({b-a: (a, b) for a, b in G}.values())           # one pair for each difference
    m0, D0 = sizes(G); m, D = m0**t, D0**t
    H = max(abs(z) for a, b in G for z in (2*a, a+b, 2*b))
    triples = [tuple(zip(*((2*a, a+b, 2*b) for a, b in s))) for s in product(G, repeat=t)]
    roles = [{q[j] for q in triples} for j in range(3)]
    assert len(triples) == D <= m*m and max(map(len, roles)) <= m
    tries = 0
    while True:
        tries += 1
        f = [[random.randrange(8*m) for _ in range(t)] for _ in range(2)]
        image = lambda z: tuple(sum(c*x for c, x in zip(g, z)) for g in f)
        first = [{}, {}, {}]; diff = {}
        for j in range(3):
            for z in roles[j]: first[j].setdefault(image(z)[0], []).append(z)
        im = [tuple(map(image, q)) for q in triples]
        for q in im:
            d = (q[2][0]-q[0][0], q[2][1]-q[0][1]); diff[d] = diff.get(d, 0) + 1
        kept = [q for q in im if all(len(first[j][q[j][0]]) == 1 for j in range(3))
                and diff[q[2][0]-q[0][0], q[2][1]-q[0][1]] == 1]
        if 2*len(kept) >= D: return kept, 8*m*t*H, m, D, tries

def pack(kept, R, k):
    """Lemma 5: the points of the path, and the chosen progressions."""
    B = 4*R+1; S = sum(B**i for i in range(k)); prog = []
    for s in product(kept, repeat=k):
        Q = [(4*j*R*S + sum(B**i*q[j][0] for i, q in enumerate(s)), sum(B**i*q[j][1] for i, q in enumerate(s))) for j in range(3)]
        prog.append([(B*x+y, B*x-y) for x, y in Q])
    pts = sorted({z for q in prog for z in q})
    assert all(a[0] < b[0] and a[1] < b[1] for a, b in zip(pts, pts[1:]))         # one increasing path
    steps = set()
    for z0, z1, z2 in prog:
        d = (z1[0]-z0[0], z1[1]-z0[1])
        assert d == (z2[0]-z1[0], z2[1]-z1[1]) and min(d) > 0
        steps.add(d)
    assert len(steps) == len(kept)**k                                             # all types different
    n = sum(pts[-1]) - sum(pts[0])
    assert n <= 20*B*R*S == 5*B*(B**k-1) < 5*B**(k+1)
    return pts, steps, n

for name, G in (('{0,1,3}, unequal pairs', [(a, b) for a in (0, 1, 3) for b in (0, 1, 3) if a != b]),
                ('(0,0),(1,0),(0,1)', [(0, 0), (1, 0), (0, 1)])):
    print(f'{name}: m, D = {sizes(G)}, log D/log m = {log(sizes(G)[1])/log(sizes(G)[0]):.4f}')
    for t, k in ((1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (4, 1)):
        kept, R, m, D, tries = select(G, t)
        n = pack(kept, R, k)[2]
        print(f'  t={t} k={k}: {len(kept)} of {D} triples kept after {tries} tries, length {n}, {len(kept)**k} types')

# The smallest case as a real word: test its squares on the letters.
kept, R, *_ = select([(0, 0), (1, 0), (0, 1)], 1)
pts, steps, n = pack(kept, R, 1)
w = ''.join('0'*(b[0]-a[0]) + '1'*(b[1]-a[1]) for a, b in zip(pts, pts[1:]))
ones = [0, *accumulate(map(int, w))]; cut = {p: sum(p)-sum(pts[0]) for p in pts}; good = set()
for p in pts:
    for d in steps:
        q = (p[0]+d[0], p[1]+d[1]); r = (q[0]+d[0], q[1]+d[1])
        if q in cut and r in cut:
            i, h, j = cut[p], cut[q], cut[r]
            assert h-i == j-h and ones[h]-ones[i] == ones[j]-ones[h] == d[1]
            good.add(d)
assert good == steps
print(f'as a word: {len(w)} letters, {len(good)} chosen types confirmed on the letters')

# Upper half (Kociumaka, Radoszewski, Rytter, Walen): the pairs of prefix vectors of random words.
for _ in range(2000):
    n, q = random.randint(2, 40), random.randint(1, 5)
    w = [random.randrange(q) for _ in range(n)]
    P = [tuple(w[:i].count(c) for c in range(q)) for i in range(n+1)]
    pairs = [(i, i+2*h) for h in range(1, n//2+1) for i in range(n-2*h+1) if sorted(w[i:i+h]) == sorted(w[i+h:i+2*h])]
    add = lambda x, y, s: tuple(a+s*b for a, b in zip(x, y))
    sums = {add(P[i], P[j], 1) for i, j in pairs}
    assert all(add(P[i], P[j], 1) == add(P[(i+j)//2], P[(i+j)//2], 1) for i, j in pairs)
    assert max(len({P[i] for i, j in pairs}), len({P[j] for i, j in pairs}), len(sums)) <= n-1
    assert len({add(P[j], P[i], -1) for i, j in pairs}) == len({tuple(sorted(w[i:j])) for i, j in pairs})
print('upper half: at most n-1 left ends, right ends and sums, and differences = types, in 2000 random words')
