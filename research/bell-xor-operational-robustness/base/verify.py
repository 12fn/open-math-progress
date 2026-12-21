"""Offline exact verifier for the two self-testing classifications."""
import os
import sys
from itertools import combinations
import hilbert
from math import prod
from fractions import Fraction as Q

sys.path.insert(0, 'base')
import check as base
from values import pairs, other

if not __debug__:
    raise RuntimeError("assertions required")

SLOTS = range(5)
TRIPLES = {14, 2177, 4110}
SYMMETRIC = {1, 59520, 1102} | TRIPLES
GRAM = {23, 300, 6014}


def verify_base():
    os.chdir('base')
    try:
        table = base.read('table.json')
        grams = base.read('grams.json')
        maps = base.maps()
        base.verify(table, grams, maps, verbose=False)
        for n in GRAM:
            G = grams[str(n)][1]
            assert [base.psd(G[i:i+8]) for i in (0, 8)] == [7, 7]
        rows = {int(n): L for _, _, fam in table for n, L in fam.items()}
        return rows, maps
    finally:
        os.chdir('..')


def form(n, v, mask=0):
    # Rotate each indicated vector by pi/2. Works also for unnormalized v.
    w = [(-s, c) if mask >> i & 1 else (c, s) for i,(c,s) in enumerate(v)]
    return sum(base.c(n, x) * prod(w[i][x >> i & 1] for i in SLOTS)
               for x in base.E)


def matrix(n, v):
    # Return F*K, which has the same rank as K.
    F = form(n, v)
    return [[F if i == j else -form(n, v, (1 << i) | (1 << j))
             for j in SLOTS] for i in SLOTS]


def det(H):
    if not H:
        return 1
    return sum((-1)**j * a * det([r[:j] + r[j+1:] for r in H[1:]])
               for j, a in enumerate(H[0]) if a)


def reduced_vectors(n, y, t):
    # t^2=y(1-y) except for 1102, where t^2=1-y^2.
    if n in (1, 59520):
        return [(y, t)] * 5
    if n == 1102:
        a, b = (1+y,t), (1-y,t)
        return [a, (y*y-2*y-1,4*t), b, b, a]
    assert n in TRIPLES
    _, U, V = pairs()[n]
    u, v = U.der().at(y), V.der().at(y)
    A = (1+2*y) * (-1 if n == 2177 else 1)
    B = (2*y-3) if n == 2177 else (4*y-3)
    m = {14: 3*y, 2177: y-1, 4110: 1+2*y}[n]
    a = (1-y,t)
    b = (y*B*u, t*(m*(u-v)-A*u))
    return [a, a, b, b, a]


def mod_certificate(n, p, y, t):
    # f is primitive irreducible by the base degree and T in Q(y).
    f = (pairs() if n in TRIPLES else other())[n][0]
    assert p > 2 and all(p % i for i in range(2, p))
    assert all(z.denominator == 1 for z in f)
    assert f.at(y) % p == 0
    assert (t*t - ((1-y*y) if n == 1102 else y*(1-y))) % p == 0
    v = reduced_vectors(n, y, t)
    assert all(a == int(a) and a % p != 0 for w in v for a in w)
    v = [tuple(int(a) % p for a in w) for w in v]
    H = matrix(n, v)
    F = H[0][0] % p
    D = det(H) % p
    assert F and D
    assert all(form(n, v, 1 << i) % p == 0 for i in SLOTS)
    return F, D

MOD = {  # p, y, t, F, det(F*K)
    1: (7, 3, 1, 6, 6),
    14: (19, 11, 2, 10, 8),
    1102: (37, 7, 10, 11, 31),
    2177: (11, 2, 3, 2, 2),
    4110: (17, 11, 3, 9, 11),
    59520: (19, 4, 8, 10, 14),
}
TANGENTS = {
    23: (1, 1, 1, Q(1,2), -1),
    300: (1, 0, 1, -1, -1),
    6014: (1, 1, 1, 1, 1),
    129: (1, 1, 1, 0, 1),
}
SPLITS = {  # a stabilizer giving a second conjugacy class
    25: ('24031', 0, 0, 0),
    27: ('42130', 0, 0, 0),
    281: ('01234', 15, 12, 1),
    854: ('01234', 17, 6, 0),
}
AXES = {  # seed slots on axes in the supplied witness
    0: {0,1,2,3,4}, 3: {0}, 15: {0,1}, 60: {0,1},
    301: {0}, 831: {0}, 857: {0,1},
    129: {3}, 300: {1},
}


def seed_tests():
    assert MOD.keys() == SYMMETRIC
    for n, (p, y, t, F, D) in MOD.items():
        assert mod_certificate(n, p, y, t) == (F, D)
    # Each f has the same degree as the minimal polynomial of T.
    for _, g, fam in base.read('base/table.json'):
        for n in set(map(int, fam)) & SYMMETRIC:
            assert len(g) == len((pairs() if n in TRIPLES else other())[n][0])
    assert TANGENTS.keys() == GRAM | {129}
    for n, ts in TANGENTS.items():
        d, k, w = base.tangents()[n]
        assert k == 1 and tuple(w) == ts
        v = [(1, Q(z)) for z in ts]
        assert all(form(n, v, 1 << i) == 0 for i in SLOTS)
        H = matrix(n, v)
        F = H[0][0]
        if n in GRAM:
            assert sum(bool(z) for z in ts[:4]) >= 2
            assert det(H)/F**5 == {23: Q(512,625), 300: Q(1,2), 6014: 1}[n]
        else:
            assert all(H[i][j]/F == (Q(1,2) if 3 in (i,j) else 0)
                       for i,j in combinations(SLOTS,2))
            assert det(H) == 0
    for n, axes in AXES.items():
        assert axes == {i for i,z in enumerate(base.tangents()[n][2]) if z == 0}
    for n, (p,a,k,b) in SPLITS.items():
        base.check_map(n,n,list(map(int,p)),a,k,b)
    # Check the entries used to distinguish lines (see the proof for 281).
    h = base.X
    a, b = (h-3)*Q(1,6), (-h-3)*Q(1,6)
    assert base.tangents()[25] == (33,3,[a,a,b,Q(1,3),b])
    assert base.tangents()[27] == (2,1,[1,h-1,h+1,h*Q(1,2),-1])
    assert base.tangents()[854][2] == [1,-1,-1,1,0]


def classify(rows, maps):
    unique = SYMMETRIC | GRAM | {129}
    assert rows.keys() == unique | SPLITS.keys() | AXES.keys()
    buckets = {'robust': [], 'exact only': [], 'axis': [], 'multiple': []}
    for n, L in rows.items():
        for N in L:
            seed, p, *_ = maps.get(N, (N, SLOTS))
            assert seed == n
            physical_axes = sorted(p[i] for i in AXES.get(n, ()) if p[i] < 4)
            if n in SPLITS:
                kind = 'multiple'
            elif physical_axes:
                kind = 'axis'
            else:
                assert n in unique
                kind = 'exact only' if n == 129 else 'robust'
            buckets[kind].append(N)
    return {k: sorted(v) for k,v in buckets.items()}


EXPECTED = {
    'robust': [1,7,22,23,278,279,280,283,286,287,318,319,360,6014],
    'exact only': [383],
    'axis': [0,3,6,15,24,60,105,300,301,317,831,857,1632,1647],
    'multiple': [25,27,30,281,282,303,363,367,854,874],
}

if __name__ == '__main__':
    rows, maps = verify_base()
    seed_tests()
    hilbert.check(base, det)
    buckets = classify(rows, maps)
    assert buckets == EXPECTED
    print('Verified base table, rank certificates, stabilizers and axis transport.')
    for kind, L in buckets.items():
        print(kind, len(L), L)

