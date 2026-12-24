"""The group on six legs (Section 3 of the paper), from coordinates and the definition of distance.

A vertex is a pair (x, y): the leg at position x of the spine, y >= 1 edges away from the spine."""
from collections import Counter
from itertools import combinations, product


def dist(v, w):
    return abs(v[1]-w[1]) if v[0] == w[0] else abs(v[0]-w[0])+v[1]+w[1]


def signature(S):
    return (Counter(dist(v, w) for v, w in combinations(S, 2)),
            Counter(y+x for x, y in S), Counter(y-x for x, y in S))


def legal(a, b, d, e):
    return (a != b and d != e and {d, e, d+e, abs(d-e)}.isdisjoint({2*a, 2*b, 2*(a+b)})
            and {a, b, a+b, abs(a-b)}.isdisjoint({2*d, 2*e, 2*(d+e)}))


def offsets(a, b, d, e):
    """offsets[leg][side], four numbers each."""
    out = []
    for f, g, h, k, flip in ((a, b, d, e, 0), (d, e, a, b, 1)):
        for w in (g, -f-g, f):
            out.append([[i*h+j*k+(-1)**(i+j+side+flip)*w for i in (0, 1) for j in (0, 1)] for side in (0, 1)])
    return out


# The basic triple alone: the projections agree, the distances do not, and the defect is as stated.
for a, b, c in product(range(1, 7), range(1, 7), (20, 33)):
    w = (b, -a-b, a)
    A, B = ([(x, c+s*y) for x, y in zip((0, a, a+b), w)] for s in (1, -1))
    SA, SB = signature(A), signature(B)
    assert SA[1:] == SB[1:] and SA[0] != SB[0]
    diff = Counter(SA[0])
    diff.subtract(SB[0])
    want = Counter([2*c, 2*c+2*a+2*b])
    want.subtract([2*c+2*a, 2*c+2*b])
    assert {k: v for k, v in diff.items() if v} == {k: v for k, v in want.items() if v}
print('basic triple: 72 cases, projections agree and the defect is z^2c (1-z^2a)(1-z^2b)')

# The offsets are free of repetitions exactly for legal gaps. Two bases together are checked literally.
good = 0
for a, b, d, e in product(range(1, 9), repeat=4):
    off = offsets(a, b, d, e)
    clean = all(len(set(o[0]+o[1])) == 8 for o in off)
    assert clean == legal(a, b, d, e)
    if not clean:
        continue
    good += 1
    bad = {x-y for o in off for x in o[0]+o[1] for y in o[0]+o[1]}
    c1 = 100
    c2 = next(c for c in range(c1+1, 1000) if c-c1 not in bad)
    X = (0, a, a+b, a+b+1, a+b+1+d, a+b+1+d+e)
    S = [[(x, c+y) for x, o in zip(X, off) for y in o[side] for c in (c1, c2)] for side in (0, 1)]
    assert len(set(S[0]+S[1])) == 96 and signature(S[0]) == signature(S[1])
print(good, 'of 4096 gap quadruples (a,b,d,e) in [1,8]^4 are legal, each checked with two bases, 48 vertices per side')

# One small example in full, the second figure of the paper.
a, b, d, e = min((q for q in product(range(1, 9), repeat=4) if legal(*q)), key=lambda q: (sum(q), q))
c = 6
X = (0, a, a+b, a+b+1, a+b+1+d, a+b+1+d+e)
off = offsets(a, b, d, e)
print('least legal gaps: a,b,d,e =', a, b, d, e, 'with g = 1 and the base c = 6')
for x, sides in zip(X, off):
    print(f'  leg at {x:2d}   depths of A', sorted(c+y for y in sides[0]), '  depths of B', sorted(c+y for y in sides[1]))
A, B = ([(x, c+y) for x, o in zip(X, off) for y in o[side]] for side in (0, 1))
assert len(set(A+B)) == 48 and {y for x, y in A+B} <= set(range(1, 17)) and signature(A) == signature(B)
print(len(A), 'vertices and', sum(signature(A)[0].values()), 'distances per side, all distances and both projections agree')
