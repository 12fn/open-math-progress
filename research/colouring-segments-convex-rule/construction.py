"""The sets of PROOF.md, Sections 3 and 4, for every n from 10 to 44. Integers only, standard library only.
Tested for each set: no three points on a line, each segment coloured once, segments of one colour always meet,
the number of colours is n - s(n), and the size m of a largest convex subset, from which the rule gives n - s(m)."""
from functools import cmp_to_key
from itertools import combinations

from example import largest_convex, meet, read, s, table, turn

HEIGHT = 10**9     # D in PROOF.md
FINE = 10**30      # 1/delta in PROOF.md


def vertical_ray(P, apex, e):
    """Does the open vertical ray upwards from the apex cross the inside of e, or does e contain the apex?"""
    if apex in e:
        return True
    a, b = sorted((P[i] for i in e))
    return a[0] < P[apex][0] < b[0] and turn(a, b, P[apex]) < 0


def triangular(S):
    """The set P_S with S(S+1)/2 points and S(S-1)/2 colours. Returns points, classes, apexes."""
    P = read("points-grid.txt")
    T = table()
    apexes = [a for a, _ in T.values()]
    classes = [list(c) for _, c in T.values()]
    assert len({p[0] for p in P}) == 10
    assert all(vertical_ray(P, a, e) for a, c in T.values() for e in c)
    Y = sorted((i for i in range(10) if i not in apexes), key=lambda i: -P[i][0])
    j = 0
    for size in range(4, S):
        assert len(Y) == size
        block = []
        for _ in range(size + 1):
            j += 1
            P.append((j, HEIGHT - j * j))
            block.append(len(P) - 1)
        for a, c in zip(apexes, classes):                       # step 1: old classes
            c += [(a, q) for q in block]
        for a in range(1, size + 1):                            # step 2: new classes
            h, i, i2 = size + 1 - a, block[a - 1], block[a]
            classes.append([(y, i) for y in Y[:h]] + [(y, i2) for y in Y[h - 1:]] + [(i, q) for q in block[a:]])
            apexes.append(i)
        Y.append(block[-1])
    return P, classes, apexes


def with_cluster(S, k):
    """Section 4: k further points near point 9, one new colour each."""
    P, classes, _ = triangular(S)
    c = P[9]
    V = [(x - c[0], y - c[1]) for i, (x, y) in enumerate(P) if i != 9]
    O = (0, 0)
    up = [v if v > O else (-v[0], -v[1]) for v in V]            # directions of the lines through point 9
    up.sort(key=cmp_to_key(lambda a, b: -turn(O, a, b)))
    small = len(V) // 2
    for a, b in zip(up, up[1:]):
        w = (a[0] + b[0], a[1] + b[1])                          # a direction strictly between two neighbours
        if sum(turn(O, w, v) > 0 for v in V) == small:
            break
        w = (-w[0], -w[1])
        if sum(turn(O, w, v) > 0 for v in V) == small:
            break
    else:
        raise AssertionError("no halving line")
    v = (-w[1], w[0])                                           # points to the side with fewer points
    P = [(x * FINE**2, y * FINE**2) for x, y in P]
    c = P[9]
    for t in range(1, k + 1):
        new = len(P)
        P.append((c[0] + t * FINE * w[0] + t * t * v[0], c[1] + t * FINE * w[1] + t * t * v[1]))
        classes.append([(i, new) for i in range(new)])
    return P, classes


if __name__ == "__main__":
    print("n = number of points, m = size of a largest convex subset")
    for S in range(4, 9):
        apexes = triangular(S)[2]
        assert len(set(apexes)) == len(apexes) == S * (S - 1) // 2
        for k in range(S + 1):
            P, classes = with_cluster(S, k)
            n = len(P)
            assert n == S * (S + 1) // 2 + k and s(n) == S
            assert all(turn(*t) for t in combinations(P, 3))
            assert sorted(tuple(sorted(e)) for c in classes for e in c) == list(combinations(range(n), 2))
            assert all(meet(P, e, f) for c in classes for e, f in combinations(c, 2))
            m = largest_convex(P)
            assert len(classes) == n - S and m < S * (S + 1) // 2 and n - s(m) > len(classes)
            print(f"n = {n}: valid with {len(classes)} colours, m = {m}, the rule gives {n - s(m)}", flush=True)
