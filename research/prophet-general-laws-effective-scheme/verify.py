"""Independent finite checks for proof.md. Use Python 3.10+ without -O."""
import sys
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import ceil, comb, prod
from random import Random

import solver as s

if not __debug__:
    raise RuntimeError("assertions required")


def direct(k, offers):
    """Exhaust all histories, sorting their values and optimizing the decision tree."""
    def tree(i, j):
        if i == len(offers) or j == 0:
            return Q(0)
        return sum(p*max(tree(i+1, j), x+tree(i+1, j-1))
                   for x, p in offers[i])

    P = Q(0)
    for w in product(*offers):
        P += prod(p for x, p in w)*sum(sorted((x for x, p in w), reverse=True)[:k])
    return tree(0, k), P


def project(k, offers):
    """Recover rows from the original suffix marginals, including ties."""
    scale = s.online(1, offers)[1]
    assert scale > 0
    xs = tuple(tuple((x/scale, p) for x, p in row) for row in offers)
    rows, capped, extra = [], (), Q(0)
    for i in reversed(range(len(xs))):
        v = s.online(k, xs[i+1:])
        extra += sum(p*max(x-v[1], 0) for x, p in xs[i])
        if i == len(xs)-1:
            continue
        c = s.law((min(x, v[1]), p) for x, p in xs[i])
        capped = (c,) + capped
        current = s.online(k, capped+(s.trial(7, Q(1, 7)),))
        old = s.online(k, xs[i:])
        assert all(current[j] == old[j]+1-old[1] for j in range(1, k+1))
        a = [Q(1)] + [v[j]-v[j-1] for j in range(2, k+1)]
        mass = [Q(0)]*k
        for x, p in c:
            if x <= a[-1]:
                mass[-1] += p
                continue
            j = next(j for j in range(k-1) if a[j] >= x > a[j+1])
            t = (x-a[j+1])/(a[j]-a[j+1])
            mass[j] += p*t
            mass[j+1] += p*(1-t)
        rows.append(tuple(sum(mass[:i]) for i in range(1, k)))
    assert extra == 1
    model = s.evaluate(k, tuple(rows))
    V, P = direct(k, xs)
    assert model.A == V and model.D >= 1+s.prophet(k, capped)[0] >= P
    active = sum(any(x > 0 for x, _ in law) for law in xs)
    if active > k:
        assert 1+s.prophet(k, capped)[0] > P
    else:
        assert V == P
    assert s.online(k, xs) == s.online(k, model.witness(3))
    assert model.D-Q(1, 3) <= s.prophet(k, model.witness(3))[0] <= model.D
    assert all(len(row) <= max(2, k) for row in model.witness(3))
    return rows


def projection():
    rng = Random(109)
    count = 0
    for k in range(1, 8):
        for i in range(48):
            offers = []
            for _ in range(1+i % 5):
                weights = [rng.randrange(1, 9) for _ in range(3)] + [1]
                big = rng.choice((1, 2, 3, 10**10))
                weights[1] *= big
                xs = [0, rng.randrange(4), rng.randrange(8), big]
                offers.append(s.law((x, Q(w, sum(weights))) for x, w in zip(xs, weights)))
            q = project(k, tuple(offers))
            model = s.evaluate(k, q)
            M = 1+i % 9
            u = tuple(tuple(Q(ceil(x*M), M) for x in row) for row in q)
            upper = s.evaluate(k, u)
            assert all(0 <= y-x <= Q(len(q), M) for x, y in zip(model.a, upper.a))
            assert model.D <= upper.D
            assert upper.ratio() <= model.ratio()+Q(k*len(q), M)
            count += 1
    print(count, "exact cap, projection, grid monotonicity tests")


def cut(offers, R):
    totals = {}
    for row in offers:
        for x, p in row:
            if x:
                totals[x] = totals.get(x, 0)+p
    if sum(totals.values()) <= R:
        return offers
    left = Q(R)
    for t in sorted(totals, reverse=True):
        if totals[t] >= left:
            keep = left/totals[t]
            break
        left -= totals[t]
    def thin(row):
        out = [(x, p if x > t else p*keep) for x, p in row if x >= t]
        return s.law(out+[(0, 1-sum(p for x, p in out))])
    return tuple(map(thin, offers))


def compress(offers, delta):
    blocks = []
    for row in offers:
        p = sum(w for x, w in row if x)
        if not blocks or blocks[-1][0]+p > delta:
            blocks.append([Q(0), []])
        blocks[-1][0] += p
        blocks[-1][1].append(row)
    assert all(x[0]+y[0] > delta for x, y in zip(blocks, blocks[1:]))
    out = []
    for _, block in blocks:
        vals, miss = [], Q(1)
        for row in block:
            vals.extend((x, p*miss) for x, p in row if x)
            miss *= sum(p for x, p in row if not x)
        out.append(s.law(vals+[(0, miss)]))
    return tuple(out)


def shortening():
    rng = Random(451)
    hits = collisions = changed = 0
    for k, eps in product(range(1, 6), [Q(1), Q(2, 3), Q(1, 5)]):
        e, m, R, B, M, J = s.parameters(k, eps)
        delta = e/4
        assert Q(1, 2**m) <= e/8 < Q(1, 2**(m-1))
        assert Q(k*(B-1), M)+Q(1, J)+3*e/8 <= 7*e/8
        for t in range(4):
            # Many ties at the cutoff. Runs of tiny offers and heavy singletons.
            tiny = delta/7
            small = [s.trial(10**12 if i % 6 == 5 else 5, tiny) for i in range(18)]
            heavy = [s.law([(0, Q(1, 3)), (2, Q(1, 3)), (3, Q(1, 3))])]*(3*R+1)
            if t == 0:
                heavy = []
            elif t == 1:
                heavy = [s.trial(2, 1)]*(R+1)
            base = heavy+small+[s.trial(3, delta), s.trial(0, 1)]*3
            if t == 3:
                rng.shuffle(base)
            xs = tuple(base)
            y = cut(xs, R)
            z = compress(y, delta)
            py = sum(p for row in y for x, p in row if x)
            assert py <= R and len(z) <= B
            if xs != y:
                assert py == R
                hits += 1
            V, Vy, Vz = [s.online(k, l)[k] for l in (xs, y, z)]
            P, Py, Pz = [s.prophet(k, l)[0] for l in (xs, y, z)]
            assert Vz <= Vy <= V <= P
            assert P >= Py >= (1-e/8)*P and Py >= Pz >= (1-delta)*Py
            assert Vz/Pz <= V/P+3*e/8
            collisions += Pz < Py
            changed += P > Py
    assert min(hits, changed, collisions) > 0
    print("60 shortenings,", hits, "cuts,", changed, "strict cut losses,",
          collisions, "strict collision losses")


def grids():
    count = 0
    for k, h, M in [(1, 1, 2), (1, 4, 3), (2, 5, 3), (3, 4, 3),
                    (4, 3, 3), (5, 3, 2), (7, 2, 2), (6, 1, 4)]:
        expected = combinations_with_replacement([Q(i, M) for i in range(M+1)], k-1)
        full = list(product(expected, repeat=h-1))
        assert len(full) == comb(M+k-1, k-1)**(h-1)
        assert full == list(s.arrays(k, h, M))
        best = Q(2)
        for q in full:
            a = s.evaluate(k, q)
            V, P = direct(k, a.witness(17))
            _, P0 = direct(k, a.offers)
            assert (V, P) == (a.A, a.D-a.displacement/17)
            assert P0+1 == a.D
            best = min(best, V/(P0+1))
            count += 1
        c = s.grid(k, h, M, 17)
        assert c.grid_min == best and c.lower <= best <= c.upper <= best+Q(1, 17)
        if h <= k:
            assert best == 1
        elif h == k+1:
            assert best == Q(k, k+1)
        V, P = direct(k, c.offers)
        assert c.upper == V/P
    for k, e in [(1, Q(1, 10000)), (2, Q(1, 4)), (4, Q(1, 3)), (7, Q(1)), (3, Q(4))]:
        c = s.solve(k, e)
        assert c.upper-c.lower <= 7*e/8 and len(c.offers) <= s.parameters(k, e).B
        assert c.lower == Q(1, 2)
        V, P = direct(k, c.offers)
        assert c.upper == V/P
    c = s.exhaustive(1, Q(1))
    assert c.grid_min == c.lower == Q(1, 2)
    assert len(c.offers) == 65 and c.upper == Q(4, 7)
    assert direct(1, c.offers) == (1, Q(7, 4))
    print(count, "array checks in 8 fixed grids, 5 shortcut runs and a full k=1 grid")


def splitting():
    count = 0
    for k in range(1, 4):
        for q in s.arrays(k, 4, 3):
            model = s.evaluate(k, q)
            offers = (s.trial(10, Q(1, 10)),)
            for row in q:
                v = s.online(k, offers)
                a = [v[j+1]-v[j] for j in range(k)]
                prev = Q(0)
                for x, p in zip(a, row+(Q(1),)):
                    offers = (s.trial(x, (p-prev)/(1-prev) if prev < 1 else 0),)+offers
                    prev = p
            V = s.online(k, offers)
            assert V == s.online(k, model.witness(10))
            assert s.prophet(k, offers)[0] >= s.prophet(k, model.witness(10))[0]
            count += 1
    f = Q(1, 2)
    suffix = s.evaluate(4, ((f, f, f), (0, f, f)))
    assert suffix.a == (1, f, f/2, 0)
    single = (s.law([(1, f), (f, f)]),)
    split = (s.trial(f, 1), s.trial(1, f))
    v, w = [s.online(4, x+suffix.witness(7)) for x in (single, split)]
    assert v[:4] == w[:4] and (v[4]-v[3], w[4]-w[3]) == (Q(1, 4), Q(3, 8))
    # Negative control against replacing a block by its maximum online.
    block = (s.trial(1, 1), s.trial(2, f))
    mx = (s.law([(1, f), (2, f)]),)
    assert s.online(1, mx)[1] > s.online(1, block)[1]
    # Discarding every cutoff tie would destroy even the full benchmark.
    sure = (s.trial(3, 1),)*21
    assert s.prophet(2, cut(sure, 10))[0] > 0
    assert not any(x > 3 for row in sure for x, _ in row)
    print(count, "splittings for k <= 3 and 3 negative controls")


if __name__ == "__main__":
    suites = (projection, shortening, grids, splitting)
    for i in (map(int, sys.argv[1:]) if len(sys.argv) > 1 else range(len(suites))):
        suites[i]()
