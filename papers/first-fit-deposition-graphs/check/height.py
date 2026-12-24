"""Short simulations as a test of Theorem 1, of the pigeonhole remark in Section 4 and of Proposition 8. They prove nothing."""
import bisect
import math
import random

rng = random.Random(10)


def height(n, edges, rates, cars, order=None):
    "First fit on a graph. For every site up[x] leads to the lowest layer that is still open for x."
    near = [[x] for x in range(n)]
    for a, b in edges:
        near[a].append(b)
        near[b].append(a)
    up, top = [{} for _ in range(n)], 0
    sites = [x for x in range(n) for _ in range(rates[x])]

    def find(table, r):
        trail = []
        while r in table:
            trail.append(r)
            r = table[r]
        for q in trail:
            table[q] = r
        return r

    for i in range(cars):
        x = order[i % len(order)] if order else sites[int(rng.random() * len(sites))]
        r = find(up[x], 1)
        for y in near[x]:
            up[y].setdefault(r, r + 1)
        top = max(top, r)
    return top * len(sites) / cars


path = lambda n: [(i, i + 1) for i in range(n - 1)]
cycle = lambda n: path(n) + [(n - 1, 0)]
cases = [("path, rates 1 1 1 1 1", 5, path(5), [1] * 5, 2),
         ("path, rates 1 3 2 1", 4, path(4), [1, 3, 2, 1], 5),
         ("path, rates 2 1 1 1 4", 5, path(5), [2, 1, 1, 1, 4], 5),
         ("star with 4 leaves", 5, [(0, i) for i in range(1, 5)], [1] * 5, 2),
         ("two triangles with a common edge, rates 1 2 1 3", 4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)], [1, 2, 1, 3], 6),
         ("path, cars block distance < 3", 7, path(7) + [(i, i + 2) for i in range(5)], [1] * 7, 3),
         ("cycle of 4 sites", 4, cycle(4), [1] * 4, 2),
         ("cycle of 5 sites", 5, cycle(5), [1] * 5, 5 / 2),
         ("cycle of 7 sites", 7, cycle(7), [1] * 7, 7 / 3)]
for name, n, edges, rates, limit in cases:
    h = height(n, edges, rates, 200000)
    assert abs(h / limit - 1) < 0.05, (name, h, limit)
    print(f"{name}: H(t)/t = {h:.3f}, Theorem 1 gives the limit {limit:.3f}")


# the remark after Theorem 1: without local pooling a periodic order can waste layers
h = height(6, cycle(6), [1] * 6, 6000, order=(0, 3, 1, 4, 2, 5))
assert h == 3
print("cycle of 6 sites, periodic order 1 4 2 5 3 6: 3 new layers per round, but the fractional chromatic number is 2")


def layers(points, d):
    "First fit for points on a line, two points of one layer have distance >= d"
    rows = []
    for x in points:
        for row in rows:
            i = bisect.bisect(row, x)
            if (i == 0 or x - row[i - 1] >= d) and (i == len(row) or row[i] - x >= d):
                row.insert(i, x)
                break
        else:
            rows.append([x])
    return len(rows)


# 1/d an integer: F_n >= n d for every single run
for d, k in ((0.5, 2), (0.25, 4), (0.125, 8)):
    ratio = []
    for _ in range(200):
        f = layers([rng.random() for _ in range(400)], d)
        assert f * k >= 400
        ratio.append(f * k / 400)
    print(f"uniform points, d = {d}, n = 400: smallest F/(nd) in 200 runs {min(ratio):.3f}, mean {sum(ratio) / 200:.3f}")

# the law on three intervals: F_n = n - min(L, R)
for _ in range(200):
    points = [(0, 0.45, 0.9)[int(3 * rng.random())] + 0.1 * rng.random() for _ in range(200)]
    left, right = sum(x < 0.2 for x in points), sum(x > 0.8 for x in points)
    assert layers(points, 0.6) == 200 - min(left, right)
print("three intervals, d = 0.6: F_n = n - min(L, R) in 200 of 200 runs")
print("height: ok")
