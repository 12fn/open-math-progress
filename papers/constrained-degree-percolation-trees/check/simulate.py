"""Simulation from the definition, compared with Theorem 1, and the example with eight pipes from the README. Standard library only.
The seeds are fixed. A simulation is a test, not a proof."""
from math import comb, sqrt
from random import Random


def run(edges, k, n):
    "edges in the order of their clocks; an edge opens if both ends have fewer than k open edges"
    used, opened = [0] * n, []
    for a, b in edges:
        if used[a] < k and used[b] < k:
            used[a] += 1
            used[b] += 1
            opened.append((a, b))
    return opened


# the example: v = 0, u = 1, a = 2, b = 3, c = 4, and the outer ends of the pipes 1 to 4
pipes = [(2, 5), (2, 6), (3, 7), (3, 8), (0, 2), (0, 3), (0, 4), (0, 1)]
for k in (2, 3):
    got = run(pipes, k, 9)
    print(f"example, limit {k}: open pipes", *[pipes.index(p) + 1 for p in got])

law = lambda n, m, p: sum(comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(min(m, n) + 1))


def theory(d, k, depth, t, n=300):
    """mean number of vertices at distance 1, 2, ... in the cluster of the root, in the finite tree.
    The formula of Theorem 1, where the law of readiness now depends on the distance to the leaves"""
    s = t / n
    ready, G = {depth: [1.0] * n}, {}
    for level in range(depth, 0, -1):
        total, G[level] = 0.0, []
        for v in ready[level]:
            G[level].append(total + s * v / 2)
            total += s * v
        ready[level - 1] = [law(d, k - 1, p) for p in G[level]]
    density = [d * r * law(d - 1, k - 1, p) for r, p in zip(ready[1], G[1])]
    means = [s * sum(density)]
    for level in range(1, depth):
        h = [law(d - 1, k - 2, p) for p in G[level + 1]]
        left = [m / r for m, r in zip(density, ready[level])]
        after = [0.0] * n                    # integral of left * h over later times
        for i in range(n - 2, -1, -1):
            after[i] = after[i + 1] + s * left[i + 1] * h[i + 1]
        before, new = 0.0, []
        for i in range(n):
            new.append(d * ready[level + 1][i] * (h[i] * (before + s * left[i]) + after[i]))
            before += s * left[i]
        density = new
        means.append(s * sum(density))
    return means


worst = 0
for d, k, depth, t, runs in ((3, 3, 4, 0.36, 9000), (3, 3, 4, 0.9, 6000), (4, 3, 4, 0.5, 2500), (4, 4, 3, 0.6, 6000), (3, 2, 5, 0.8, 3000)):
    rng = Random(1000 * d + 10 * k + depth)
    parent, level = [0], [0]
    for v in range(sum(d**i for i in range(depth))):
        for _ in range(d):
            parent.append(v)
            level.append(level[v] + 1)
    n = len(parent)
    one, two = [0] * (depth + 1), [0] * (depth + 1)
    for _ in range(runs):
        clocks = sorted((u, v) for v in range(1, n) if (u := rng.random()) < t)
        is_open = {b for a, b in run([(parent[v], v) for _, v in clocks], k, n)}
        cluster, sizes = {0}, [0] * (depth + 1)
        for v in range(1, n):
            if v in is_open and parent[v] in cluster:
                cluster.add(v)
                sizes[level[v]] += 1
        for i, z in enumerate(sizes):
            one[i] += z
            two[i] += z * z
    print(f"d = {d}, k = {k}, depth {depth}, t = {t}, {runs} runs")
    for i, m in enumerate(theory(d, k, depth, t), 1):
        mean = one[i] / runs
        error = sqrt((two[i] / runs - mean**2) / runs)
        worst = max(worst, abs(mean - m) / error)
        print(f"  distance {i}: theory {m:.4f}   simulation {mean:.4f} +- {error:.4f}")
print(f"largest difference: {worst:.1f} standard errors")
assert worst < 4
