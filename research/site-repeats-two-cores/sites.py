"""The definitions, and the three reductions of PROOF.md. Python 3.9, no packages.

An alignment is kept as a list of rows (strings), in the order in which the
leaves of the tree appear. The rows below an inner node then form an interval
(i, j), and the partial site of column s at this node is the slice col[s][i:j].
A core pays, at every inner node, for the number of DIFFERENT partial sites
among its columns.
"""
from collections import Counter
from itertools import combinations


class Tree:
    """Rows are added from left to right and joined two at a time."""

    def __init__(self):
        self.rows = []
        self.nodes = []                    # the inner nodes, as intervals

    def leaf(self, row):
        self.rows.append(row)
        return len(self.rows) - 1, len(self.rows)

    def join(self, left, right):
        assert left[1] == right[0]
        self.nodes.append((left[0], right[1]))
        return self.nodes[-1]

    def patterns(self, skip_root=False):
        """For every inner node the class of each site. Equal lines are counted together."""
        assert len(self.nodes) == len(self.rows) - 1
        assert self.nodes[-1] == (0, len(self.rows))
        cols = [''.join(c) for c in zip(*self.rows)]
        out = Counter()
        for i, j in self.nodes[:-1] if skip_root else self.nodes:
            seen = {}
            out[tuple(seen.setdefault(c[i:j], len(seen)) for c in cols)] += 1
        return out


def load(patterns, block):
    return sum(m * len({p[s] for s in block}) for p, m in patterns.items())


def members(mask):
    return [s for s in range(mask.bit_length()) if mask >> s & 1]


def optimum(patterns, n, c):
    """Smallest possible largest load, over ALL ways to give n sites to c cores."""
    loads = [load(patterns, members(mask)) for mask in range(1 << n)]
    best = loads[:]                        # one core
    for cores in range(2, c + 1):
        todo = range(1 << n) if cores < c else [(1 << n) - 1]
        new = [0] * (1 << n)
        for mask in todo:
            if not mask:
                continue
            low = mask & -mask             # the core that holds the first site
            rest = mask ^ low
            sub, value = rest, None
            while True:
                x = max(loads[sub | low], best[rest ^ sub])
                if value is None or x < value:
                    value = x
                if not sub:
                    break
                sub = (sub - 1) & rest
            new[mask] = value
        best = new
    return best[-1]


def cut(weights, block):
    block = set(block)
    return sum(w for (u, v), w in weights.items() if (u in block) != (v in block))


def bisection_width(n, edges):
    return min(cut(dict.fromkeys(edges, 1), S) for S in combinations(range(n), n // 2))


def gadget(n, tests):
    """Code part, then R rounds of cherries. Section 2 of PROOF.md."""
    b = (n - 1).bit_length()               # = ceil(log2 n)
    R = n * (b - 1) + 1
    t = Tree()
    top = t.leaf(''.join('AC'[v & 1] for v in range(n)))
    for i in range(1, b):
        top = t.join(top, t.leaf(''.join('AC'[v >> i & 1] for v in range(n))))
    for T in tests * R:
        x = t.leaf(''.join('AC'[v in T] for v in range(n)))
        top = t.join(top, t.join(x, t.leaf('A' * n)))     # cherry first, then the path
    return t, R


def graph_tests(n, weights, D):
    """Every edge 2w times, every single vertex D - (weighted degree) times."""
    degree = [0] * n
    for (u, v), w in weights.items():
        degree[u] += w
        degree[v] += w
    assert D >= max(degree)
    tests = [e for e, w in weights.items() for _ in range(2 * w)]
    tests += [(v,) for v in range(n) for _ in range(D - degree[v])]
    assert len(tests) == n * D
    return tests


def from_bisection(n, edges, k, c):
    """Theorems 1 and 2: tree, threshold, and the data (sites, weights, D, R)."""
    h = n // 2
    weights = dict.fromkeys(edges, 1)
    for q in range(c - 2):                 # heavy cliques for the other cores
        for u, v in combinations(range(n + q * h, n + (q + 1) * h), 2):
            weights[u, v] = k + 1
    N = c * h
    D = n if c == 2 else max(n, (h - 1) * (k + 1))
    t, R = gadget(N, graph_tests(N, weights, D))
    return t, R * (N * D * (h + 1) + D * h + k + 1) - 1, (N, weights, D, R)


def from_three_partition(numbers, B):
    """Theorem 3: the number of cores is len(numbers) / 3."""
    L = sum(numbers)
    t, R = gadget(len(numbers), [(i,) for i, a in enumerate(numbers) for _ in range(a)])
    return t, R * (4 * L + B) + R - 1
