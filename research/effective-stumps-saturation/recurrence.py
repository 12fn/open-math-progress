"""Sections 2-4 of proof.md. Python 3.10+, standard library only.

Point i has bit 1<<i. A family of error masks can itself be a bitset.
The graph uses vertex 2*E+c for error E and left label c (0=P, 1=N).
Run with -B and assertions enabled.
"""
from collections import deque
from math import inf

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def bitset(items):
    out = 0
    for a in items:
        out |= 1 << a
    return out


def check_matching(graph, mate, removed):
    """Certify optimality by counting odd components after vertex deletion."""
    n = len(graph)
    assert len(mate) == n and removed <= set(range(n))
    for i, j in enumerate(mate):
        assert j == -1 or (j != i and j in graph[i] and mate[j] == i)
    rest = set(range(n)) - removed
    odd = 0
    while rest:
        queue = [rest.pop()]
        for v in queue:
            for w in graph[v]:
                if w in rest:
                    rest.remove(w)
                    queue.append(w)
        odd += len(queue) % 2
    # At least odd - |removed| vertices must stay exposed in any matching.
    assert mate.count(-1) == odd - len(removed)


def maximum_matching(graph):
    """Blossom search adapted from ../decision-stump-growth-function/generate.py, with a checked upper bound."""
    n = len(graph)
    mate = [-1]*n

    def augment(root):
        pred = [-1]*n
        base = list(range(n))
        queue = deque([root])
        outer = {root}

        def ancestors(x):
            while True:
                x = base[x]
                yield x
                if x == root:
                    return
                x = pred[mate[x]]

        def shrink(v, w):
            branch = set(ancestors(v))
            top = next(x for x in ancestors(w) if x in branch)
            inside = set()
            for a, b in ((v, w), (w, v)):
                while base[a] != top:
                    inside.update((base[a], base[mate[a]]))
                    pred[a] = b
                    b = mate[a]
                    a = pred[b]
            for i in range(n):
                if base[i] in inside:
                    base[i] = top
                    if i not in outer:
                        queue.append(i)
                        outer.add(i)

        while queue:
            v = queue.popleft()
            for w in graph[v]:
                if base[v] == base[w] or mate[v] == w:
                    continue
                if w in outer:
                    shrink(v, w)
                elif pred[w] == -1:
                    pred[w] = v
                    if mate[w] == -1:
                        while w != -1:
                            a = pred[w]
                            mate[w], mate[a], w = a, w, mate[a]
                        return None
                    outer.add(mate[w])
                    queue.append(mate[w])
        return outer

    while True:
        exposed = set()
        for i in range(n):
            if mate[i] < 0:
                tree = augment(i)
                if tree is None:
                    break
                exposed.update(tree)
        else:
            barrier = {j for i in exposed for j in graph[i]} - exposed
            check_matching(graph, mate, barrier)
            return mate


def evaluate(m, p, orders):
    """Directly evaluate both polarities at every transition, then minimize."""
    x = (1 << m) - 1
    all_errors = set()
    for order in orders:
        assert sorted(order) == list(range(m))
        left = set()
        for a, b in zip(order, order[1:]):
            left.add(a)
            if (a < p) != (b < p):
                error = sum(1 << i for i in range(m) if (i in left) != (i < p))
                all_errors.update((error, error ^ x))
    return {a for a in all_errors if not any(b != a and b & a == b for b in all_errors)}


class Model:
    def __init__(self, m, p):
        assert 0 < p < m
        self.m, self.p = m, p
        x = self.x = (1 << m)-1
        pos = (1 << p)-1
        neg = x ^ pos
        errors = [a for a in range(x+1) if a & pos != pos and a & neg != neg]
        self.universe = bitset(errors)
        self.up, self.down, self.inc = {}, {}, {}
        for a in errors:
            self.up[a] = bitset(b for b in errors if b & a == a)
            self.down[a] = bitset(b for b in errors if b != a and b & a == b)
            self.inc[a] = self.universe ^ (self.up[a] | self.down[a])
        self.s, self.z = s, z = 2*(x+1), 2*(x+1)+1
        self.prefix = {s: 0, z: x}
        for e in errors:
            for c, label in enumerate((pos, neg)):
                self.prefix[2*e+c] = e ^ label
        self.arcs = [[] for _ in range(z+1)]
        self.backwards = sorted(self.prefix, key=lambda v: -self.prefix[v].bit_count())
        for v, a in self.prefix.items():
            if v in (s, z):
                continue
            label = (pos, neg)[v & 1]
            if not a & ~label:
                self.arcs[s].append(v)
            if not label & ~a:
                self.arcs[v].append(z)
            opposite = x ^ label
            available = opposite & ~a
            extra = available
            while extra:
                w = 2*((a | extra) ^ opposite) + 1 - (v & 1)
                if w in self.prefix:
                    self.arcs[v].append(w)
                extra = (extra-1) & available

    def minimum(self, family, exact=False, construct=True):
        """Return (minimum feature count, orders), inf if impossible.

        family is a nonempty iterable of error masks. By default the output
        must contain it. Set exact=True to require equality.
        """
        f = sorted(set(family))
        assert f
        required = bitset(f)
        allowed = 0 if exact else self.universe
        for a in f:
            if a not in self.inc or required & ~(self.inc[a] | (1 << a)):
                return inf, []
            if exact:
                allowed |= self.up[a]
            else:
                allowed &= ~self.down[a]
        reach = [0]*(self.z+1)
        for v in self.backwards:
            if v < self.s and not (allowed >> (v//2)) & 1:
                continue
            reach[v] = 1 << v
            for w in self.arcs[v]:
                reach[v] |= reach[w]
        nodes = [2*a+i for a in f for i in (0, 1)]
        if any(not ((reach[self.s] >> v) & 1 and (reach[v] >> self.z) & 1)
               for v in nodes):
            return inf, []
        graph = [[j for j, w in enumerate(nodes)
                  if i//2 != j//2 and (reach[v] >> (w ^ 1)) & 1]
                 for i, v in enumerate(nodes)]
        assert all(i in graph[j] for j, row in enumerate(graph) for i in row)
        mate = maximum_matching(graph)
        count = mate.count(-1)//2
        if not construct:
            return count, []

        def expand(a, b):
            while a != b:
                w = next(w for w in self.arcs[a] if (reach[w] >> b) & 1)
                yield from bits(self.prefix[w] ^ self.prefix[a])
                a = w

        used = set()
        orders = []
        for i, partner in enumerate(mate):
            if partner != -1 or i//2 in used:
                continue
            v = self.s
            order = []
            while i != -1:
                assert i//2 not in used
                used.add(i//2)
                i ^= 1
                order.extend(expand(v, nodes[i]))
                v = nodes[i]
                i = mate[i]
            order.extend(expand(v, self.z))
            orders.append(order)
        assert len(used) == len(f) and len(orders) == count
        actual = evaluate(self.m, self.p, orders)
        assert set(f) <= actual and (not exact or set(f) == actual)
        return count, orders

    def optimum(self, d):
        """Direct include/exclude recurrence with an elementary size bound."""
        best = 0, []

        stack = [([], self.universe)]
        while stack:
            chosen, pool = stack.pop()
            if best[0] == d*(self.m-1):
                break
            if len(chosen) + pool.bit_count() <= best[0]:
                continue
            if not pool:
                if chosen:
                    h, orders = self.minimum(chosen)
                    if h <= d:
                        best = len(chosen), orders
                continue
            a = next(bits(pool))
            more = chosen+[a]
            stack.append((chosen, pool ^ (1 << a)))
            if self.minimum(more, construct=False)[0] <= d:
                stack.append((more, pool & self.inc[a]))

        return best


def solve(m, d):
    assert m >= 2 and d >= 1
    q, p, orders = max((value, p, data)
                       for p in range(1, m//2+1)
                       for value, data in [Model(m, p).optimum(d)])
    assert q == len(evaluate(m, p, orders)) and len(orders) <= d
    return q, p, orders


if __name__ == '__main__':
    import sys
    q, p, data = solve(*map(int, sys.argv[1:]))
    print("Q =", q, "positive indices 0 through", p-1)
    for order in data:
        print(*order)
    print("Repeat the first order to fill any unused budget.")

