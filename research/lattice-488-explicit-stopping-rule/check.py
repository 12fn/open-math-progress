"""Offline arithmetic checks of the stopping rule and finite graph identities."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

from stopping import LIMIT, parameters, stopping_width


def verify(claim):
    if not claim:
        raise AssertionError("check failed")


def trace(m, width, activity):
    """Rational version of the column transfer. Both halves go on the left."""
    def state(word):
        mask = 0
        for i, v in enumerate(word):
            if v:
                mask |= 1 << (i + v - 1)
        return mask, activity**sum(bool(v) for v in word)

    states = list(map(state, product(range(3), repeat=m)))
    transfer = [[weight * prod(1 + activity*(2-((a >> j) & 1)-((b >> j) & 1))
                               for j in range(m+1))
                 for b, _ in states] for a, weight in states]
    power = transfer
    for _ in range(width-1):
        power = [[sum(x*y for x, y in zip(row, col)) for col in zip(*transfer)]
                 for row in power]
    return sum(row[i] for i, row in enumerate(power))


def direct(m, width, activity):
    """Make actual edges and sum independent sets by deleting the least vertex."""
    adj = {}

    def edge(u, v):
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    for x in range(width):
        for y in range(m+1):
            edge((x, y, "E"), ((x+1) % width, y, "W"))
            if y < m:
                edge((x, y, "N"), (x, y+1, "S"))
    for x, y, d in list(adj):
        if d in "NS":
            for t in "EW":
                edge((x, y, d), (x, y, t))
    bit = {v: 1 << i for i, v in enumerate(sorted(adj))}
    neighbors = {bit[v]: sum(bit[u] for u in adj[v]) for v in adj}
    verify(len(bit) == width*(4*m+2))

    @cache
    def count(mask):
        if not mask:
            return F(1)
        v = mask & -mask
        rest = mask ^ v
        return count(rest) + activity*count(rest & ~neighbors[v])

    return bit, count


def factor(m, w, k, i, j, activity):
    """Evaluate 1+R in integer coordinates as in Geometry.run, before taking logs."""
    width = w*k

    def step(x, y, hor, positive, history):
        if not 0 <= y <= m:
            return F(1)
        if not hor and (y == m if positive else y == 0):
            return F(1)
        if hor and positive and x % w == 0:
            if y < i or (y == i and (x//w+j) % k < j):
                return F(1)
        here = (x % width, y, hor, positive)
        if here in history:
            return F(1)
        history = history | {here}
        r = activity
        for direction in (True, False):
            r /= step(x, y, not hor, direction, history)
            history = history | {(x % width, y, not hor, direction)}
        delta = 1 if positive else -1
        r /= step(x + delta*hor, y + delta*(not hor), hor, not positive, history)
        return 1 + r

    return step(0, i, True, True, set())


def cached_factor(m, w, k, i, j, activity):
    """Repeat the recursion in the finite quotient, caching reachable components."""
    width = w*k
    active, steps = 0, {}

    def bit(x, y, h, positive):
        if not 0 <= y <= m:
            return 0
        return 1 << (4*(width*y + x % width) + 2*h + positive)

    for x, y, h, pos in product(range(width), range(m+1), range(2), range(2)):
        if not h and (y == m if pos else y == 0):
            continue
        if h and pos and x % w == 0:
            if y < i or (y == i and (x//w+j) % k < j):
                continue
        v = bit(x, y, h, pos)
        active |= v
        d = 2*pos - 1
        steps[v] = (bit(x, y, 1-h, 1), bit(x, y, 1-h, 0),
                    bit(x+h*d, y+(1-h)*d, h, 1-pos))
    adj = {v: a | b | c for v, (a, b, c) in steps.items()}

    def component(v, mask):
        waiting = reached = v
        while waiting:
            u = waiting & -waiting
            waiting ^= u
            new = adj[u] & mask & ~reached
            waiting |= new
            reached |= new
        return reached

    @cache
    def evaluate(v, mask):
        r = activity
        mask ^= v
        for u in steps[v]:
            if mask & u:
                r /= evaluate(u, component(u, mask))
                mask ^= u
        return 1+r

    result = evaluate(bit(0, i, 1, 1), active)
    evaluate.cache_clear()
    return result



def test_graph(m, w, k, activity, slow=True):
    cuts = []
    for copies in (1, k):
        bit, count = direct(m, w*copies, activity)
        mask = sum(bit.values())
        verify(count(mask) == trace(m, w*copies, activity))
        for i in range(m+1):
            for j in range(copies):
                after = mask ^ bit[((j+1)*w-1, i, "E")]
                value = cached_factor(m, w, copies, i, j, activity)
                verify(count(mask) == count(after)*value)
                if slow:
                    verify(value == factor(m, w, copies, i, j, activity))
                mask = after
        cuts.append(count(mask))
        count.cache_clear()
    verify(cuts[1] == cuts[0]**k)


def test_bounds():
    for ceiling, target in [(0, (4, 4)), (1, (10, 18)), (2, (16, 30)),
                            (3, (28, 54)), (4, (70, 140))]:
        verify(tuple(stopping_width(F(ceiling), F(1, 10**i)) for i in (6, 12)) == target)
    verify(parameters(LIMIT)[0] == F(27, 50))
    for num in range(41):
        ceiling = F(num, 10)
        b, q = parameters(ceiling)
        verify(ceiling*(2-b)**3 <= 27*b)
        verify((1-2*b**3)*(q-2*b**3) == (2*b**2 + b**4)**2)
        for eps in (F(1), F(1, 1000), F(1, 10**20)):
            w = stopping_width(ceiling, eps)
            verify(w >= 4 and w % 2 == 0)
            verify(6*ceiling*(b+q)*q**(w-2) <= 64*eps**2)
            if w > 4:
                verify(6*ceiling*(b+q)*q**(w-4) > 64*eps**2)


if __name__ == "__main__":
    test_bounds()
    print("Stopping widths checked.", flush=True)
    test_graph(1, 4, 3, F(3, 2))
    test_graph(2, 4, 2, F(3, 2), slow=False)
    print("Triple cover and interior-row checks passed.", flush=True)
    for activity in map(F, [0, 1, "3/2", 4]):
        test_graph(1, 4, 2, activity)
        print(f"Graph, trace and all deletion ratios checked for activity {activity}.", flush=True)
