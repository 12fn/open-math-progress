"""Independent integer checks for directed slots, no LP or metric samples.

For an inequality A <= B, view each term of B as an available undirected
edge. Find edge-disjoint paths for the demands A. Each path certifies one
triangle inequality (possibly iterated). Check the output separately.
All permutations are generated as orders of items in final slots, zero based.
"""
from collections import Counter
from itertools import permutations


def edge(i, j):
    return (i, j) if i < j else (j, i)


def terms(order):
    inv = [(u, v) for t, u in enumerate(order) for v in order[:t] if v > u]
    slots = [(i, order[x]) for y, i in enumerate(order)
             for x in range(i, y, 1 if i < y else -1)]
    return inv, slots


def certify(n, demands, budget, limit):
    left = Counter(budget)
    neighbors = [set() for _ in range(n)]
    for u, v in left:
        neighbors[u].add(v)
        neighbors[v].add(u)

    def paths(prefix, goal):
        if len(prefix) > limit:
            return
        x = prefix[-1]
        for y in sorted(neighbors[x], key=lambda z: z != goal):
            if y in prefix or not left[edge(x, y)]:
                continue
            if y == goal:
                yield prefix + [y]
            else:
                yield from paths(prefix + [y], goal)

    # A direct edge can always serve its own demand. If it was used
    # elsewhere, substitute the displaced demand's path there instead.
    result, missing = [], []
    for u, v in demands:
        if left[u, v]:
            left[u, v] -= 1
            result.append([u, v])
        else:
            missing.append((u, v))

    def complete(todo):
        if not todo:
            return True
        # Choose a demand with few available paths.
        options = []
        for a, b in todo:
            choices = sorted(paths([a], b), key=len)
            if not choices:
                return False
            options.append((len(choices), (a, b), choices))
        _, pair, choices = min(options)
        rest = todo.copy()
        rest.remove(pair)
        for path in choices:
            used = [edge(i, j) for i, j in zip(path, path[1:])]
            left.subtract(used)
            result.append(path)
            if complete(rest):
                return True
            result.pop()
            left.update(used)
        return False

    assert complete(missing), (demands, budget)
    assert Counter((p[0], p[-1]) for p in result) == Counter(demands)
    used = Counter(edge(x, y) for p in result for x, y in zip(p, p[1:]))
    assert not (used - Counter(budget))
    return max(map(len, result), default=1) - 1


def matching(order, inv, slots):
    # Test the proposed upper proof separately. Use ranks counted from
    # each side of the cut, with either orientation of the coordinate axis.
    n = len(order)
    dest = {i: x for x, i in enumerate(order)}
    for direction in (1, -1):
        payer, earlier = set(), set()
        for j, i in slots:
            if (dest[j] - j) * direction < 0:
                continue
            k = i
            if (i - j) * direction < 0:
                axis = order[::direction]
                cut = j if direction == 1 else n - 1 - j
                outgoing = [a for a in reversed(axis[cut:]) if (a-j)*direction < 0]
                incoming = [a for a in axis[:cut] if (a-j)*direction >= 0]
                assert len(outgoing) == len(incoming)
                k = incoming[outgoing.index(i)]
                assert (k-j)*direction > 0 and (dest[k]-j)*direction < 0
                assert edge(i, k) in inv and edge(i, k) not in earlier
                earlier.add(edge(i, k))
            assert edge(j, k) in inv and edge(j, k) not in payer
            payer.add(edge(j, k))
        assert all(v-u > 1 for u, v in earlier)


def run():
    for n in range(1, 8):
        count = longest = 0
        for order in permutations(range(n)):
            inv, slots = terms(order)
            matching(order, inv, slots)
            paid = [edge(i, j) for i, j in slots]
            longest = max(longest, certify(n, inv, paid, n-1))
            certify(n, paid, inv * min(4, n), 2)
            count += 1
        print(f'n={n}  orders={count}  matching and both path bounds OK'
              f'  longest lower path={longest}', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
