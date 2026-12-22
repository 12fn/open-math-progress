"""Standalone check of the two files of orbit representatives, Python 3.10+."""
from itertools import permutations
from pathlib import Path


def verify(k):
    alphabet = tuple(range(1, k+1))
    vertices = list(permutations(alphabet[:-1]))
    patterns = list(permutations(alphabet))

    def vertex(block):
        order = sorted(block)
        return vertices.index(tuple(order.index(t)+1 for t in block))

    edges = [(p, vertex(p[:-1]), vertex(p[1:])) for p in patterns]
    anchors = [p for p in patterns if p[0] == 1]
    seen = set()
    for line in Path(__file__).with_name(f'classes{k}.txt').read_text().splitlines():
        digits, howmany, ranks = line.split()
        assert len(ranks) == 2*len(vertices)
        assert all(ranks[i:i+2] == '..' or (ranks[i] in '+-' and 1 <= int(ranks[i+1]) < k)
                   for i in range(0, len(ranks), 2))
        forbidden = set()
        for a, j in zip(anchors, map(int, digits), strict=True):
            assert 0 <= j < k
            forbidden.add(a[j:]+a[:j])
        group = {frozenset(tuple(k+1-x if comp else x for x in w[::step])
                           for w in forbidden) for comp in (0, 1) for step in (-1, 1)}
        assert len(group) == int(howmany) and group.isdisjoint(seen)
        seen.update(group)

        # Any bad edge x -> y must lack a path from y to x.
        reach = [1 << i for i in range(len(vertices))]
        bad = []
        for w, x, y in edges:
            if w in forbidden:
                continue
            reach[x] |= 1 << y
            sign = ranks[2*x]
            if sign == '.' or sign != ranks[2*y]:
                bad.append((x, y))
                continue
            first = sorted(w[:-1])[int(ranks[2*x+1])-1]
            last = sorted(w[1:])[int(ranks[2*y+1])-1]
            if (sign == '+' and first > last) or (sign == '-' and first < last):
                bad.append((x, y))
        for z, mask in enumerate(reach):
            bit = 1 << z
            for i in range(len(reach)):
                if reach[i] & bit:
                    reach[i] |= mask
        assert all(not (reach[y] >> x & 1) for x, y in bad)
    print('verified certificates for k', k, 'labelled sets', len(seen))


verify(4)
verify(5)
