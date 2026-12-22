"""Reversing every arc of an oriented tree can change the cost.
Raw search over all partitions into colour classes (raw.py) for one labelled
copy of every tree shape through order seven. Exact integers, no packages.
Run with python3 -B reversal.py and assertions enabled."""
from raw import orientations, raw, valid
from check import canon

assert __debug__


def flip(arcs):
    return tuple((v, u) for u, v in arcs)


T = ((0, 1), (1, 2), (1, 3), (4, 3))
print('example', T, 'cost', raw(5, T), 'reversed', raw(5, flip(T)))
assert (raw(5, T), raw(5, flip(T))) == (3, 4)
assert valid(5, T, [0, 1, 0, 2, 0])            # classes {1}, {3}, {0,2,4}
assert valid(5, flip(T), [0, 1, 2, 2, 3])      # classes {0}, {1}, {2,3}, {4}


def own(n, arcs, sinks=False):
    """Other conventions: a vertex may also use its own singleton class.
    With sinks=True the requirement applies to sinks too."""
    out = [1 << v for v in range(n)]
    adj = [0]*n
    for u, v in arcs:
        out[u] |= 1 << v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    sees = [row for v, row in enumerate(out) if sinks or row != 1 << v]
    best = [n]

    def visit(v, blocks):
        if v == n:
            if all(any(B & row == B for B in blocks) for row in sees):
                best[0] = min(best[0], len(blocks))
            return
        for i, B in enumerate(blocks):
            if not adj[v] & B:
                visit(v+1, blocks[:i] + [B | 1 << v] + blocks[i+1:])
        visit(v+1, blocks + [1 << v])

    visit(0, [])
    return best[0]


print('same example if a vertex could use its own singleton class:',
      own(5, T), 'reversed', own(5, flip(T)))
assert own(5, T) == own(5, flip(T)) == 3
P = ((1, 0), (1, 2), (3, 2), (3, 4), (4, 5))
print('path', P, 'under that convention', own(6, P), 'reversed', own(6, flip(P)))
assert (own(6, P), own(6, flip(P))) == (3, 4)
V = ((0, 1), (2, 1))
print('path', V, 'if sinks must see a class too', own(3, V, True),
      'reversed', own(3, flip(V), True))
assert (own(3, V, True), own(3, flip(V), True)) == (2, 3)

print('order, tree shapes, orientations, orientations whose cost changes,',
      'the same under the other convention')
shapes = {(): ()}
for n in range(1, 8):
    total = change = other = 0
    for E in shapes.values():
        for A in orientations(E):
            total += 1
            change += raw(n, A) != raw(n, flip(A))
            other += own(n, A) != own(n, flip(A))
    print(n, len(shapes), total, change, other)
    assert (change == 0) == (n < 5)
    shapes = {canon(n+1, E + ((i, n),)): E + ((i, n),)
              for E in shapes.values() for i in range(n)}
print('all checks passed')
