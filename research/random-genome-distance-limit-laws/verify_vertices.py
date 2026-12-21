"""Independent exact check of certificates/vertices.tsv by successive cuts."""
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path


def groups(q):
    # Grow zero-sum-free lists. S contains all subset sums including 0.
    def visit(prefix, total, S):
        if total == 1:
            yield prefix
            return
        for r in range(prefix[-1] if prefix else 2, q):
            if q-r not in S:
                yield from visit(prefix+(r,), (total+r) % q,
                                 S | {(s+r) % q for s in S})
    return sorted(visit((), 0, {0}), key=lambda g: (len(g), g))


def cube(q):
    # Full prices in integer homogeneous coordinates, positions 0 and 1
    # hold 0 and the denominator. Each free pair starts at an endpoint.
    pairs = [(i, q+1-i) for i in range(2, q) if i < q+1-i]
    for ends in product((0, 2), repeat=len(pairs)):
        v = [0, 2] + [1]*(q-2)
        for (i, j), a in zip(pairs, ends):
            v[i], v[j] = a, 2-a
        yield tuple(v)


def cut(vertices, g):
    # vertices stores points and bit sets of tight inequalities.
    val = {v: sum(v[i] for i in g)-v[1] for v in vertices}
    out = {v: (mask << 1) | int(val[v] == 0)
           for v, mask in vertices.items() if val[v] >= 0}
    for a in vertices:
        if val[a] >= 0:
            continue
        for b in vertices:
            if val[b] <= 0:
                continue
            both = vertices[a] & vertices[b]
            if any(c != a and c != b and (mask & both) == both
                   for c, mask in vertices.items()):
                continue
            # Opposite signs and no other vertex in the common face.
            row = [val[b]*x - val[a]*y for x, y in zip(a, b)]
            scale = gcd(*row)
            v = tuple(x//scale for x in row)
            assert v not in out
            out[v] = (both << 1) | 1
    return out


def verify(q, given):
    gg = groups(q)
    assert {g for g in gg if len(g) == 2} == {
        tuple(sorted((r, q+1-r))) for r in range(2, q)}
    vertices = {v: sum(1 << r for r in range(2, q) if v[r] == 0)
                for v in cube(q)}
    for g in gg:
        if len(g) >= 3:
            vertices = cut(vertices, g)
    rows = sorted(tuple(Fraction(z, v[1]) for z in v[2:]) for v in vertices)
    assert given == rows, q
    assert (len(rows) == 1) == (q <= 3)
    for row in rows:
        assert sum(row) == Fraction(q-2, 2) and all(t >= 0 for t in row)
        assert all(sum(row[i-2] for i in g) >= 1 for g in gg)
    print(f"q={q:2d}   groups={len(gg):3d}   vertices={len(rows):2d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    got = {q: [] for q in range(2, 14)}
    for line in Path("certificates/vertices.tsv").read_text().splitlines():
        q, *row = line.split()
        got[int(q)].append(tuple(map(Fraction, row)))
    for q, given in got.items():
        verify(q, given)
    print("All vertex lists agree.")
