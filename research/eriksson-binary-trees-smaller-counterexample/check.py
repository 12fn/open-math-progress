"""Independent exhaustive test on the 19-vertex example. Python standard library."""
from collections import Counter
from itertools import combinations_with_replacement

# Vertex 0 is the root. Entries give the parents of vertices 1 through 18.
# Internal vertices are 0,...,8. Vertices 9 and 10 are the two side leaves.
PARENTS = (0, 1, 2, 2, 3, 3, 4, 4, 0, 1, 5, 5, 6, 6, 7, 7, 8, 8)
A = (14, 0, 1, 3)
B = (6, 0, 3, 9)
Z = (18, 0, 0, 0)


def column(word):
    out = [0, 0, 0, 0]
    for child, parent in enumerate(PARENTS, 1):
        out[2 * ((word >> parent) & 1) + ((word >> child) & 1)] += 1
    return tuple(out)


def plus(*cols):
    return tuple(map(sum, zip(*cols)))


def main():
    if not __debug__:
        raise SystemExit('run without -O')
    assert len(PARENTS) == 18
    assert all(0 <= p < c for c, p in enumerate(PARENTS, 1))
    assert Counter(PARENTS) == {p: 2 for p in range(9)}
    counts = Counter(map(column, range(2**19)))
    print(sum(counts.values()), 'labelings,', len(counts), 'distinct columns')
    assert len(counts) == 488
    assert counts[A] and counts[B] and counts[Z]
    assert plus(A, A, A) == plus(B, Z, Z)
    pairs = [p for p in combinations_with_replacement(sorted(counts), 2)
             if plus(*p) == plus(A, A)]
    assert pairs == [(A, A)]
    print('Square fiber', pairs)
    # All coordinates are nonnegative, so this pruning preserves the fiber.
    target = plus(A, A, A)
    possible = sorted(c for c in counts if all(i <= j for i, j in zip(c, target)))
    fiber = [p for p in combinations_with_replacement(possible, 3) if plus(*p) == target]
    assert fiber == [(B, Z, Z), ((8, 0, 2, 8), (16, 0, 1, 1), Z), (A, A, A)]
    print('Cubic fiber', target)
    for p in fiber:
        print(p)
    print('Verified that the cube is isolated under quadratic moves.')


if __name__ == '__main__':
    main()
