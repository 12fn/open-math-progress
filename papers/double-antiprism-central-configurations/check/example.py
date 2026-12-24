"""The example of the README: six equal masses, n = 2. Pull towards the centre divided by the distance, for each kind of
mass and direction, computed from the coordinates. Standard library only."""
from math import sqrt


def pulls(a, b):
    q = [(a, 0, 0), (-a, 0, 0), (0, 1, b), (0, -1, b), (0, 1, -b), (0, -1, -b)]

    def pull(i, axis):
        s = 0.0
        for j, x in enumerate(q):
            if j != i:
                s += (q[i][axis] - x[axis]) / sqrt(sum((u - v) ** 2 for u, v in zip(q[i], x))) ** 3
        return s / q[i][axis]
    return pull(0, 0), pull(2, 1), pull(2, 2)


for name, a, b in (("square root of 2", sqrt(2), 1.0), ("1.2", 1.2, 1.0)):
    m, h, v = pulls(a, b)
    print(f"middle radius {name}, height 1: middle mass {m:.5f}, upper mass horizontally {h:.5f}, vertically {v:.5f}")
    if (max(m, h, v) - min(m, h, v) < 1e-12) != (a == sqrt(2)):
        raise SystemExit("FAILED")
print("EXAMPLE: the first shape is central, the second is not")
