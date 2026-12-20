"""Verify explicit cell lists against the free heptomino and the target L."""
from collections import Counter
from pathlib import Path
import sys


def canonical(cells):
    # Translate each of the eight isometric images into the positive quadrant.
    images = []
    for a in [1, -1]:
        for b in [1, -1]:
            for swap in [False, True]:
                t = [(a*y, b*x) if swap else (a*x, b*y) for x, y in cells]
                u = min(x for x, y in t)
                v = min(y for x, y in t)
                images.append(sorted((x-u, y-v) for x, y in t))
    return min(images)


def verify(lines):
    tile = canonical([(0,0),(1,0),(2,0),(3,0),(4,0),(1,1),(2,1)])
    target = Counter((x, y) for x in range(33) for y in range(33)
                     if x < 21 or y < 21)
    got = Counter()
    tiling = set()
    if len(lines) != 135:
        raise ValueError("expected 135 tiles")
    for i, line in enumerate(lines, 1):
        a = list(map(int, line.split()))
        if len(a) != 14:
            raise ValueError(f"bad length at {i}")
        cells = list(zip(a[::2], a[1::2]))
        if canonical(cells) != tile:
            raise ValueError(f"wrong shape at {i}")
        got.update(cells)
        tiling.add(frozenset(cells))
    if got != target:
        raise ValueError("coverage mismatch")
    return frozenset(tiling)


def transpose(tiling):
    return frozenset(frozenset((y,x) for x,y in t) for t in tiling)


def verify_all(path, first):
    lines = Path(path).read_text().splitlines()
    if len(lines) != 24 * 135:
        raise ValueError("expected 24 blocks of 135 tiles")
    found = [verify(lines[k:k+135]) for k in range(0,len(lines),135)]
    if len(set(found)) != 24:
        raise ValueError("repeated tiling")
    if first not in found:
        raise ValueError("missing witness")
    for t in found:
        if transpose(t)==t or transpose(t) not in found:
            raise ValueError("expected distinct transpose partner")
    return found


if __name__ == "__main__":
    if len(sys.argv)>3:
        raise ValueError("usage: python3 check_tiles.py [witness [all]]")
    witness = verify(Path(sys.argv[1] if len(sys.argv)>1 else
                          "cert/tiles.txt").read_text().splitlines())
    print("OK, 135 congruent tiles, 945 cells covered once")
    verify_all(sys.argv[2] if len(sys.argv)>2 else "cert/all.txt", witness)
    print("OK, 24 distinct tilings in 12 transpose pairs")
