#!/usr/bin/env python3
"""Print the dual triangles, or build the small reproducible test suite."""
import json
import sys
from pathlib import Path


def faces(n):
    if n < 20 or n % 2 or n == 22:
        raise ValueError("expected 20 or an even integer at least 24")
    m = n // 2
    # Labels 1..m, with poles 0 and m+1.
    left = [(0, i + 1, i) for i in range(1, 5)] + [(0, 1, 5), (1, 6, 5)]
    yield from left
    for i in range(1, m - 5):
        yield (i, i + 1, i + 6)
        yield (i, i + 6, i + 5)
    for t in left:
        yield tuple(m + 1 - x for x in t)


def case(n):
    return {"n": n, "triangles": list(faces(n))}


if __name__ == "__main__":
    if sys.argv[1:] == ["--suite"]:
        sizes = [20, *range(24, 202, 2), 512, 2026]
        Path("cert/spheres.json").write_text(
            "[\n" + ",\n".join(json.dumps(case(n), separators=(',', ':')) for n in sizes)
            + "\n]\n")
    elif len(sys.argv) == 2:
        print(json.dumps([case(int(sys.argv[1]))]))
    else:
        sys.exit("usage: python3 construct.py N | --suite")
