"""Standalone verifier. Python 3 standard library, no imports from this project."""
import json
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def z4(data):
    require(type(data) is list and len(data) == 41, "need Z4 times 0 through 40")
    count = 0
    # Unshifted sparse dictionary, evolved by distributing contributions forward.
    expected = {(0, 0): 1}
    for t, square in enumerate(data):
        side = 2*t + 1
        require(type(square) is list and len(square) == side, "bad Z4 square")
        given = {}
        for m, line in enumerate(square):
            require(type(line) is str and len(line) == side and set(line) <= set("0123"),
                    "bad Z4 line")
            for n, symbol in enumerate(line):
                count += 1
                if symbol != "0":
                    given[m-t, n-t] = int(symbol)
        require(given == expected, f"Z4 diagram differs at time {t}")
        nxt = {}
        for (i, j), a in expected.items():
            for dx, dy in ((0, 0), (1, 0), (0, -1)):
                dest = i - dx, j - dy
                nxt[dest] = (nxt.get(dest, 0) + a) % 4
        expected = {x: a for x, a in nxt.items() if a}
    require(count == 91881, "wrong Z4 cell count")
    return count


def compose(f, g):
    return tuple(f[y] for y in g)


def s3x2(data):
    require(type(data) is list and len(data) == 101, "need S3xS3 times 0 through 100")
    identity = (0, 1, 2)
    tau = (1, 0, 2)
    previous = {}
    for t, row in enumerate(data):
        require(type(row) is list, "bad S3xS3 row")
        cells = {}
        for rec in row:
            require(type(rec) is list and len(rec) == 4, "bad S3xS3 record")
            u, i, j, a = rec
            require(all(type(x) is int for x in (u, i, j)) and u in (0, 1), "bad address")
            require(type(a) is str and sorted(a) == list("012") and a != "012",
                    "bad nonidentity permutation")
            require((u, i, j) not in cells, "duplicate site")
            cells[u, i, j] = tuple(map(int, a))
        if t == 0:
            require(cells == {(0, 0, 0): (2, 1, 0), (1, 1, -1): (1, 2, 0)}, "wrong seed")
        else:
            # Check every possible nonidentity output, including spurious entries.
            sites = set(cells)
            for _, i, j in previous:
                sites.update(((0, i-1, j), (1, i, j+1)))
            for u, i, j in sites:
                if u == 0:
                    g = previous.get((1, i+1, j), identity)
                    actual = compose(tau, compose(g, tau))
                else:
                    actual = previous.get((0, i, j-1), identity)
                require(cells.get((u, i, j), identity) == actual,
                        f"S3xS3 diagram differs at time {t}")
        previous = cells
    return len(data)


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("certificates")
    try:
        for name, check in [("z4", z4), ("s3x2", s3x2)]:
            n = check(json.loads((root/(name+".json")).read_text(encoding="ascii")))
            print("PASS", name, n, "cells" if name == "z4" else "whole sparse rows")
    except (ValueError, OSError) as err:
        print("REJECT", err, file=sys.stderr)
        sys.exit(1)
