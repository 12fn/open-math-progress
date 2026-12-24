"""The table up to order 180. For every non-cyclic finite abelian group of order <= 180 either check a diagram that has it
(exactly: connected interlace graph, Smith form) or check that it is one of the groups excluded by the theorems.
Reads check/logs/orbits180.log, the output of orbits.cpp, as a list of claims; nothing in it is trusted."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", ".."))
from critgroups import connected, interlace, plus_one, smith  # noqa: E402

LIMIT = 180


def groups(limit):
    """Invariant factors d1 | d2 | ... with product <= limit and at least two factors > 1."""
    def go(last, prod, fac):
        if len(fac) >= 2:
            yield fac
        d = last if last > 1 else 2
        while prod * d <= limit:
            if d % last == 0:
                yield from go(d, prod * d, fac + (d,))
            d += 1
    return set(go(1, 1, ()))


def excluded(g):
    return set(g) in ({3}, {5}) or (len(g) >= 3 and set(g[:-1]) == {3} and g[-1] == 6)


def run():
    claims = {}
    for line in open(os.path.join(here, "..", "logs", "orbits180.log"), encoding="utf-8"):
        if line.startswith("FOUND"):
            name, word = line[5:].split(":")
            claims[tuple(map(int, name.split(",")))] = [int(x) for x in word.split(".")]
    missing, ok, largest = [], True, 0
    for g in sorted(groups(LIMIT)):
        if g in claims:
            A = interlace(claims[g])
            largest = max(largest, len(A))
            ok &= connected(A) and smith(plus_one(A)) == g and not excluded(g)
        else:
            missing.append(g)
            ok &= excluded(g)
    print(f"  {len(groups(LIMIT))} non-cyclic groups of order <= {LIMIT}: {len(claims)} with a checked diagram "
          f"(at most {largest} chords), missing: {missing}")
    return ok


if __name__ == "__main__":
    print("ok" if run() else "FAIL")
