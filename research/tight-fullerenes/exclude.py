#!/usr/bin/env python3
"""Produce a short refutation for a triangulated disc with six 4s on its rim."""
from functools import lru_cache
from pathlib import Path
import json


def canon(d):
    return min(o[i:] + o[:i] for o in (d, d[::-1]) for i in range(len(o)))


dead = []


@lru_cache(None)
def solve(d):
    n = len(d)
    if n == 2:
        return d == (1, 1)
    k = sum(d) + 6 - 4*n
    if k < 0 or d[0] < 2:
        return False
    # Expose the triangle at the wraparound edge.
    t = (d[0]-1,) + d[1:-1] + (d[-1]-1,)
    if k and solve(canon(t + (5,))):
        return True
    for j in range(1, n-1):
        for a in range(1, d[j]):
            if solve(canon(t[:j] + (a,))) and solve(canon((d[j]-a,) + t[j+1:])):
                return True
    dead.append(d)
    return False


if __name__ == "__main__":
    if solve((4,)*6):
        raise RuntimeError("no refutation found")
    Path("cert/no22.json").write_text(json.dumps(dead, indent=None) + "\n")
