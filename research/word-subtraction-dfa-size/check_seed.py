#!/usr/bin/env python3
"""Check a finite seeded example by cyclic constraints and literal suffix play."""
from pathlib import Path
import json
import sys


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def verify(c):
    n = c['n']
    require(n == 3, "example index")
    b = 4*n - 1
    k = n*(b+1)
    seed = c["seed"]
    periods = c["columns"]
    require(len(seed) == k and set(seed) <= set("01"), "seed format")
    require(len(periods) == n, "column count")
    for i, w in enumerate(periods):
        require(len(w) == 2*(i+1)*b+1 and set(w) <= set("01"), "period format")
        require(seed[i::n] == w[:b+1] == "1"*(b+1-4*i) + "0111"*i,
                "wrong initial segment")
        for j in range(len(w)):
            require((w[j] == '1') == any(w[j-m] == '0' for m in (1,b,b+1)),
                    f"recurrence failure column {i}, bit {j}")
            if j:
                require(w[j:]+w[:j] != w, "shorter cyclic shift")

    # Literal code words. Scan every split of every prefix, without
    # assuming any block alignment, recurrence or availability of moves.
    a, z, mark = '00', '01', '10'
    moves = {mark+z*i for i in range(k) if seed[i] == '1'}
    for m in (n, n*b, k):
        moves.update(z*(m-i)+a*i for i in range(1,m+1))
    path = mark + z*(k-1) + a*(n*max(map(len,periods)))
    winning = []
    for end in range(len(path)+1):
        winning.append(any(not winning[h] and path[h:end] in moves for h in range(end)))
    for t, actual in enumerate(winning[2::2]):
        r, i = divmod(t,n)
        w = periods[i]
        require(actual == (w[r%len(w)] == "1"), f"binary outcome at {t}")


if __name__ == "__main__":
    default = Path(__file__).with_name("certificates") / "seed.json"
    try:
        verify(json.loads((Path(sys.argv[1]) if len(sys.argv) > 1 else default).read_text()))
    except (OSError, KeyError, IndexError, TypeError, ValueError) as exc:
        sys.exit(f"REJECT seed: {exc}")
    print("PASS seed: n=3, exact column periods, encoded game through a cycle of every column")
