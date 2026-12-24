"""Search for the multipliers in check/k3.json. Needs numpy and scipy (HiGHS). Usage: search/k3.py OUTPUT
The solver is only used to propose multipliers. check/k3.py does not trust it."""
import json
import os
import sys
from itertools import combinations
from math import comb

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "check"))
from k3 import K, UNIT, bounds, dual, fix, further, program, verify  # noqa: E402


def solve(P, low, high):
    rows, goal, _ = P
    I = [q for q, (row, _) in enumerate(rows) for _ in row]
    J = [j for row, _ in rows for j, _ in row]
    V = [a for row, _ in rows for _, a in row]
    M = csr_matrix((V, (I, J)), shape=(len(rows), len(goal)))
    res = linprog([-g for g in goal], A_ub=M, b_ub=[b for _, b in rows], bounds=list(zip(low, high)), method="highs")
    assert res.status == 0, res.message
    y = [(q, round(-t * UNIT)) for q, t in enumerate(res.ineqlin.marginals)]
    y = [(q, t) for q, t in y if t > 0]
    return y, dual(rows, goal, low, high, y)


def node(S, edges, n, al):
    for kind in "ab":
        P = program(S, edges, kind == "b")
        low, high = bounds(P)
        assert fix(P[0], low, high)
        y, value = solve(P, low, high)
        if value < UNIT * al:
            break
    else:
        raise SystemExit("the linear programs are not enough here")
    return ["a", y] if kind == "a" else ["b", y, [node(S, e, n, al) for e in further(S, edges, n)]]


out = {}
for n in range(8, 13):
    S = [sum(1 << i for i in c) for c in combinations(range(n), K)]
    first = ((1 << K) - 1, ((1 << K) - 1) << K)
    tree = [node(S, e, n, comb(n - 1, K - 1)) for e in further(S, [first], n)]
    out[n] = json.loads(json.dumps(tree))
    print(n, verify(n, out[n]), flush=True)
json.dump(out, open(sys.argv[1], "w"), separators=(",", ":"))
