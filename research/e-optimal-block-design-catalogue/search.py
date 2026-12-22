"""Optional discovery only. No dependency of the checker."""

from inspectg import extract
from itertools import combinations
from ortools.sat.python import cp_model
from collections import Counter
import json, os


def solve(v, k, b, A, perm, filename, limit=5):
    if os.path.exists(filename):
        return True
    m = cp_model.CpModel()
    L = []
    start = set()
    for B in combinations(range(v), k):
        if B in start:
            continue
        O = []
        while B not in start:
            start.add(B)
            O.append(B)
            B = tuple(sorted(perm[x] for x in B))
        L.append(O)
    lam = b * k * (k - 1) // (v * (v - 1))
    Z = [m.new_bool_var("") for _ in L]
    C = [Counter(e for B in O for e in combinations(B, 2)) for O in L]
    for i, j in combinations(range(v), 2):
        m.add(sum(z * c[i, j] for z, c in zip(Z, C) if c[i, j]) == A[i][j] + lam)
    s = cp_model.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = limit
    status = s.solve(m)
    print(filename, s.status_name(status), round(s.wall_time, 3), flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        json.dump(
            [B for z, O in zip(Z, L) if s.value(z) for B in O], open(filename, "w")
        )
        return True


if __name__ == "__main__":
    for v, k, b, t in [
        (10, 5, 18, 9),
        (12, 5, 132, 11),
        (13, 5, 39, 13),
        (14, 5, 182, 13),
        (14, 6, 91, 13),
        (14, 7, 26, 13),
    ]:
        solve(
            v,
            k,
            b,
            [[0] * v] * v,
            [(i + 1) % t if i < t else i for i in range(v)],
            f"cert/bibd-{v}-{k}.json",
        )
    for p in [
        [(i + 6) % 12 for i in range(12)],
        [(7 - i) % 12 for i in range(12)],
        list(range(12)),
    ]:
        if solve(12, 5, 120, list(extract(12, 2))[1], p, "cert/12-2-5-120-g2.json", 15):
            break
