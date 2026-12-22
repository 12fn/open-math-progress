"""Optional discovery. Complementary pairs with two independent orientations."""

from inspectg import *
from itertools import combinations
from ortools.sat.python import cp_model as cp
import json, os


def solve(A, b, g, seconds):
    f = f"cert/10-6-5-{b}-g{g}.json"
    if os.path.isfile(f):
        return
    m = cp.CpModel()
    T = list(combinations(range(1, 10), 4))
    X, Y = [[m.new_bool_var("") for _ in T] for _ in range(2)]
    r = b // 2
    l = (4 * r - 6) // 9
    for Z in X, Y:
        m.add(sum(Z) == r)
        for i in range(1, 10):
            m.add(sum(z for z, t in zip(Z, T) if i in t) == l + A[0][i])
    for i, j in combinations(range(1, 10), 2):
        m.add(
            sum(x + y for x, y, t in zip(X, Y, T) if i in t and j in t)
            == 3 * l - r + A[0][i] + A[0][j] + A[i][j]
        )
    s = cp.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = seconds
    state = s.solve(m)
    print(g, b, s.status_name(state), round(s.wall_time, 3), flush=True)
    if state in (cp.OPTIMAL, cp.FEASIBLE):
        json.dump(
            [[0, *t] for t, x in zip(T, X) if s.value(x)]
            + [sorted(set(range(1, 10)) - set(t)) for t, y in zip(T, Y) if s.value(y)],
            open(f, "w"),
        )


if __name__ == "__main__":
    for seconds in [1, 8, 40]:
        for g, A in enumerate(extract(10, 6), 1):
            b = (
                84
                if g == 38
                else 66
                if g == 39
                else 48
                if g in [40, 41, 42, 43, 44, 52, 63]
                else 30
            )
            solve(A, b, g, seconds)
