from mydp import *
from math import ceil
from t_misc import rowlist
rng = random.Random(11); n_ok = 0
for trial in range(60):
    k = rng.choice([2, 3, 4]); n = rng.randint(1, 4); M = rng.choice([2, 3, 5])
    rows = [tuple(sorted(F(rng.randint(0, 30), 30) for _ in range(k-1))) for _ in range(n)]
    up = [tuple(F(ceil(x*M), M) for x in r) for r in rows]
    U, _, a = rowlist(k, rows); Ub, _, ab = rowlist(k, up)
    assert all(0 <= y-x <= F(n, M) for x, y in zip(a, ab))
    D, Db = 1+prophet_state(k, U), 1+prophet_state(k, Ub)
    assert Db >= D
    assert sum(ab)/Db <= sum(a)/D + F(k*n, M)
    n_ok += 1
print("T7 grid rounding (eq 10 ingredients):", n_ok, "arrays pass")
