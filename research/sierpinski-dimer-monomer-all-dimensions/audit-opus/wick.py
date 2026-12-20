"""Check representation (3): b_k = E[prod_{i<j}(1+X_i+X_j) prod_{i<k} X_i] for standard normals, N=3..6."""
import json
from itertools import combinations
cert = json.load(open("../certificate.json"))
def dfact(s): 
    if s % 2: return 0
    r = 1
    for x in range(s - 1, 0, -2): r *= x
    return r
for N in range(3, 7):
    poly = {(0,) * N: 1}
    for i, j in combinations(range(N), 2):
        new = {}
        for e, c in poly.items():
            for inc in (None, i, j):
                f = list(e)
                if inc is not None: f[inc] += 1
                f = tuple(f); new[f] = new.get(f, 0) + c
        poly = new
    row = []
    for k in range(N + 1):
        tot = 0
        for e, c in poly.items():
            p = c
            for idx, s in enumerate(e):
                p *= dfact(s + (1 if idx < k else 0))
                if not p: break
            tot += p
        row.append(tot)
    print(N, row, row == cert[str(N - 1)])
