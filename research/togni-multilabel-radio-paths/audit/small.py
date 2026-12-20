#!/usr/bin/env python3
"""Referee small cases for Togni Conjecture 1 (independent code).
(1) direct check of the cyclic upper-bound labellings f(v_i) = { s*j + (d*i mod s) } for k=3 (d=3), 4 (d=5), 6 (d=7);
(2) CP-SAT: for fixed (k,m), find n such that P_n has NO (m,k)-radio labelling with labels in {0..s*m-2}
    (span <= s*m-2). Infeasibility at n implies infeasibility at every n' >= n (restrict to a subpath).
Usage: small.py upper | small.py sat k m n [timelimit]
"""
import sys, math

def is_radio(lab, k):
    n = len(lab)
    for i in range(n):
        A = lab[i]
        if len(set(A)) != len(A): return False
        for a in A:
            for b in A:
                if a < b and b - a < k + 1: return False
        for j in range(i+1, min(n, i+k+1)):
            for a in A:
                for b in lab[j]:
                    if abs(a-b) < k + 1 - (j - i): return False
    return True

def upper():
    for k, d in ((3, 3), (4, 5), (6, 7)):
        s = math.ceil((k+1)**2/2)
        ok = True
        for m in range(1, 7):
            n = 300
            lab = [[s*j + (d*i) % s for j in range(m)] for i in range(n)]
            allv = [x for A in lab for x in A]
            span = max(allv) - min(allv)
            r = is_radio(lab, k)
            ok &= r and span == s*m - 1
            print(f"k={k} d={d} m={m} n={n}: radio={r} span={span} (s*m-1={s*m-1})")
        print("ALL OK" if ok else "FAIL")

def sat(k, m, n, tl=1500.0):
    from ortools.sat.python import cp_model
    s = math.ceil((k+1)**2/2)
    H = s*m - 1   # labels 0..H-1, span <= s*m-2
    M = cp_model.CpModel()
    x = [[M.NewBoolVar(f"x{i}_{y}") for y in range(H)] for i in range(n)]
    for i in range(n):
        M.Add(sum(x[i]) == m)
    # pairwise conflicts: L1 distance <= k
    for i in range(n):
        for y in range(H):
            for j in range(i, min(n, i+k+1)):
                for y2 in range(H):
                    if (j, y2) <= (i, y): continue
                    if (j - i) + abs(y - y2) <= k:
                        M.AddBoolOr([x[i][y].Not(), x[j][y2].Not()])
    # symmetry breaking: reflection of labels y -> H-1-y (lexicographic on first column is cheap)
    S = cp_model.CpSolver()
    S.parameters.num_workers = 1
    S.parameters.max_time_in_seconds = tl
    st = S.Solve(M)
    name = S.StatusName(st)
    print(f"k={k} m={m} n={n} H={H} (span<={H-1}): {name}  time={S.WallTime():.1f}s")
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        lab = [[y for y in range(H) if S.Value(x[i][y])] for i in range(n)]
        assert is_radio(lab, k)
        print("  witness verified radio:", lab[:min(n, 12)], "...")
    return name

if __name__ == "__main__":
    if sys.argv[1] == "upper": upper()
    else:
        k, m, n = map(int, sys.argv[2:5]); tl = float(sys.argv[5]) if len(sys.argv) > 5 else 1500.0
        sat(k, m, n, tl)
