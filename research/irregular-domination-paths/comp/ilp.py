#!/usr/bin/env python3
"""Independent check #2: gamma_e(P_n) as a 0-1 integer program, solved to optimality by SCIP (LP-based branch
and bound) -- a different solver technology from the exhaustive C search in evd.c.

Model (raw Definition 1.1 of Mella-Pasotti, no derived reductions):
  x[v,l] = 1 iff vertex v carries label l, for v in 0..n-1, l in 0..n-1 (labels >= n cover nothing, so are useless)
  each vertex carries at most one label; each label is used at most once (labels distinct)
  every vertex w is covered: sum of x[v,l] over pairs with |v-w| = l  >= 1   (l = 0 covers v itself)
  mode z: exactly one vertex labelled 0 (Mella-Pasotti's standing assumption); mode a: 0 optional; mode i: no 0
  minimise sum x.
usage: ilp.py n [z|a|i] [threads]
"""
import sys, time
from ortools.linear_solver import pywraplp

def solve(n, mode="z", threads=3, tl=3600):
    s = pywraplp.Solver.CreateSolver("SCIP")
    s.SetNumThreads(threads)
    s.SetTimeLimit(tl * 1000)
    x = {(v, l): s.BoolVar(f"x_{v}_{l}") for v in range(n) for l in range(n)}
    for v in range(n):
        s.Add(sum(x[v, l] for l in range(n)) <= 1)
    for l in range(n):
        s.Add(sum(x[v, l] for v in range(n)) <= 1)
    for w in range(n):
        s.Add(sum(x[v, l] for v in range(n) for l in range(n) if abs(v - w) == l) >= 1)
    z0 = sum(x[v, 0] for v in range(n))
    if mode == "z":
        s.Add(z0 == 1)
    elif mode == "i":
        s.Add(z0 == 0)
    s.Minimize(sum(x.values()))
    st = s.Solve()
    lab = None
    if st in (pywraplp.Solver.OPTIMAL, pywraplp.Solver.FEASIBLE):
        lab = {v: l for (v, l), var in x.items() if var.solution_value() > 0.5}
    return st == pywraplp.Solver.OPTIMAL, round(s.Objective().Value()) if lab else None, \
        round(s.Objective().BestBound() + 1e-6 - 1e-6) if lab else None, lab

def verify(n, lab, mode):
    assert len(set(lab.values())) == len(lab)
    for w in range(n):
        assert any(abs(v - w) == l for v, l in lab.items()), w
    if mode == "z": assert 0 in lab.values()
    if mode == "i": assert 0 not in lab.values()
    return True

if __name__ == "__main__":
    n = int(sys.argv[1]); mode = sys.argv[2] if len(sys.argv) > 2 else "z"
    th = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    t = time.time()
    opt, val, bd, lab = solve(n, mode, th)
    ok = verify(n, lab, mode) if lab else False
    print(f"ilp n={n} mode={mode}: optimal={opt} value={val} bound={bd} verified={ok} {time.time()-t:.1f}s",
          [lab.get(v, '_') for v in range(n)] if lab else "")
