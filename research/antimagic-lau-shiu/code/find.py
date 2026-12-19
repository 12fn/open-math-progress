#!/usr/bin/env python3
"""CP-SAT search for a local antimagic 3-colouring of a(bP2 v O_m) with given copy types.
Usage: find.py a b m types(e.g. 01 or 0001) timelimit [out.json] [c0 c1 c2]"""
import sys, json, time
from ortools.sat.python import cp_model
a, b, m = map(int, sys.argv[1:4]); types = [int(ch) for ch in sys.argv[4]]; tl = float(sys.argv[5])
outf = sys.argv[6] if len(sys.argv) > 6 else None
fixed = list(map(int, sys.argv[7:10])) if len(sys.argv) > 9 else None
assert len(types) == a
q = a*b*(2*m+1); md = cp_model.CpModel(); allv = []; lab = {}
def L(k):
    v = md.NewIntVar(1, q, k); lab[k] = v; allv.append(v); return v
col = [md.NewIntVar(1, q*max(2*b, m+1), f"col{k}") for k in range(3)]
if fixed:
    for k in range(3): md.Add(col[k] == fixed[k])
md.AddAllDifferent(col)
for c in range(a):
    t = types[c]; o = [k for k in range(3) if k != t]
    pe = [L(f"{c},u,{i},{c},v,{i}") for i in range(b)]
    su = [[L(f"{c},u,{i},{c},x,{j}") for j in range(m)] for i in range(b)]
    sv = [[L(f"{c},v,{i},{c},x,{j}") for j in range(m)] for i in range(b)]
    for i in range(b):
        md.Add(pe[i]+sum(su[i]) == col[o[0]]); md.Add(pe[i]+sum(sv[i]) == col[o[1]])
    for j in range(m): md.Add(sum(su[i][j]+sv[i][j] for i in range(b)) == col[t])
    for i in range(b-1): md.Add(pe[i] < pe[i+1])
md.AddAllDifferent(allv)
s = cp_model.CpSolver(); s.parameters.num_workers = 4; s.parameters.max_time_in_seconds = tl
t0 = time.time(); st = s.Solve(md)
print(a, b, m, types, fixed, s.StatusName(st), f"{time.time()-t0:.1f}s", flush=True)
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and outf:
    json.dump({"a": a, "b": b, "m": m, "labels": {k: s.Value(v) for k, v in lab.items()}}, open(outf, "w"))
