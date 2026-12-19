#!/usr/bin/env python3
"""Generic CP-SAT search (no structural assumptions): local antimagic labelling of a(bP2 v O_m) with at most k colours.
Usage: findk.py a b m k timelimit [out.json]"""
import sys, json, time
from ortools.sat.python import cp_model
a, b, m, k = map(int, sys.argv[1:5]); tl = float(sys.argv[5]); outf = sys.argv[6] if len(sys.argv) > 6 else None
q = a*b*(2*m+1); md = cp_model.CpModel(); lab = {}; inc = {}; E = []
for c in range(a):
    for i in range(b):
        E.append(((c,'u',i),(c,'v',i)))
        for j in range(m): E.append(((c,'u',i),(c,'x',j))); E.append(((c,'v',i),(c,'x',j)))
for e in E:
    v = md.NewIntVar(1, q, ""); lab[",".join(str(t) for w in e for t in w)] = v
    for w in e: inc.setdefault(w, []).append(v)
md.AddAllDifferent(list(lab.values()))
M = q*max(2*b, m+1)
col = [md.NewIntVar(1, M, "") for _ in range(k)]
for t in range(k-1): md.Add(col[t] < col[t+1])
idx = {}
for w, vs in inc.items():
    idx[w] = md.NewIntVar(0, k-1, ""); s = md.NewIntVar(1, M, ""); md.Add(s == sum(vs)); md.AddElement(idx[w], col, s)
for (p, r) in E: md.Add(idx[p] != idx[r])
s = cp_model.CpSolver(); s.parameters.num_workers = 4; s.parameters.max_time_in_seconds = tl
t0 = time.time(); st = s.Solve(md)
print("generic", a, b, m, "k=", k, s.StatusName(st), f"{time.time()-t0:.1f}s", flush=True)
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and outf:
    json.dump({"a": a, "b": b, "m": m, "labels": {kk: s.Value(v) for kk, v in lab.items()}}, open(outf, "w"))
