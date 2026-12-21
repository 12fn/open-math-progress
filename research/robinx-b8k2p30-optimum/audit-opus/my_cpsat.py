"""Auditor's own CP-SAT model of B8K2P30 (built from instance_from_log.xml).

Usage: my_cpsat.py MODE TIMELIMIT   MODE in {min, le9}
  min : minimise P = max(0,B-6)+W+D, report best bound
  le9 : add P <= 9 and ask for feasibility (INFEASIBLE == LB >= 10)
"""
import sys
import xml.etree.ElementTree as ET
from itertools import combinations
from ortools.sat.python import cp_model

mode, tl = sys.argv[1], float(sys.argv[2])
r = ET.parse('instance_from_log.xml').getroot()
T = range(8)
S = range(14)
m = cp_model.CpModel()
x = {(i, j, s): m.NewBoolVar(f'x{i}{j}_{s}') for i in T for j in T if i != j for s in S}
for i in T:
    for j in T:
        if i != j:
            m.AddExactlyOne(x[i, j, s] for s in S)
for t in T:
    for s in S:
        m.AddExactlyOne([x[t, j, s] for j in T if j != t] + [x[j, t, s] for j in T if j != t])
h = {(t, s): m.NewBoolVar(f'h{t}_{s}') for t in T for s in S}
for t in T:
    for s in S:
        m.Add(h[t, s] == sum(x[t, j, s] for j in T if j != t))
# CA1 hard (all are max=0 min=0 single team single slot in this instance)
nca1 = 0
for c in r.iter('CA1'):
    assert c.get('type') == 'HARD' and c.get('max') == '0' and c.get('min') == '0'
    t, s = int(c.get('teams')), int(c.get('slots'))
    m.Add(h[t, s] == (0 if c.get('mode') == 'H' else 1))
    nca1 += 1
assert nca1 == 30
# breaks
br = []
for t in T:
    for s in range(1, 14):
        b = m.NewBoolVar('')
        # b == (h[s]==h[s-1])
        m.Add(h[t, s] + h[t, s - 1] + b >= 1)
        m.Add(h[t, s] + h[t, s - 1] - b <= 1)
        m.AddBoolOr([h[t, s], h[t, s - 1].Not(), b.Not()])
        m.AddBoolOr([h[t, s].Not(), h[t, s - 1], b.Not()])
        br.append(b)
B = sum(br)
ex = m.NewIntVar(0, 200, 'excessB')
m.Add(ex >= B - 6)
# CA3 H and A: windows of 3 games (compact -> 3 slots), at most 2
W = []
for t in T:
    for s in range(12):
        for val in (1, 0):
            w = m.NewBoolVar('')
            lits = [h[t, s + k] if val else h[t, s + k].Not() for k in range(3)]
            # w >= AND(lits)
            m.AddBoolOr([l.Not() for l in lits] + [w])
            W.append(w)
# SE1 min 3 slots between: deficit max(0, 4-|s-t|)
D = []
for i, j in combinations(T, 2):
    d = m.NewIntVar(0, 3, '')
    for s in S:
        for u in S:
            g = 4 - abs(s - u)
            if g > 0 and s != u:
                m.Add(d >= g).OnlyEnforceIf([x[i, j, s], x[j, i, u]])
    D.append(d)
P = m.NewIntVar(0, 1000, 'P')
m.Add(P == ex + sum(W) + sum(D))
if mode == 'min':
    m.Minimize(P)
elif mode.startswith('fix:'):
    sol = ET.parse(mode[4:]).getroot()
    for g in sol.iter('ScheduledMatch'):
        m.Add(x[int(g.get('home')), int(g.get('away')), int(g.get('slot'))] == 1)
    m.Minimize(P)
else:
    m.Add(P <= 9)
sv = cp_model.CpSolver()
sv.parameters.max_time_in_seconds = tl
sv.parameters.num_workers = 4
sv.parameters.log_search_progress = True
st = sv.Solve(m)
print('STATUS', sv.StatusName(st))
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    print('P', sv.Value(P), 'bound', sv.BestObjectiveBound() if mode == 'min' else None)
elif mode == 'min':
    print('bound', sv.BestObjectiveBound())
