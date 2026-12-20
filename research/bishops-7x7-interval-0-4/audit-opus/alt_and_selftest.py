"""(1) Self-test: my CNF's c-literals match brute force on 300 random boards (unit propagation via assumptions).
(2) Alternative reading 'no blocking' (count all bishops on the diagonals, values must lie in [0,4], balanced): CP-SAT min."""
import random
from pysat.solvers import Solver
from sat_check import build_cnf, count_profile, SQ, ray, DIRS, N
from ortools.sat.python import cp_model

pool, b, cls, cnf, _ = build_cnf(19)
random.seed(1)
with Solver(name='cadical153', bootstrap_with=cnf.clauses) as S:
    for trial in range(300):
        p = random.random()
        occ = {s for s in SQ if random.random() < p}
        assum = [b[s] if s in occ else -b[s] for s in SQ]
        assert S.solve(assumptions=assum)
        m = set(x for x in S.get_model() if x > 0)
        prof = [sum(1 for c in cls[k] if c in m) for k in range(5)]
        assert prof == count_profile(occ)[:5], (prof, count_profile(occ))
print('selftest: CNF profile == brute force on 300 random boards')

m = cp_model.CpModel()
bv = {s: m.NewBoolVar('') for s in SQ}
t = m.NewIntVar(1, 9, 't')
ind = {k: [] for k in range(5)}
for s in SQ:
    a = sum(bv[x] for d in DIRS for x in ray(*s, d))
    for k in range(5):
        z = m.NewBoolVar('')
        m.Add(a == k).OnlyEnforceIf(z)
        m.AddImplication(z, bv[s].Not())
        ind[k].append(z)
    # every vacancy must have some k in 0..4
    m.AddBoolOr(ind[k][-1] for k in range(5)).OnlyEnforceIf(bv[s].Not())
for k in range(5):
    m.Add(sum(ind[k]) == t)
m.Minimize(sum(bv.values()))
sol = cp_model.CpSolver(); sol.parameters.num_workers = 4; sol.parameters.max_time_in_seconds = 900
st = sol.Solve(m)
print('no-blocking reading:', sol.StatusName(st), 'obj', sol.ObjectiveValue() if st in (2,4) else None, 'bound', sol.BestObjectiveBound())
if st in (2, 4):
    occ = {s for s in SQ if sol.Value(bv[s])}
    print('re-verified (no block)', count_profile(occ, block=False)[:9], len(occ))
    print('\n'.join(''.join('B' if (r,c) in occ else '.' for c in range(N)) for r in range(N)))
