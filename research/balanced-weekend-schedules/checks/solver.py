"""Finds schedules with a constraint solver (needs ortools). Not part of verify.sh.
  python3 solver.py N CAP [TOTAL] [SEED] [SECONDS]
asks for a valid schedule on N teams in which no pair deviates by more than CAP slots, with total deviation at most
TOTAL if TOTAL is positive. Prints the solver's answer and the schedule, in the format of check.py. INFEASIBLE means
that the solver excludes every schedule. It gives no certificate for that.
"""
import random
import sys
from ortools.sat.python import cp_model

n, cap, total, seed, seconds = (list(map(int, sys.argv[1:])) + [0, 0, 600][len(sys.argv) - 3:])[:5]
m = n - 1
teams, slots = range(n), range(2 * m)
M = cp_model.CpModel()
home = {(i, j, t): M.NewBoolVar('') for i in teams for j in teams if i != j for t in slots}  # i at home against j
for i in teams:
    others = [j for j in teams if j != i]
    for t in slots:
        M.AddExactlyOne([home[i, j, t] for j in others] + [home[j, i, t] for j in others])
    for w in range(m):
        M.AddExactlyOne(home[i, j, t] for j in others for t in (2 * w, 2 * w + 1))
    for j in others:
        M.AddExactlyOne(home[i, j, t] for t in slots)
deviations = []
for i in teams:
    for j in range(i + 1, n):
        meet = [home[i, j, t] + home[j, i, t] for t in slots]
        M.Add(sum(meet[:m]) == 1)
        M.Add(meet[m - 1] + meet[m] <= 1)
        for a in range(m):
            for b in range(m):
                if abs(a - b) > cap:
                    M.AddBoolOr([home[i, j, a].Not(), home[j, i, m + b].Not()])
                    M.AddBoolOr([home[j, i, a].Not(), home[i, j, m + b].Not()])
        if total > 0:
            d = M.NewIntVar(0, min(cap, m - 1), '')
            shift = sum(t * (meet[m + t] - meet[t]) for t in range(m))
            M.Add(d >= shift)
            M.Add(d >= -shift)
            deviations.append(d)
if total > 0:
    M.Add(sum(deviations) <= total)
for k in range(n // 2):  # names of the teams, chosen by the last slot of the first half
    M.Add(home[k, n // 2 + k, m - 1] == 1)
if seed:
    rng = random.Random(seed)
    for key in rng.sample(sorted(home), 2 * n):
        M.AddHint(home[key], 1)
S = cp_model.CpSolver()
S.parameters.num_workers = 2
S.parameters.random_seed = seed
S.parameters.randomize_search = bool(seed)
S.parameters.max_time_in_seconds = seconds
answer = S.Solve(M)
print(f"n={n} cap={cap} total={total or 'any'}: {S.StatusName(answer)}", file=sys.stderr)
if answer in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    for i in teams:
        row = []
        for t in slots:
            row += [j + 1 for j in teams if j != i and S.Value(home[i, j, t])]
            row += [-j - 1 for j in teams if j != i and S.Value(home[j, i, t])]
        print(*row)
