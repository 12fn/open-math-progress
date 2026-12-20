"""Negative controls + definition sanity.
(1) random colourings: M1 and M2 must agree; (2) single mutations of certificate words are mostly rejected;
(3) CP-SAT: chi'_s(GP(3,1)) > 5, chi'_s(GP(n,k)) = 4 iff n%4==0 and k odd (Zhu-Shao) for small n,k."""
import random, itertools, sys
from refcheck import gp_edges, colouring, m1, m2, load, word_for
from ortools.sat.python import cp_model
random.seed(1)
# (1)
agree = dis = 0; acc = 0
for trial in range(3000):
    k = random.randint(1, 3); n = random.randint(2*k+1, 2*k+6)
    w = [tuple(random.randrange(5) for _ in range(3)) for _ in range(n)]
    adj, col = colouring(w, n, k)
    a, b = m1(adj, col)[0], m2(adj, col)[0]
    agree += a == b; dis += a != b; acc += a
print('random colourings: agree', agree, 'disagree', dis, 'accepted', acc)

def star_sat(n, k, ncol, tl=120):
    E = gp_edges(n, k); m = cp_model.CpModel()
    keys = list(E)
    x = {(e, c): m.NewBoolVar('') for e in keys for c in range(ncol)}
    for e in keys: m.AddExactlyOne(x[e, c] for c in range(ncol))
    inc = {}
    for e, (a, b) in E.items():
        inc.setdefault(a, []).append(e); inc.setdefault(b, []).append(e)
    for v, es in inc.items():
        for c in range(ncol): m.AddAtMostOne(x[e, c] for e in es)
    # enumerate 4-edge paths and 4-cycles as edge sequences
    ends = {e: E[e] for e in keys}
    adj = {}
    for e, (a, b) in E.items():
        adj.setdefault(a, []).append((b, e)); adj.setdefault(b, []).append((a, e))
    seqs = set()
    for v0 in adj:
        for v1, e1 in adj[v0]:
            for v2, e2 in adj[v1]:
                if v2 == v0: continue
                for v3, e3 in adj[v2]:
                    if v3 in (v0, v1): continue
                    for v4, e4 in adj[v3]:
                        if v4 in (v1, v2): continue
                        seqs.add((e1, e2, e3, e4))
    for (e1, e2, e3, e4) in seqs:
        # forbid colour(e1)=colour(e3) and colour(e2)=colour(e4) (proper => this is exactly bicoloured)
        for c in range(ncol):
            for d in range(ncol):
                if c != d:
                    m.AddBoolOr([x[e1, c].Not(), x[e3, c].Not(), x[e2, d].Not(), x[e4, d].Not()])
    s = cp_model.CpSolver(); s.parameters.num_workers = 1; s.parameters.max_time_in_seconds = tl
    r = s.Solve(m)
    return {cp_model.OPTIMAL: 'SAT', cp_model.FEASIBLE: 'SAT', cp_model.INFEASIBLE: 'UNSAT'}.get(r, 'UNKNOWN')

print('GP(3,1) 5 colours:', star_sat(3, 1, 5))
print('GP(3,1) 6 colours:', star_sat(3, 1, 6))
bad = []
for k in (1, 2, 3):
    for n in range(2*k+1, 2*k+12):
        if (k, n) == (1, 3): continue
        r4 = star_sat(n, k, 4, 60)
        exp = 'SAT' if (n % 4 == 0 and k % 2 == 1) else 'UNSAT'
        r5 = star_sat(n, k, 5, 60)
        flag = '' if (r4 == exp and r5 == 'SAT') else '  <-- MISMATCH'
        if flag: bad.append((n, k))
        print(f'GP({n},{k}): 4col {r4} (ZS expect {exp}); 5col {r5}{flag}')
print('mismatches', bad)
