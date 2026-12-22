"""Optional solver runs. Needs OR-tools (CP-SAT). Written by the page builder. No proof uses these runs, and the solver
gives no certificate that could be checked separately.
  python3 checks/solver.py cells       the cells that the recursion in refinements.py leaves open, for 37..52, 70 and 71 symbols
  python3 checks/solver.py 64 63 ...   71 symbols with exactly 64, 63, ... of them at level 7, total <= 523
sym[l,v]: node v of level l is a symbol. use[l,v]: some symbol lies at or below it. A symbol forbids use at its neighbours
and below itself. At the last level T, t[p] says that one symbol lies below p: siblings conflict, and choosing the last bits
by parity makes all choices compatible."""
import sys, time
from ortools.sat.python import cp_model
from refinements import two_lengths

def solve(N, T, most, s, a, seconds=1500, workers=6):
    m = cp_model.CpModel(); new = lambda: m.NewBoolVar('')
    sym = {(l, v): new() for l in range(s, T) for v in range(2**l)}
    use = {k: new() for k in sym}
    t = [new() for _ in range(2**(T-1))]
    for (l, v), x in sym.items():
        u = use[l, v]
        below = [use[l+1, 2*v], use[l+1, 2*v+1]] if l < T-1 else [t[v]]
        m.AddBoolOr([u.Not(), x] + below); m.AddImplication(x, u)
        for c in below: m.AddImplication(c, u); m.AddImplication(x, c.Not())
        for i in range(l): m.AddImplication(x, use[l, v ^ (1 << i)].Not())
    m.Add(sum(sym.values()) + sum(t) == N)
    m.Add(sym[s, 0] == 1)                                 # flipping coordinates is a symmetry
    m.Add(sum(sym[s, v] for v in range(2**s)) == a)
    m.Add(sum(l*x for (l, v), x in sym.items()) + T*sum(t) <= most)
    S = cp_model.CpSolver(); S.parameters.max_time_in_seconds = seconds; S.parameters.num_workers = workers
    return S.StatusName(S.Solve(m))

if __name__ == '__main__':
    if sys.argv[1:] == ['cells']:
        jobs = [(N, 5, 1, 8) for N in range(37, 53)] + [(70, 6, 1, 9), (71, 6, 1, 9), (37, 6, 26, 9), (39, 6, 16, 9), (39, 6, 26, 9),
                (70, 7, 57, 10), (71, 7, 56, 10), (71, 7, 57, 10)]
    else:
        jobs = [(71, 7, int(a), 10) for a in sys.argv[1:]]
    for N, s, a, T in jobs:
        most = 523 if N == 71 else two_lengths(N) - 1
        t0 = time.time()
        print(f'{N} symbols, {a} at first level {s}, lengths <= {T}, total <= {most}:', solve(N, T, most, s, a),
              f'{time.time()-t0:.1f} s', flush=True)
