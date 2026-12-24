"""Three stations, 10 jobs, 7 machines, workloads 4825, 9999, 10000: the rule ends at (2,2,3), (1,3,3) is better by 0.71 %.
Two ways that share only the search: normalising constants (integers) and the mean-value recursion (fractions)."""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
JOBS, MACHINES, LOAD = 10, 7, (4825, 9999, 10000)
END, BETTER = (2, 2, 3), (1, 3, 3)

def by_constants(c):
    g = [1] + [0] * JOBS
    for r, m in zip(LOAD, c):
        f = [1]
        for k in range(1, JOBS + 1): f.append(F(f[-1] * r, min(k, m)))
        g = [sum(g[j] * f[n - j] for j in range(n + 1)) for n in range(JOBS + 1)]
    return F(g[JOBS - 1]) / g[JOBS]

def by_mean_values(c):
    """T(n) from the laws seen by an arriving job, which are the laws with n-1 jobs"""
    law = [[F(1)] for _ in c]
    for n in range(1, JOBS + 1):
        new = [[r * p[k - 1] / min(k, m) for k in range(1, n + 1)] for r, p, m in zip(LOAD, law, c)]
        t = n / sum(k * x for u in new for k, x in enumerate(u, 1))
        law = [[1 - t * sum(u)] + [t * x for x in u] for u in new]
    return t

def run(th):
    memo = {}
    def v(c):
        if c not in memo: memo[c] = th(c)
        return memo[c]
    c = (1, 1, 1); path = [c]; margin = None
    while sum(c) < MACHINES:
        o = sorted((tuple(x + (i == j) for j, x in enumerate(c)) for i in range(3)), key=v, reverse=True)
        assert v(o[0]) > v(o[1]), "tie"
        m = 1 - v(o[1]) / v(o[0]); margin = m if margin is None else min(margin, m)
        c = o[0]; path.append(c)
    every = [(x, y, MACHINES - x - y) for x in range(1, MACHINES - 1) for y in range(1, MACHINES - x)]
    assert len(every) == 15 and all(v(a) < v(BETTER) for a in every if a != BETTER), "the best allocation"
    return path, v(c), v(BETTER), margin

if __name__ == "__main__":
    one, two = run(by_constants), run(by_mean_values)
    assert one == two, "the two ways differ"
    path, rule, better, margin = one; loss = 1 - rule / better
    assert path == [(1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2), END], "the path of the rule"
    assert "%.4f" % (100 * loss) == "0.7102", "the loss"
    assert "%.1e" % margin == "4.2e-06", "smallest margin"
    print("path", path, "every step strict, smallest relative margin %.1e" % margin)
    print("best of all 15 allocations", BETTER, "; loss of the rule %.4f %%" % (100 * loss)); print("CHECK PASSED")
