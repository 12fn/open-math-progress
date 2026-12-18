# n-pile Nim, one-time pass allowed only while total >= m, normal play.
# Counts positions (sorted piles <= N, pass available) where the formula
# "P iff nim-sum == (1 if total >= m else 0)" fails.  Pass-used positions are plain Nim.
import sys, itertools
from functools import reduce
def run(n, m, N):
    W1 = {}; bad = 0; first = None
    pos = sorted(itertools.combinations_with_replacement(range(N+1), n), key=sum)
    for t in pos:
        s = sum(t); xr = reduce(lambda a, b: a ^ b, t)
        w1 = False
        for i in range(n):
            for v in range(t[i]):
                u = list(t); u[i] = v
                if not W1[tuple(sorted(u))]: w1 = True; break
            if w1: break
        if s >= m and xr == 0: w1 = True      # pass to a Nim P-position
        W1[t] = w1
        conjP = (xr == 0) if s < m else (xr == 1)
        if conjP != (not w1):
            bad += 1
            if first is None: first = (t, 'P' if not w1 else 'N')
    return bad, first
n = int(sys.argv[1]); N = int(sys.argv[2]); M = int(sys.argv[3])
for m in range(0, M+1):
    bad, first = run(n, m, N)
    print("n=%d m=%2d piles<=%d mismatches=%d %s" % (n, m, N, bad, first or ""))
