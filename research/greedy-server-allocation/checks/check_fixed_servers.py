"""Section 9: M = 3, C = 7, workloads (1-1/N^2, 2, 2). Greedy with every choice at ties, exact integers.
(1,3,3) beats every greedy end for N = 16..40, 60, 100, 160, 240 and none for N = 3..15. A test, not the proof."""
import sys,math
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def weights(r, c, N):              # integer weights; every workload carries the same factor 12 N^2
    v = [1]
    for k in range(1, N+1):
        assert r*12 % min(k, c) == 0
        v.append(v[-1]*(r*12//min(k, c)))
    return v
def TH(rho, c, N):                 # throughput divided by 12 N^2
    x, y, z = (weights(r, k, N) for r, k in zip(rho, c))
    p = [sum(x[j]*y[n-j] for j in range(n+1)) for n in range(N+1)]
    G = lambda n: sum(p[j]*z[n-j] for j in range(n+1))
    return F(G(N-1), G(N))
beaten = []
for N in list(range(3, 41))+[60, 100, 160, 240]:
    rho = (N*N-1, 2*N*N, 2*N*N); S = {(1, 1, 1)}
    while sum(next(iter(S))) < 7:
        new = set()
        for c in S:
            opts = [tuple(x+(i == j) for j, x in enumerate(c)) for i in range(3)]
            val = [TH(rho, o, N) for o in opts]; m = max(val)
            new |= {o for o, v in zip(opts, val) if v == m}
        S = new
    best = TH(rho, (1, 3, 3), N); loss = [1-TH(rho, c, N)/best for c in S]
    if all(l > 0 for l in loss):
        beaten.append(N); assert S == {(2, 3, 2), (2, 2, 3)}, (N, S)
        if N >= 60: assert math.isfinite(float(loss[0])) and abs(float(loss[0])*N*N-1) < 1e-3, (N, float(loss[0])*N*N)
    else: assert not any(l > 0 for l in loss)
assert beaten == list(range(16, 41))+[60, 100, 160, 240], beaten
gap = float(TH((N*N-1, 2*N*N, 2*N*N), (2, 2, 2), N)-TH((N*N-1, 2*N*N, 2*N*N), (1, 3, 2), N))*12*N*N*N*N
assert N == 240 and abs(gap-0.5747) < 5e-5, gap      # the limit is 5/9
print("N^2 (TH(2,2,2)-TH(1,3,2)) at N = 240:", round(gap, 4))
print("greedy is beaten by (1,3,3) at N =", beaten); print("CHECK PASSED")
