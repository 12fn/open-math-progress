"""Stage-one strict log-concavity and spread test beyond the certified range (d=12..)."""
import sys, time
from recur import step, clique_row
for d in map(int, sys.argv[1:]):
    N = d + 1; t = time.time()
    v, _ = step(clique_row(N), N)
    lc = all(v[k+1]**2 > v[k]*v[k+2] for k in range(N-1))
    sp = (N-1)*v[1]*v[N-1] <= N*v[0]*v[N]
    print(f"d={d} strictLC={lc} q1<=1/4:{sp} time={time.time()-t:.1f}s", flush=True)
