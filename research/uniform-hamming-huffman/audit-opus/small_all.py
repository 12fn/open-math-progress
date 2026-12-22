"""For every N in lo..hi: the relaxation (any number of lengths) versus the two-length optimum, by first level s;
where the relaxation is below it, decide exactly with CP-SAT whether some code beats the two-length optimum."""
import sys
from bounds import two
from relax_table import LBs
from ilp import solve
lo,hi=map(int,sys.argv[1:3])
for N in range(lo,hi+1):
    t,p=two(N); L=LBs(N); bad=[s for s,v in L.items() if v<t]
    r={s:solve(N,s,t-1,900,8)[0] for s in bad}
    print(N,t,p,'relax>=two for all other s; exact:',r,flush=True)
