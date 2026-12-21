import sys
from hg import *
ks=eval(sys.argv[1]); Ns=eval(sys.argv[2])
for k in ks:
  for N in Ns:
    if N<k: continue
    mp.mp.dps=30
    s,_=sym_max(N,k,grid=150,dps=30)
    g=general_max_ALS2(N,k,starts=12,seed=N)
    print(k,N,'sym=',mp.nstr(s,16),'ALS=',repr(g),'ALS-sym=',float(g-s),flush=True)
