# symmetric high-precision M_N vs closed rule, N up to Nmax, all residues
import sys
from hg import *
k=int(sys.argv[1]); Nmax=int(sys.argv[2]); dps=int(sys.argv[3])
D=1<<k.bit_length()
for N in range(max(k,3),Nmax+1):
    mp.mp.dps=dps
    s,arg=sym_max(N,k,grid=150 if N<60 else 300,dps=dps)
    C,pred,b,a=rule(k,N)
    diff=s-C
    print(k,N,N%(2*D),'M_N=',mp.nstr(s,20),'M-C=',mp.nstr(diff,8),'pred=',mp.nstr(pred,8),'b=',b,'ratio=',mp.nstr(diff/pred,8),'arg=',mp.nstr(arg[0],6),mp.nstr(arg[1],6),flush=True)
