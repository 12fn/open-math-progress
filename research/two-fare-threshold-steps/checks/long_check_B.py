"""Program B for (1,1,2,1) and (1,1,1001,1) up to n = N; compares T_n with the values of program A in output/long_runs.txt."""
import sys,os
if not __debug__: sys.exit("refusing to run under python -O")
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here)
import dp_exact as B
from mpmath import mpf,mp
mp.dps=40
N=int(sys.argv[1]); A={}
for s in open(here+'/output/long_runs.txt'):
    k,v=s.split(':'); v=v.split(); A[(tuple(k.split()),int(v[0]))]=(mpf(v[1]),mpf(v[3]))
for raw in (('1','1','1001','1'),('1','1','2','1')):
    n=N if raw[2]=='2' else min(N,400); T,_=B.run(*raw,n)
    for m in (25,100,400,1600):
        if m<=n:
            t=mpf(T[m])/B.ONE; w=mpf(T[m]-T[m-1])/B.ONE; e=(abs(t-A[raw,m][0]),abs(w-A[raw,m][1])); assert max(e)<1e-11,e
            print(raw,m,mp.nstr(t,18),mp.nstr(w,15),"differs from A by %.0e, width %.0e"%e,flush=True)
print("AGREES")
