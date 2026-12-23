"""Heuristic evidence for Theorem 4 at moderate M: local search from several starts at P_D=18/25, f=nu/sqrt(M)."""
from scan_line_heuristic import *
import time
for M in (300,1000,3000,10000):
    r=[]
    for nu in (.25,.4,1.):
        f=nu/sqrt(M); st=[]
        for al in ({2:.3,3:.5,4:.2},{3:1},{1:.05,2:.15,3:.8},{2:.6,3:.4}):
            c=Counter({s:int(a*M/s) for s,a in al.items()}); l=M-sum(s*k for s,k in c.items()); c[1]+=l; st.append(Counter({s:k for s,k in c.items() if k}))
        v,c=max(climb(x,f,.72) for x in st); r.append(c); print(M,nu,"V/M=%.6f"%(v/M),dict(c),"parts",sum(k for _,k in c),flush=True)
    print("   incomparable with nu=1:",inc(r[0],r[2]),inc(r[1],r[2]),flush=True)
