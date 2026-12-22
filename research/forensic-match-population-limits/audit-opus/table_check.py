"""Reproduce the paper's Tables 2 and 4 from my own recursion, then push u to 1."""
from engine import *
import time
D=20000
for f,Ls in ((hap,(2,3)),(geno,(2,))):
    for L in Ls:
        t=time.time(); ev=f(L); T1={m:system(f(1),m,D,1.0) for m in 'UM'}; TT={m:system(ev,m,D,1.0) for m in 'UM'}
        print(f.__name__,'L',L,'states',{m:len(T) for m,T in TT.items()},'sec',round(time.time()-t,1))
        for u in (1e-1,2.5e-2,1e-2,5e-3,1e-3,1e-4,.5,.9,.99,.999):
            q=1-u; P={m:sum(c*solve(TT[m],q)[k] for k,c in ev.items()) for m in 'UM'}
            s1=solve(T1['U'],q); s2=solve(T1['M'],q); p1=sum(c*s1[k] for k,c in f(1).items()); assert abs(sum(c*s2[k] for k,c in f(1).items())/p1-1)<1e-9; p1=p1**L
            print(f'  u={u:<7} R_U={P["U"]/p1:.4e} R_M={P["M"]/p1:.4e} M/U={P["M"]/P["U"]:.9f}')
