# Independent distance-weight LP: if min sum_i w_i < 0 subject to every k-allowed triangle having
# nonneg weight, then no STS(v) has a cyclic k-good ordering (each distance has exactly v pairs).
import sys
from scipy.optimize import linprog
def lpbound(v,k):
    H=v//2; rows=[]
    for a in range(1,v//3+1):
        for b in range(a,(v-a)//2+1):
            c=v-a-b
            if c<b or a+b<k: continue
            d=min(c,v-c); r=[0]*H
            for x in (a,b,d): r[x-1]-=1
            rows.append(r)
    res=linprog([1]*H,A_ub=rows,b_ub=[0]*len(rows),bounds=[(-1,1)]*H,method='highs')
    return res.fun
for v in map(int,sys.argv[1:]):
    U=(5*v+19)//18
    # smallest k with LP negative
    k=3
    while lpbound(v,k)>-1e-9: k+=1
    print(f'v={v}: LP excludes k={k} (LP bound L_c<={k-1}); U(v)={U}',flush=True)
