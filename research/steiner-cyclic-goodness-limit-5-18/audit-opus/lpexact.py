from fractions import Fraction as F
from scipy.optimize import linprog
import sys
for v,k in [(19,7),(21,7),(25,9),(27,9),(31,10),(33,11)]:
    H=v//2; tri=[]
    for a in range(1,v//3+1):
        for b in range(a,(v-a)//2+1):
            c=v-a-b
            if c<b or a+b<k: continue
            tri.append((a,b,min(c,v-c)))
    rows=[[-(x==i+1)-(y==i+1)-(z==i+1) for i in range(H)] for x,y,z in tri]
    r=linprog([1]*H,A_ub=rows,b_ub=[0]*len(rows),bounds=[(-1,1)]*H,method='highs')
    w=[F(x).limit_denominator(1000) for x in r.x]
    ok=all(w[x-1]+w[y-1]+w[z-1]>=0 for x,y,z in tri); S=sum(w)
    print(v,k,'exact certificate valid:',ok and S<0,'sum=',S,'w=',[str(x) for x in w])
