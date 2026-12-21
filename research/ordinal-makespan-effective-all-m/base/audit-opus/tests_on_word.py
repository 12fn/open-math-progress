# Evaluate the claimed optimal word on every lower-bound test (each packs in m unit bins):
# loads must be <= R; equality shows tightness.
import lower_check as L  # re-runs lower check (fast enough)
from upper_check import caps
from fractions import Fraction as F
def word(m,n):
    C=[0]*m; w=[]
    for k in range(1,n+1):
        for i in range(m):
            if C[i]<caps[m][i](k): C[i]+=1; w.append(i); break
    return w
for m,T,R in ((4,L.T4,F(49,34)),(5,L.T,F(73,50))):
    w=word(m,L.N); mx=F(0)
    for name,b in T:
        loads=[F(0)]*m; j=0
        for c,s in b:
            for _ in range(c): loads[w[j]]+=s; j+=1
        assert max(loads)<=R,(m,name,max(loads)); mx=max(mx,max(loads))
        if max(loads)==R: print(m,'tight on',name)
    print(m,'max load over tests',mx,'<= R',R)
