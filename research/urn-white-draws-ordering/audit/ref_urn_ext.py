# Referee extension: shorter invariant 0<=a, 0<=b, w*a<=1, r*b<=1 on the whole range n<=R+W (no n<=min(R,W)).
from fractions import Fraction as Fr
from ref_urn_core import E
g=[Fr(0),Fr(1,9),Fr(1,2),Fr(6,7),Fr(1)]
c=0; big=Fr(0)
for n in range(1,12):
    for R in range(0,9):
        for W in range(0,9):
            if R+W<n: continue
            for r in g:
                for w in g:
                    e=E(n,R,W,r,w); a=E(n,R,W+1,r,w)-e; b=e-E(n,R+1,W,r,w); c+=1
                    assert a>=0 and b>=0 and w*a<=1 and r*b<=1; big=max(big,a)
            for x in g:
                for i in range(4):
                    assert E(n,R,W,g[i],x)<=E(n,R,W,g[i+1],x) and E(n,R,W,x,g[i])>=E(n,R,W,x,g[i+1])
print("cases",c,"all pass; largest a seen",big,"(so a<=1 itself can fail; w*a<=1 is the right bound)")
