# when is E(n,R,W+1)=E(n,R,W) or E_{r,w}=E_{0,1} outside n<=min(R,W)?  (R,W>=1, 1<=n<=R+W)
from fractions import Fraction as Fr
from ref_urn_core import E
g=[Fr(0),Fr(1,3),Fr(1)]
eq28=set();eqc=set()
for n in range(1,10):
  for R in range(1,9):
    for W in range(1,9):
      if n>R+W: continue
      for r in g:
        for w in g:
          e=E(n,R,W,r,w)
          if e==E(n,R,W+1,r,w): eq28.add((n,R,W,str(r),str(w)))
          if n>=2 and (r,w)!=(0,1) and e==E(n,R,W,Fr(0),Fr(1)): eqc.add((n,R,W,str(r),str(w)))
print("equalities in one-ball inequality:",sorted(eq28)[:5],"in lower bound (r,w)!=(0,1), n>=2:",sorted(eqc)[:5])
