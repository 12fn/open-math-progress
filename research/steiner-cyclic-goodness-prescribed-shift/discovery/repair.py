"""Repair the ordinary endpoint exception for t=5 or 6 via a colored exact cover."""
import sys
from itertools import combinations
import pycosat
from patch import labels
sys.path.insert(0,'.')
import fifteen as f
from check9 import finite

def run(t,lim=5000000):
 assert t in (5,6)
 s=6*t+5;v=3*s
 N=7*t+7
 R=f.params(s)
 u,X,Y,M,J,L=f.mid(0,*divmod(t,2))
 ordinary=[f.f.midrow(j,u,X,Y,M) for j in range(2*u+1) if j not in J]
 L=[(a,b,a+b) for a,b in ordinary]+[tuple(r) for r in L]
 W=list(f.f.colored(R,f.pool(R,t),s,pow(6,-1,s)))
 def keys(r):
  x,y,z,c=r
  return [(x,c),(y,(c+x)%s),(z,(c if x+y==z else c-z)%s)]
 for nd in range(0,4):
  for d0 in combinations(range(2,t),nd):
   d={1,t}|set(d0)
   rem=set(range(N-1,v//2+1))
   def rec(l):
    if not l:yield [];return
    x=l[0]
    for y in sorted(rem):
     z=min(x+y,v-x-y)
     if z not in rem or z<=y:continue
     rem.difference_update([y,z])
     for r in rec(l[1:]):yield [(x,y,z)]+r
     rem.update([y,z])
   for B in rec(sorted(set(range(1,t+1))-d,reverse=True)):
    WW=[r for r in W if min(r[:2]) not in d]
    I={(x,i) for x in d|rem for i in range(s)}
    for a in WW:I.difference_update(keys(a))
    if len(I)!=3*s*len(d):continue
    print(t,d,rem,flush=True)
    idx={x:[] for x in I}
    V=[None]
    for x,y,z in labels(v,sorted(d|rem)):
     if x not in d:continue
     for m in range(2):
      if m:x,y=y,x
      for c in range(s):
       r=(x,y,z,c);K=keys(r)
       if len(set(K))!=3 or any(a not in I for a in K):continue
       for k in K:idx[k].append(len(V))
       V.append(r)
    if any(not A for A in idx.values()):continue
    clauses=[]
    for A in idx.values():
     clauses.append(A)
     clauses.extend([-a,-b] for a,b in combinations(A,2))
    ans=pycosat.solve(clauses,prop_limit=lim)
    if type(ans)==list:
     print('SUCCESS',d,B,flush=True)
     Z=WW+[V[i] for i in ans if i>0]
     finite(v,s,[(x,y) for x,y,z in L+B],Z)
     return L+B,Z
    print(ans,flush=True)
if __name__=='__main__':
 print(run(int(sys.argv[1])))
