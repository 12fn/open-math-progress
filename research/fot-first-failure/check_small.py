from itertools import combinations,combinations_with_replacement
from math import comb

def profiles(n):
 return [d for d in combinations_with_replacement(range(n-1),n) if sum(d)==comb(n,2)-1 and all(sum(d[:i])>=comb(i,2) for i in range(n))]

def prove(d):
 n=len(d)
 U=set(range(n))
 ctr=[0]*300
 sizes=[0]*300
 def rec(col, edges):
  dep=len(edges)
  ctr[dep]+=1

  parts=[[] for i in U]
  for i,e in edges: parts[i].append(e)
  V=set(range(len(col)))
  R=range(len(col))
  C=[frozenset(h for h in R if col[h]==i) for i in U]
  # assign a fresh symbol negative -1-i representing a new point of core i, or -1-n if neutral
  def options(i):
   available=V-C[i]
   fresh=sorted([-1-n]+[-1-j for j in U-{i}])
   constraints=[f|C[j]|{-1-j} for j,f in edges if i!=j and not f&C[i]]
   for r in range(min(len(available),d[i])+1):
    for old in combinations(available,r):
     e=frozenset(old)
     need={next(x for x in b if x<0) for b in constraints if not b&e}
     if len(need)>d[i]-r:continue
     for more in combinations_with_replacement(fresh,d[i]-r-len(need)):
      yield e,tuple(sorted(list(need)+list(more)))
  opt=[list(options(i)) for i in U]
  best=10**9
  for l in range(min(len(col),n-1)+1):
   for tup in combinations(R,l):
    s=frozenset(tup)
    possible=[]
    rest=l+1
    for i in U:
     if C[i]&s:rest-=1;continue
     if any(not e&s for e in parts[i]):continue
     cand=[(i,e,f) for e,f in opt[i] if not e&s]
     if not cand: rest-=1
     else: possible.append((len(cand),i,cand))
    if rest<=0:return
    if len(possible)<rest: continue
    q=sorted(possible)[:rest]
    val=sum(a for a,i,c in q)
    if val<best:
     best=val
     branch=[option for a,i,c in q for option in c]
  if best==10**9:
   raise RuntimeError(("Search did not refute",d,col,edges))
  sizes[dep]+=best
  for i,e,f in branch:
   rec(col+[-1-x for x in f],edges+[(i,e|set(range(len(col),len(col)+len(f))))])
 rec([],[])
 assert sum(sizes)+1==sum(ctr)
 print(d,"nodes",sum(ctr),"depth",max(i for i,c in enumerate(ctr) if c))

if __name__=="__main__":
 for n in range(3,6):
  for d in profiles(n):prove(d)
