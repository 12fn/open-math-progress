from targets import TARGETS
from probe import *
def conf(x,y):return any(a!=b and a!='I' and b!='I' for a,b in zip(x,y))
def checks(g):
 n=len(g)
 words={}
 for c in combinations(range(n),n//2):
  m=sum(1<<i for i in c)
  M={0}
  for i in c:M.update([x^g[i]&~m for x in M])
  if len(M)!=2**(n//2):continue
  for x in range(1,1<<n):
   if x&m:continue
   z=0
   for i in bits(x):z^=g[i]
   if z&m or (x|z).bit_count()>4:continue
   w=''.join('IXZY'[(x>>i&1)+2*(z>>i&1)] for i in range(n))
   words[w]=''.join(map(str,c))
 return words
def clique(L,d):
 if not d:return []
 for i,w in enumerate(L):
  if (a:=clique([v for v in L[i+1:] if conf(v,w)],d-1)) is not None:return [w]+a
g=init(9,TARGETS[586][2]);words=checks(g)
print([(w,words[w]) for w in clique(list(words),5)])
