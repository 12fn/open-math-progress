from dual import *
from flint import fmpz_mat
import math
def det(L):
 if not L.size():return 1
 signs,N=raw(L);p={v:u for u,v in N.items()}
 def arc(j):
  while j%2:j=p[j]
  return j//2
 m=fmpz_mat(len(signs),len(signs))
 for i,s in enumerate(signs):
  m[i,i]=1;m[i,arc(p[2*i])]+=1;m[i,arc(2*i+1)]-=2
 return abs(int(fmpz_mat([a[1:] for a in m.tolist()[1:]]).det()))
def test(L,maxd):
 for d in range(maxd+1):
  for op in options(L,d,2,False):
   N=apply(L,op)
   if N.linking():continue
   N.simplifyToLocalMinimum()
   if N.size() and N.size()<=9:N.intelligentSimplify()
   if N.size()==0:return op
def run(name):
 L=get(ds[name]);seen=set();pool=[]
 for d in range(4):
  for K,op in knots(L,d,3):
   D=det(K)
   if D!=math.isqrt(D)**2:continue
   K.intelligentSimplify()
   if K.knotSig() in seen:continue
   seen.add(K.knotSig());pool.append((K,op))
  print(name,d,len(pool),[(K.size(),det(K)) for K,op in pool][:15],flush=True)
  for K,op in sorted(pool,key=lambda x:x[0].size()):
   if K.size()>13 and d>=2:continue
   b=test(K,1 if d<2 else 0)
   if b:
    print(name,'SUCCESS',op,K.brief(),b,flush=True)
    return
  pool=[]
if __name__=='__main__':
 import sys
 for n in sys.argv[1:]:run(n)
