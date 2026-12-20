"""Experiment with smaller packets, less slack and smaller loads."""
from explore import *
from row_gen import *
def cover(p,m,d):
 qq=15<<(m-3)
 mass=sum(x*v for x,v in d.items())
 assert mass%qq==0
 groups=mass//qq
 data=wide(p,m)
 if not data or not d:return
 seen=set()
 for mult in [0,1,-1,2,-2,3,-3]:
  dem=Counter()
  for x,v in d.items():
   k=max((x+p-1)//p,min(x//(p-3),(6*x+3*p-9+mult*x//p)//(6*p-9)))
   if x<=0 or k*(p-3)>x:return
   dem[k,p*k-x]+=v
  N=sum(k*v for (k,r),v in dem.items())
  if N in seen:continue
  seen.add(N)
  k0,h=divmod(N,groups)
  if k0 not in data or (h and k0+1 not in data):continue
  pop=tuple((groups-h)*data[k0][i]+(h*data[k0+1][i] if h else 0) for i in range(4))
  A,B=pop[1:3]
  cap=pairs=0
  for (k,r),v in dem.items():
   x=int(r%3==1)
   y=int(r%3==2)
   A-=x*v; B-=y*v
   slots=min(r-x-2*y,3*k-r-2*x-y)//3
   cap+=v*slots
   pairs+=v*(slots//2)
  if min(A,B)>=0 and cap>=min(A,B)+2*abs(A-B)//3 and pairs>=abs(A-B)//3:
   return [mult,k0,h]
pt.cover=cover
from choose import candidates
def run(a=102,b=746):
 for kind in (0,1,2):
  gaps=[];levels=Counter();short=[]
  for w in range(a,b):
   r=next(candidates(kind,w,range(16,34),range(8,12)),None)
   if r:levels[r[2]]+=1
   else:gaps.append(w)
  print(kind,levels,len(gaps),gaps[-40:],flush=True)
if __name__=='__main__':run()
