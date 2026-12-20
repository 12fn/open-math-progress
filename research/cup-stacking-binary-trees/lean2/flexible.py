from stretch import *
from localdata import *
from kind import spec
import math,random,json
def fits(w,p):
 return w>=0 and (w+p-1)//p<=w//(p-3)
def scores(w,p):
 n=(w+p-1)//p
 return min(w-(p-3)*n,p*n-w)
def spread(p,base,upper):
 cur=Counter({(d,d,()):n for d,n in base.items() if n})
 if not upper:return cur
 for u,v in sorted(upper.items()):
  avail=[]
  for key,n in cur.items():
   d=key[0]; r=d-u
   if fits(r,p):avail.append((scores(r,p)-scores(d,p)-len(key[2])*5,key,n))
  while v:
   if not avail:return
   _,key,n=max(avail);avail.remove((_,key,n))
   cnt=min(v,n);v-=cnt
   cur[key]-=cnt
   if not cur[key]:del cur[key]
   d,i,s=key; new=(d-u,i,s+((u,1),))
   cur[new]+=cnt
   if fits(d-u*2,p):avail.append((scores(d-u*2,p)-scores(d-u,p)-len(new[2])*5,new,cnt))
 return cur
def limits(q):return {5:1,6:2,7:2}.get(q,0)
def genblock(q,N,n):
 # use a middle fraction, leave as much room as possible for a shift.
 if not N:return {}
 low=limits(q); mid=q//2
 if n<low*N or n>q*N:return
 if n<N*mid:
  x,y=divmod(n-N*low,mid-low)
  return {j:v for j,v in [(mid,x),(low+y,1 if y else 0),(low,N-x-(1 if y else 0))] if v}
 if n==N*mid:return {mid:N}
 x,y=divmod(N*q-n,q-mid)
 return {j:v for j,v in [(mid,x),(q-y,1 if y else 0),(q,N-x-(1 if y else 0))] if v}
@lru_cache(None)
def mass1(q,j):return sum(x for x,r in spec(q,j,0)if r)
def picktiles(w,p,a,b,A,B,n,Q,lim):
 lo=max(limits(a)*A,n-b*B);hi=min(a*A,n-limits(b)*B)
 if lo>hi:return
 seek=(w-1)*n%Q
 # move a few height-1 slots between tile classes to hit the congruence
 mid=max(lo,min(hi,round(n*A*a/(A*a+B*b))))
 slope=240/a-240/b
 x0=240*mid/a+240*(n-mid)/b
 d=(seek-round(x0)+Q//2)%Q-Q//2
 ts=[mid,mid+round(d/slope),mid+round((d+Q)/slope),mid+round((d-Q)/slope)]
 if d>0:ts[0],ts[1]=ts[1],ts[0]
 best=None
 for i in ts+[lo,hi]:
  if i<lo or i>hi:continue
  items=[]
  for q,g,y in [(a,A,i),(b,B,n-i)]:
   items.extend((q,j,0,v)for j,v in genblock(q,g,y).items())
  t=(seek-sum(v*mass1(q,j)for q,j,_,v in items)+Q//2)%Q-Q//2
  if t:
   new=[]
   for q,j,y,v in items:
    if t and j==q//2 and lim[q]:
     sign=1 if t>0 else -1
     for r in range(lim[q],0,-1):
      count=min(v,abs(t)//r)
      if count:
       new.append((q,j,sign*r,count));v-=count;t-=count*sign*r
    if v:new.append((q,j,0,v))
   if t:continue
   items=new
  return items
def solve(w,p,m,tiles,u):
 D=[Counter(),Counter()]
 for q,j,d,n in tiles:
  for x,r in spec(q,j,d):D[r][w-r-x]+=n
 one=cover(p-1,m,D[1])
 if not one:return
 bins=spread(p,D[0],u)
 if not bins:return
 dem=Counter()
 for (d,i,s),n in bins.items():dem[d]+=n
 zero=cover(p,m,dem)
 if zero:return [tiles,zero,one]
def task(kind,c,L,m,budget=4):
 w=c+L if kind==1 else c
 H=2**L if kind==1 else (15<<(L-4) if kind==0 else 127<<(L-7))
 p=2*L; Q=15<<(m-3)
 if not wide(p,m) or not wide(p-1,m):return
 upper=su.upper if kind==1 else su.cap
 z=[-1,1] if kind==1 else [0]
 if kind and not all(upper(L,t)for t in z):return
 ups=[upper(L,t) if kind else {} for t in z]
 lim={}
 for q in (4,5,6,7,8,9,10,11,12,13):
  r=240//q
  x=next((x for x in [2,1,0] if all(fits(w-j-i,p-j)for j in [0,1] for i in range(r-x,(239+q)//q+x+1))),-1)
  if x>=0:lim[q]=x
 if len(lim)<2:return
 for k in [(H*2+w-1)//(2*w-1)]:
  opts=[]
  for a in lim:
   for b in lim:
    if a>=b:continue
    for i in (0.5,0.25,0.75):
     G=round(k/(a*i+b*(1-i))/(Q//240))*(Q//240)
     for r in range(b-a):
      Z=G+(r//2+1)*(1 if r%2 else -1)*(Q//240) if r else G
      A,rem=divmod(Z*b-k,b-a)
      if not rem and 0<=A<=Z:
       opts.append((lim[a]+lim[b],a,b,A,Z-A));break
  for _,a,b,A,B in sorted(set(opts),reverse=True)[:budget]:
   both=[]
   for t,u in zip(z,ups):
    tiles=picktiles(w,p,a,b,A,B,w*k-H-t,Q,lim)
    if not tiles:break
    out=solve(w,p,m,tiles,u)
    if not out:break
    both.append(out)
   else:return [kind,c,L,m,(A+B)//(Q//240),both]
def search(kind,c):
 for L in [18,17,19,20,16,15,22,21,23,24,25,26,27,28,29,30,31,32]:
  for m in (9,8,10,11):
   a=task(kind,c,L,m)
   if a:return a
if __name__=='__main__':
 for x in [0,1,2]:
  for a in range(102,502,50):
   ans=[search(x,c)for c in range(a,a+50)]
   bad=[c+a for c,r in enumerate(ans)if not r]
   print(x,a,len(bad),bad[:12],Counter(r[2]for r in ans if r),flush=True)
