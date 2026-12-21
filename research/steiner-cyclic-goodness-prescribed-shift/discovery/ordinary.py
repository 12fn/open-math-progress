from large import *
from itertools import combinations
def cover(D,opts,preferred=(),budget=100000):
 D=set(D)
 by={x:[] for x in D}
 for a in opts:
  if len(set(a))<3 or any(x not in by for x in a):continue
  for x in a:by[x].append(a)
 pref=set(preferred)
 for L in by.values():L.sort(key=lambda a:a not in pref)
 def rec():
  nonlocal budget
  if not D:return []
  budget-=1
  if budget<0:return
  best=10**5
  for x in D:
   L=[a for a in by[x] if all(y in D for y in a)]
   if not L:return
   if len(L)<best:
    best=len(L);ch=L
    if best==1:break
  for a in ch:
   D.difference_update(a)
   R=rec()
   if R!=None:return R+[a]
   D.update(a)
   if budget<0:break
 return rec()
def remiddle(r,h,need,exclude,ms=range(6),rad=1,cap=20000):
 t=600+h;v=18*t+r;k=(5*v+19)//18
 D0=set(range(t+1,7*t+r//2+1))
 D0.update(need)
 if not set(exclude)<=D0:return
 D0.difference_update(exclude)
 for B,A,U,M in sorted(itertools.product(range(0,7),range(0,4),[0,-1,1],ms),key=lambda l:abs(l[0]-r//4)+abs(l[1]-1)+abs(l[2])):
  X=t+A;Y=3*t+B;u=t+U
  rows=[];J=[];D=D0.copy()
  for j in range(2*u+1):
   x,y,z=row(j,u,X,Y,M)
   if x<y and z>=k and {x,y,z}<=D and min(j%300,-j%300)>rad:
    D.difference_update([x,y,z])
   else:J.append(j);rows.append((x,y,z))
  R=cover(D,[(x,y,x+y) for x,y in combinations(sorted(D),2) if x+y>=k and x+y in D],rows,cap)
  if R!=None:
   return ((A,B,U,M),[j for j,w in zip(J,rows) if w not in R],[w for w in R if w not in rows])
def epcase(b,need,exclude,rad,cap):
 t=240+b
 P=set(range(1,2*t+1));D=set(range(1,t+1))
 for d in need:
  if d>=1000:P.add(d-1000)
  else:D.add(d)
 for d in exclude:
  if d>=1000:P.remove(d-1000)
  else:D.remove(d)
 assert len(P)==2*len(D)
 lost=[]
 for u,w in positions(t):
  k=w-u;w=min(w,2*t)
  if min(min(i%60,-i%60) for i in [u,w])<=rad or u not in P or w not in P or k not in D:lost.append((u,w,k))
  else:P.remove(u);P.remove(w);D.remove(k)
 opts=[(u,w,d+1000) for u,w in combinations(sorted(P),2) for d in [w-u,4*t+1-w-u] if d in D]
 R=cover(P|{d+1000 for d in D},opts,[(x,y,d+1000) for x,y,d in lost],cap)
 if R!=None:
  R=[(x,y,d-1000) for x,y,d in R]
  return sorted(set(lost)-set(R)),sorted(set(R)-set(lost))
