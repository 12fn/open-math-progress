from collections import Counter,defaultdict
import pycosat,sys,itertools
P=300
def row(j,u,X,Y,M):
 l=(j+u+M%2)%(2*u+1);m=3*u-l-j
 x=X+(m if M//2==2 else j);y=Y+(m if M//2==1 else l)
 return x,y,x+y
def build(r,h,E=0,near=0,U=0,A=1,B=2,M=2,rad=0,J=None,extra=(),special=(),p=P,den=1):
 t=2*p+h;q=6*t+r//3;v=3*q;k=(5*v+19)//18;H=v//2
 e=t+E;N=H-2*e
 D=set(range(e+1,N+1))
 if near:D.remove(e+1);D.add(e)
 D.update(extra)
 u=t+U;X=t+A;Y=3*t+B;skip=[];keep=[]
 for j in range(2*u+1):
  x,y,z=row(j,u,X,Y,M)
  if x<y and k<=z and {x,y,z}<=D and (J is not None and j not in J or J is None and min(j%(p//den),-j%(p//den))>rad and q not in (x,y,z) and not set(special)&{x,y,z}):
   D.difference_update((x,y,z));keep.append((x,y,z))
  else:skip.append(j)
 return v,sorted(D),skip,keep
def labels(v,D):
 k=(5*v+19)//18
 return [(x,y,z) for j,x in enumerate(D) for y in D[j:] if max(y,k)<=(z:=min(x+y,v-x-y)) and z in D and 3*x!=v]
def off(v,d,scale=12):
 q=v//3 if v%18==15 else v//9
 return (scale*d+q//2)%q-q//2
def info(F,scale=12):
 v,D,J,_=F
 print('J',J,'D',len(D),D,'q',v//3,flush=True)
 print([off(v,d,scale) for d in D])
 print(' '.join(name(D,a) for a in labels(v,D)))
def name(D,a):return ''.join(chr(65+D.index(i)) for i in a)
def uncolored(F,s,b,cap=100000):
 v,D=F[:2];q=v//3
 opts=labels(v,D)
 need={d:s-b*(d==q) for d in D}
 idx={x:[a for a in opts if x in a] for x in D}
 def rec(used):
  nonlocal cap
  cap-=1
  if cap<0:return
  if not sum(need.values()):yield used;return
  m=10000;pick=0
  for i in D:
   if need[i]:
    choices=[a for a in idx[i] if a not in used and all(need[x]>=a.count(x) for x in a)]
    if not choices:return
    if len(choices)<m:m,pick,opt=len(choices),i,choices
  a=opt[0];l=min(need[x]//a.count(x) for x in a);r=0 if m>1 else l
  for j in range(l,r-1,-1):
   if cap<0:break
   for x in a:need[x]-=j
   yield from rec(dict(used,**{})|{a:j})
   for x in a:need[x]+=j
 return rec({})
def solve(F,s,b,scale=12,limit=500000,short=None,allowed=None,period=0,block=0,echo=False,plain=False):
 v,D=F[:2];q=v//3
 if q not in D:return
 def step(x):return x if plain else off(v,x,scale)
 assert plain or all(abs(step(x))<q//3 for x in D)
 if short==None:short=range(b)
 clauses=[];idx={(x,i):[] for x in D for i in range(s) if x!=q or i not in short}
 R=[];sets=set()
 for a in (labels(v,D) if allowed is None else allowed):
  x,y,z=a
  for m in range(1+int(x!=y)):
   if m:x,y=y,x
   dy=step(x);dz=0 if x+y==z else -step(z)
   if block and (abs(dy)>=block or abs(dz)>=block):continue
   base=len(R)+1
   for i in range(s):
    T=((x,i),(y,(i+dy)%s),(z,(i+dz)%s))
    R.append((x,y,z,i));l=len(R)
    if len(set(T))<3 or any(t not in idx for t in T) or (block and (not 0<=i+dy<s or not 0<=i+dz<s)):
     clauses.append([-l])
    else:
     for t in T:idx[t].append(l)
   if period:
    for a0 in (min(0,dy,dz),max(0,dy,dz)):
     for i in range(-max(0,a0),-min(0,a0)):
      l=base+i%s;z2=base+(i-period)%s
      clauses.extend([[-l,z2],[l,-z2]])
 for L in idx.values():
  clauses.append(L)
  clauses.extend([-a,-b] for a,b in itertools.combinations(L,2))
 res=pycosat.solve(clauses,prop_limit=limit)
 if echo:print(s,b,'sat' if type(res)==list else res,flush=True)
 if type(res)==list:return [R[l-1] for l in res if l>0]
def show(F,R):
 if R:
  D=F[1]; a=defaultdict(list)
  for x,y,z,i in R:a[name(D,(x,y,z))].append(i)
  print(' '.join('%s:%s'%(k,','.join(map(str,v))) for k,v in a.items()),flush=True)
if __name__=='__main__':
 for h in range(2):
  F=build(9,h,J=[0,300+h,600+h,901+h,1200+2*h])
  info(F,4)
  for s in [5,7,11,13,17,19,23,25]:
   for b in range(s%3,s//2+1,3):
    U=list(itertools.islice(uncolored(F,s,b),20))
    print(s,b,len(U),flush=True)
    if U:
     show(F,solve(F,s,b,4,echo=True))
