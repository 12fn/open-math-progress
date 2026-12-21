from ast import literal_eval
from tile import *
def flex(F,goals,scale,limit=3000000,allowed=None,echo=False,holes=None,radius=4,force=None):
 v,D=F[:2];q=v//3
 def step(x):return off(v,x,scale)
 clauses=[];idx={};R=[0];cut={}
 def flag(x,c):
  c=max(-radius-1,min(c,radius))
  if (x,c) not in cut:cut[x,c]=len(R);R.append(None)
  return cut[x,c]
 for x in D:
  clauses.extend([[flag(x,radius)],[-flag(x,-radius-1)]])
  for c in range(-radius,radius+1):clauses.append([flag(x,c),-flag(x,c-1)])
 clauses.extend([[flag(q,0)],[-flag(q,-1)]])
 if holes is None:holes=[list(range(b)) for s,b in goals]
 for h,(s,b) in enumerate(goals):
  idx.update({(h,x,i):[] for x in D for i in range(s) if x!=q or i not in holes[h]})
 opts=labels(v,D)
 for a in opts:
  if allowed and not any(a in L for L in allowed):continue
  x,y,z=a
  for m in range(1+int(x!=y)):
   if m:x,y=y,x
   dy=step(x);dz=0 if x+y==z else -step(z)
   mi,ma=min(0,dy,dz),max(0,dy,dz)
   glue={}
   for h,(s,b) in enumerate(goals):
    base=len(R)
    for i in range(s):
     T=((h,x,i),(h,y,(i+dy)%s),(h,z,(i+dz)%s))
     l=len(R);R.append((h,x,y,z,i,dy,dz))
     if (allowed and a not in allowed[h]) or len(set(T))<3 or any(t not in idx for t in T):
      clauses.append([-l])
     else:
      for t in T:idx[t].append(l)
     if force and h==0:clauses.append([l if (x,y,z,i) in force else -l])
    for j in range(-ma-radius,-mi+radius):
     l=base+j%s
     if j in glue:
      k=glue[j];a1=flag(x,j)
      for a2 in [flag(y,j+dy),flag(z,j+dz)]:
       if a1==a2:continue
       clauses.extend([[-l,k,a1,-a2],[l,-k,a1,-a2],[-l,k,-a1,a2],[l,-k,-a1,a2]])
     else:glue[j]=l
 for L in idx.values():
  clauses.append(L)
  clauses.extend([-a,-b] for a,b in itertools.combinations(L,2))
 res=pycosat.solve(clauses,prop_limit=limit)
 if echo:print(goals,'sat' if type(res)==list else res,flush=True)
 if type(res)==list:
  maps={x:min(j for j in range(-radius,radius+1) if res[flag(x,j)-1]>0) for x in D}
  T=[(h,x,y,z,(i-maps[x])%goals[h][0],dy+maps[x]-maps[y],dz+maps[x]-maps[z]) for l in res if l>0 and R[l] for h,x,y,z,i,dy,dz in [R[l]]]
  G,T=shrink(F,T,goals)
  return G,T,goals,scale,maps,1
def go9(H,ne,s1,b1,s2,b2,lim):
 from run9 import store
 for ln in open('discovery/g9'):
  conf,(G,Rs,s,b)=literal_eval(ln)
  if conf[:2]!=(H,ne):continue
  goals=[(s1,b1),(s2,b2)]
  if (s,b) not in goals or (s1,b1)==(s2,b2):continue
  other=goals[1-goals.index((s,b))]
  if not opt(G,*other):continue
  print(conf,s,b,len(G[1]),goals,flush=True)
  for rad in [2,5]:
   Z=flex(G,goals,4,lim,echo=True,radius=rad)
   if Z:store('z9',conf,Z);return True
if __name__=='__main__':
 H,ne=map(int,sys.argv[1:])
 for s,b in [(5,2),(7,1),(4,1),(8,2)]:
  for c in [3,6]:
   if go9(H,ne,c,0,s,b,2000000):exit()
