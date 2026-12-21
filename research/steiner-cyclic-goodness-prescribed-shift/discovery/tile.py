from reduce import *
def tile(F,goals,scale,limit=1000000,allowed=None,maps=None,echo=False,holes=None,div=1,maxspan=100,empty=False):
 v,D=F[:2];q=v//3
 def step(x):return off(v,x,scale)
 assert all(abs(step(x))<q//4 for x in D)
 if maps is None:maps={x:0 for x in D}
 clauses=[];idx={};R=[];adj=[]
 if holes is None:holes=[list(range(b)) for s,b in goals]
 for h,(s,b) in enumerate(goals):
  idx.update({(h,x,i):[] for x in D for i in range(s) if x!=q or i not in holes[h]})
 opts=labels(v,D)
 for a in opts:
  if allowed and not any(a in L for L in allowed):continue
  x,y,z=a
  for m in range(1+int(x!=y)):
   if m:x,y=y,x
   dy=step(x)+maps[x]-maps[y];dz=(0 if x+y==z else -step(z))+maps[x]-maps[z]
   if dy%div or dz%div:continue
   dy//=div;dz//=div
   mi,ma=min(0,dy,dz),max(0,dy,dz)
   if ma-mi>maxspan:continue
   glue={}
   for h,(s,b) in enumerate(goals):
    base=len(R)+1
    for i in range(s):
     T=((h,x,i),(h,y,(i+dy)%s),(h,z,(i+dz)%s))
     R.append((h,x,y,z,i,dy,dz));l=len(R)
     if (allowed and a not in allowed[h]) or len(set(T))<3 or any(t not in idx for t in T) or (empty and (i+mi<0 or i+ma>=s)):
      clauses.append([-l])
     else:
      for t in T:idx[t].append(l)
    for j in range(-ma,-mi):
     l=base+j%s
     if j in glue:
      k=glue[j];clauses.extend([[-l,k],[l,-k]])
     else:glue[j]=l
 for L in idx.values():
  clauses.append(L)
  clauses.extend([-a,-b] for a,b in itertools.combinations(L,2))
 res=pycosat.solve(clauses,prop_limit=limit)
 if echo:print(goals,'sat' if type(res)==list else res,flush=True)
 if type(res)==list:return [R[l-1] for l in res if l>0]
def shrink(G,T,goals):
 v,D,J,fix=G
 C=Counter((h,x,y,z) for h,x,y,z,i,dy,dz in T)
 ordinary=[(x,y,z) for h,x,y,z in C if h==0 and all(C[l,x,y,z]==s for l,(s,b) in enumerate(goals))]
 return (v,sorted(set(D).difference(*(set(a) for a in ordinary))),J,fix+ordinary),[r for r in T if r[1:4] not in ordinary]
def go(F,goals,scale,lim=100000,seed=0,rlim=200,how=2,show=False):
 ans=reduce(F,goals,rlim,how,seed=seed)
 if not ans:return
 G,Rs=ans
 D=G[1];v=G[0]
 if show:print('reduce',len(D),flush=True)
 for j in range(3):
  for dy in [0,1]:
   maps={x:-(off(v,x,scale)+dy)//2 if dy else 0 for x in D}
   for m in [1,0]:
    T=tile(G,goals,scale,lim,allowed=Rs if m else None,maps=maps,holes=[[i+j for i in range(b)] for s,b in goals],echo=show)
    if T:
     G,T=shrink(G,T,goals)
     print('SUCCESS',goals,len(G[1]),G[1],dy,j,flush=True)
     return (G,T,goals,scale,maps,1)
if __name__=='__main__':
 for h in [0,1]:
  for i in range(40):
   F=build(9,h,rad=1+h)
   goals=[[(3,0),(5,2)],[(3,0),(7,1)],[(5,2),(7,1)],[(6,0),(5,2)],[(4,1),(5,2)]][i%5]
   ans=go(F,goals,4,seed=i,show=i<5)
   if ans:break
