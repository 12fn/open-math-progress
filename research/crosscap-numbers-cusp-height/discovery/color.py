from solve import *
pds=list(map(json.loads,open('pd')))
def rel(pd):
 n=len(pd)
 ends=sorted(a for a,*_ in pd)
 def arc(x):return sum(i<x for i in ends)%n
 return sorted((arc(a),arc(c),arc(b),1 if d==b%(2*n)+1 else -1) for a,b,c,d in pd)
def complete(r,seed):
 S=set(seed)
 steps=[]
 while True:
  for i,j,k,s in r:
   if k in S and ((i in S)!=(j in S)):
    if i not in S:i,j,s=j,i,-s
    steps.append((i,j,k,s));S.add(j);break
  else:return steps
def seeds(r):
 for m in range(2,6):
  L=[s for s in itertools.combinations(range(len(r)),m) if len(complete(r,s))==len(r)-m]
  if L:return L
if __name__=='__main__':
 for pd in pds:
  r=rel(pd);print(r,seeds(r)[:8],len(seeds(r)))
def atlas(g,Z):
 T,L=develop(g,Z)
 m=L[0][1];l=next(t for _,t,*_ in L if abs((t/m).imag)>0.01)
 print('basis',m,l,l/m)
 C=[]
 for (i,v),X in T.items():
  for w,x in X.items():
   j=next(a for a in X if a!=w)
   Y=T[i,w];D=(X[j]-x)*(Y[j]-Y[v])
   b=round((x/m).imag/(l/m).imag);a=round(((x-b*l)/m).real)
   x-=a*m+b*l
   if not any(abs(q-x)<1e-6 and abs(d-D)<1e-6 for q,d,_ in C):C.append((x,D,(i,v,w,-a,-b)))
 print(len(C))
 return m,l,C
def act(u,v,s):
 x,y=u;a,b=v
 t=s*(a*y-b*x)
 return x+t*a,y+t*b
def color(r,seed,S):
 W=dict(zip(seed,S))
 for i,j,k,s in complete(r,seed):W[j]=act(W[i],W[k],s)
 return W
def small(r,seed,S,steps,rest):
 W=dict(zip(seed,S))
 for i,j,k,s in steps:
  x,y=act(W[i],W[k],s)
  if max(abs(x),abs(y))>100:return False
  W[j]=x,y
 for i,j,k,s in rest:
  x,y=act(W[i],W[k],s);a,b=W[j]
  if min(abs(x-a)+abs(y-b),abs(x+a)+abs(y+b))>1e-5:return False
 return True
def find(pd,g,Z):
 m,l,C=atlas(g,Z);r=rel(pd)
 seeds0=seeds(r)
 seedlist=[]
 for a,b,c in seeds0:
  for t in [(a,b,c),(b,a,c),(c,a,b)]:seedlist.append(t)
 for seed in seedlist:
  steps=complete(r,seed)
  rest=[e for e in r if e not in steps and (e[1],e[0],e[2],-e[3]) not in steps]
  print(seed,flush=True)
  for x,D,h in C:
   for y,F,(i,v,w,a,b) in C:
    for k in [0,1,-1,2,-2,3,-3]:
     for t in [0,1,-1]:
      z=y+k*m+t*l
      if abs((x-z)*m/cmath.sqrt(D*F))>3.5:continue
      for u in [m,-m]:
       B=cmath.sqrt(-u/D);A=cmath.sqrt(-u/F)
       S=[(cmath.sqrt(u),0),(x*B,B),(z*A,A)]
       if small(r,seed,S,steps,rest):
        print('FOUND',seed,h,(i,v,w,a+k,b+t),u/m)
        W=color(r,seed,S);x1,y1=1,0;x2,y2=0,1
        for q in range(len(r)):
         _,_,j,s=r[(q+seed[0])%len(r)]
         x1,y1=act((x1,y1),W[j],s);x2,y2=act((x2,y2),W[j],s)
        print(x1,y1,x2,y2,x2/y2/m)
        return
if __name__=='__main__':
 for pd,s in zip(pds,ss):
  g=decode(s);Z,_=solve(g);find(pd,g,Z)
