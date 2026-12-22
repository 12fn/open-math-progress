import itertools,cmath, math,json
abc='abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+-'
V=range(4)
perms=list(itertools.permutations(V))
def inverse(p):return tuple(p.index(i) for i in V)
def sign(p):return (-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])
def decode(s):
 n=abc.index(s[0])
 g=[[None]*4 for i in range(n)]
 b=[]; k=1;cnt=0
 while cnt<4*n:
  u=abc.index(s[k]);k+=1
  for _ in range(3):
   a=u%4; u//=4
   if cnt<4*n:b.append(a);cnt+=1+(a!=0)
 m=k+b.count(2)
 nxt=1
 for i in range(n):
  for j in V:
   if g[i][j]: continue
   a=b.pop(0)
   if a==1:t=nxt;nxt+=1;p=(0,1,2,3)
   else:t=abc.index(s[k]);k+=1;p=perms[abc.index(s[m])];m+=1
   assert not g[t][p[j]]
   g[i][j]=t,p;g[t][p[j]]=i,inverse(p)
 return g
def edges(g):
 pool={(i,a,b) for i in range(len(g)) for a,b in itertools.combinations(V,2)}
 while pool:
  i,a,b=min(pool)
  f,h=sorted(set(V)-{a,b})
  E=[]
  while (i,min(a,b),max(a,b)) in pool:
   pool.remove((i,min(a,b),max(a,b)));E.append((i,a,b,f,h))
   i,p=g[i][f];a,b,f,h=map(p.__getitem__,[a,b,h,f])
  yield E
ss=['qzvzzLPMMMQkbeigjkiklnlmpoopplllonabliuicijjia','rvvzPLzzQQPQcgijkllopijponqnqqpaaaavvadbcapximavb']
if __name__=='__main__':
 for s in ss:
  g=decode(s);print([len(e) for e in edges(g)])
def setup(g):
 n=len(g)
 o=[1]+[None]*(n-1)
 for _ in range(n):
  for i,G in enumerate(g):
   if o[i]:
    for j,p in G:o[j]=-sign(p)*o[i]
 # triangle coordinate at v, left set [a,b,c] oriented. coords 0,1,shape(a,v)
 def order(i,v):
  return next(p[1:] for p in perms if p[0]==v and sign(p)==o[i])
 def idx(a,b):
  return (a^b)-1
 def shape(i,v,a):return 3*i+o[i]*idx(a,v)%3
 def pair(i,v,f): # directed side endpoints
  L=order(i,v);j=L.index(f)
  return L[(j+1)%3],L[(j+2)%3]
 # ratio of directed length f to length c (ab) = 1, z-1=-1/z', -z
 def side(i,v,f):
  a,b,c=order(i,v);e=[0]*(3*n);t=1
  z=shape(i,v,a)
  if f==a:e[3*i+(z+1)%3]=-1;t=-1
  if f==b:e[z]=1;t=-1
  return e,t
 E=[]
 for edge in edges(g):
  e=[0]*(3*n)
  for i,a,b,_,_ in edge:e[shape(i,a,b)]+=1
  E.append(e)
 queue=[(0,0)];scale={(0,0):([0]*(3*n),1)}
 L=[]
 for i,v in queue:
  for f in V:
   if f==v:continue
   j,p=g[i][f];u=p[v]
   x,h=scale[i,v];y,k=side(i,v,f);z,l=side(j,u,p[f])
   D=[a+b-c for a,b,c in zip(x,y,z)];t=-h*k*l
   if (j,u) in scale:
    w,d=scale[j,u];L.append(([a-b for a,b in zip(D,w)],t*d,i,v,f))
   else:scale[j,u]=(D,t);queue.append((j,u))
 return E,L,order,shape,queue
def inv(A):
 N=len(A)
 B=[list(row)+[int(j==i) for j in range(N)] for i,row in enumerate(A)]
 for i in range(N):
  j=max(range(i,N),key=lambda j:abs(B[j][i]));B[i],B[j]=B[j],B[i]
  if abs(B[i][i])<1e-10:raise ValueError()
  B[i]=[x/B[i][i] for x in B[i]]
  for j in range(N):
   if i!=j:B[j]=[x-B[j][i]*y for x,y in zip(B[j],B[i])]
 return [r[N:] for r in B]
def shapes(Z):
 return [y for z in Z for y in (z,1/(1-z),1-1/z)]
def prod(e,S):return math.prod(a**b for a,b in zip(S,e) if b)
def solve(g):
 n=len(g);E,L,*_=setup(g)
 for l in L:
  try:
   Z=[cmath.exp(1j*math.pi/3)]*n
   for _ in range(25):
    S=shapes(Z);F=[sum(a*cmath.log(b) for a,b in zip(e,S))-2j*math.pi for e in E[:-1]]+[cmath.log(prod(l[0],S)*l[1])]
    A=[[e[3*i]/z+e[3*i+1]/(1-z)-e[3*i+2]/(z*(1-z)) for i,z in enumerate(Z)] for e in E[:-1]+[l[0]]]
    B=inv(A)
    if max(map(abs,F))<1e-10:return Z,l
    d=[sum(x*y for x,y in zip(row,F)) for row in B]
    Z=[x-y/max(1,max(map(abs,d))*2) for x,y in zip(Z,d)]
  except ValueError:pass
def develop(g,Z):
 E,L,order,shape,queue=setup(g);S=shapes(Z)
 T={};loops=[]
 def make(i,v):
  a,b,c=order(i,v)
  return {a:0,b:1,c:S[shape(i,v,a)]}
 T[0,0]=make(0,0)
 for i,v in queue:
  for f in V:
   if v==f:continue
   j,p=g[i][f];u=p[v];Y=make(j,u)
   a,b=sorted(set(V)-{v,f});X=T[i,v]
   m=(X[b]-X[a])/(Y[p[b]]-Y[p[a]])
   D={w:X[a]+m*(y-Y[p[a]]) for w,y in Y.items()}
   if (j,u) not in T:T[j,u]=D
   else:
    t=D[p[a]]-T[j,u][p[a]];assert abs(t-D[p[b]]+T[j,u][p[b]])<1e-6
    if abs(t)>1e-7:loops.append((abs(t),t,i,v,f))
 return T,loops
def analyze(g,Z):
 T,L=develop(g,Z)
 m=min(L,key=lambda r:r[0])[1]
 def area(x,y):return (x.conjugate()*y).imag
 A=0; R=0; H=0
 for (i,v),X in T.items():
  a,b,c=X.values();A+=abs(area(b-a,c-a))/2
  R=max(R,abs((a-b)*(a-c)*(b-c)/area(b-a,c-a))/2)
  for w in X:
   j,k=set(V)-{v,w}
   H=max(H,math.sqrt(abs((X[w]-X[j])*(T[i,w][v]-T[i,w][j]))))
 print('area,m,R,H,heights',A,m,R,H,A/abs(m)/H,A/abs(m)/R)
 print([(round(abs(x/m),4),i,v,f) for _,x,i,v,f in L[:15]])
if __name__=='__main__':
 for s in ss:
  g=decode(s);Z,l=solve(g);print(min(z.imag for z in Z),l[2:]);analyze(g,Z)
