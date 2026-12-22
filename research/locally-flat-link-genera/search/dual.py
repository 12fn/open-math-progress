from smooth2 import *
def raw(L):
 signs=[c.sign() for c in L.crossings()]
 nxt={2*c.index()+s:c.strand(s).next().id() for c in L.crossings() for s in (0,1)}
 return signs,nxt
def faces(signs,nxt):
 p={v:u for u,v in nxt.items()}
 f={}
 for i,s in enumerate(signs):
  u=2*i;v=u+1
  cycle=[(p[u],-1),(v,1),(u,1),(p[v],-1)]
  for a,b in zip(cycle,cycle[1:]+cycle[:1]):
   if s<0:a,b=b,a
   f[b[0],-b[1]]=a
 face={}
 while f:
  a=next(iter(f));l=[]
  while a in f:
   face[a]=l;l.append(a);a=f.pop(a)
 return face

def apply(L,instr):
 signs,N=raw(L)
 u,s,steps,v,k=instr
 f=faces(signs,N);R0=f[u,s];used={u,v}
 out=[];back=[]
 for j,t,o in steps:
  assert (j,t) in R0 and j not in used
  used.add(j);R0=f[j,-t]
  a=2*len(signs)+(o==1);b=a+2
  signs.extend([o*t,-o*t]);out.append(a);back.append(b)
  x,y=(a^1,b^1) if s*t<0 else (b^1,a^1)
  N[j],N[x],N[y]=x,y,N[j]
 assert (v,s*(-1)**abs(k)) in R0 and v!=u
 for i in range(abs(k)):
  o=-s*(-1)**i*(1 if k>0 else -1)
  a=2*len(signs)+(o==1)
  signs.append(1 if k>0 else -1)
  out.append(a);back.append(a^1)
 nu,nv=N[u],N[v]
 for chain in [[u]+out+[nv],[v]+back[::-1]+[nu]]:
  for a,b in zip(chain,chain[1:]):N[a]=b
 comps=[]
 while N:
  c=min(N);l=[]
  while c in N:l.append((1 if c%2 else -1)*(c//2+1));c=N.pop(c)
  comps.append(l)
 return R.Link.fromData(signs,comps)

def options(L,d,tw,merge=True):
 signs,N=raw(L);f=faces(signs,N)
 label={}
 for c in L.components():
  if not c:continue
  a=c.id()
  while a not in label:label[a]=c.id();a=N[a]
 def rec(u,s,h,w,path):
  if len(path)==d:
   for v,t in f[h,w]:
    if v<=u or any(v==j for j,_,_ in path) or (label[u]!=label[v])!=merge: continue
    for k in range(-tw,tw+1):
     if (-1)**abs(k)==s*t:yield [u,s,path,v,k]
  else:
   for j,t in f[h,w]:
    if j==u or any(j==b for b,_,_ in path):continue
    for o in [1,-1]:yield from rec(u,s,j,-t,path+[[j,t,o]])
 for u,s in f:yield from rec(u,s,u,s,[])
def knots(L,d,tw):
 seen=set()
 for op in options(L,d,tw):
  N=apply(L,op)
  N.simplifyToLocalMinimum()
  key=N.knotSig()
  if key not in seen:
   seen.add(key)
   yield N,op
if __name__=='__main__':
 for n in ['L10a69{1}','L10a79{0}','L11a192{0}','L11n118{1}']:
  L=get(ds[n]);print(n,raw(L),flush=True)
  for d in range(3):
   for a in options(L,d,2):
    N=apply(L,a);assert len(set(map(id,faces(*raw(N)).values())))==N.size()+2
   print(d,len(list(knots(L,d,2))))
