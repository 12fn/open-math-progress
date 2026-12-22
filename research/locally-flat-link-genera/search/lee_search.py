from smoothplus import *
from form import oriented
from fractions import Fraction as Q
def state(orient,mask,rev):
  groups=[]
  for i,(a,c,x,y,s) in enumerate(orient):
    for u,v in ([(a,y),(c,x)] if (mask>>i&1)==int(s*rev<0) else [(a,x),(c,y)]):
      new={u,v}
      for g in list(groups):
        if g&new:groups.remove(g);new|=g
      groups.append(new)
  return sorted(groups,key=min)
def run(d,g,rev):
 O=oriented(d);r=d['components'];N=len(O)
 w=sum(v[-1] for v in O)*rev
 mask=sum(1<<i for i,v in enumerate(O) if v[-1]*rev<0)
 S=state(O,mask,rev); m=len(S)
 threshold=r+2*g-2
 if w-m>=threshold:return []
 if w-m+2<threshold:return None
 ne=mask.bit_count()
 diag={}
 def elim(v,col):
    while v:
      t=min(v);a=v[t]
      if t not in diag:
        diag[t]=({k:Q(z,a) for k,z in v.items()},{k:Q(z,a) for k,z in col.items()})
        return None
      A,B=diag[t]
      for e,f in [(v,A),(col,B)]:
        for k,z in f.items():
          e[k]=e.get(k,0)-a*z
          if not e[k]:del e[k]
    return col
 for I in itertools.combinations(range(N),ne-1):
    b=sum(1<<i for i in I)
    U=state(O,b,rev);u=len(U)
    if u==m+1:
      for l,z in enumerate(U):
        col={}
        for j in range(N):
          if b>>j&1:continue
          c=b|1<<j;V=state(O,c,rev)
          assert len(V)==m
          if z not in V:col[c,0]=(-1)**((b&((1<<j)-1)).bit_count())
        elim(col,{b+((l+1)<<N):1})
      continue
    # all-X only
    v={}
    for j in range(N):
      if b>>j&1:continue
      c=b|1<<j;V=state(O,c,rev)
      z=(-1)**((b&((1<<j)-1)).bit_count())
      if len(V)==u+1:
        if w-len(V)<threshold:v[c,0]=z
        if w-len(V)+4<threshold:v[c,sum(1<<i for i,h in enumerate(V) if h not in U)]=z
      elif w-len(V)+2<threshold:v[c,sum(1<<i for i,h in enumerate(V) if h not in U)]=z
    elim(v,{b:1})
 for flips in itertools.product([0,1],repeat=r-1):
    if not any(flips):continue
    parts=[]
    for a,c,x,y,s in O:
       for e in [{a,c},{x,y}]:
          for l in list(parts):
             if e&l:e|=l;parts.remove(l)
          parts.append(e)
    sg={i:v for l,v in zip(sorted(parts,key=min),(0,)+flips) for i in l}
    v=mask^sum(1<<i for i,(a,c,x,y,s) in enumerate(O) if sg[a]!=sg[x])
    if v.bit_count()!=ne or len(state(O,v,rev))!=m:continue
    elim({(v,0):1},{-v-1:1})
 col=elim({(mask,0):1},{})
 if col is not None:return [[b,q.numerator,q.denominator] for b,q in col.items()]
if __name__=='__main__':
 out={}
 for n,g in targets.items():
  d=ds[n];rev=1 if sum(v[-1] for v in oriented(d))>0 else -1
  a=run(d,g,rev)
  if a!=[]:print(n,a)
  if a!=None:out[n]=[rev,a]
 json.dump(out,open('lee.json','w'))
