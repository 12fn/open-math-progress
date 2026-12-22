from ref import *
from math import factorial
R_=Rr
print("== j family: value 3/4, forced draw")
for j in range(0,4):
    t=T(B(*([TW]*(2*j+1)+[R_]*(j+1)))); g=game(t)
    assert len(flat(t))==5*j+4 and val(t)==Q(3,4) and g[0]==g[1]==g[2]==0 and g[4]; print(j,"ok",flush=True)
print("== C_d"); t=()
for d in range(1,7):
    t=T(B(R_,*t)); g=game(t); assert val(t)==1-Q(1,2**d) and g[0]==g[1]==0 and g[4]; print(d,val(t),"draw")
print("== trunk + k twigs + 1 red")
for k in range(2,7):
    t=T(B(*([TW]*k+[R_]))); g=game(t); assert val(t)==Q(k,2) and g[0]==1-Q(1,factorial(k)); print(k,val(t),g[0],g[1])
# quotient model: orbits (k tipped, b bare, r red); trunk flag. Symmetrisation makes orbit-uniform play optimal.
sgn=lambda x:(x>0)-(x<0)
@lru_cache(None)
def V(tr,sc,k,b,r):
    if k+b+tr==0 or k+r==0:
        s=k+b+tr-r; return Q(s) if sc else Q(sgn(s))
    rows=[]
    if k:
        row=[Q(1,k)*V(tr,sc,k-1,b,r)+(Q(k-1,k)*V(tr,sc,k-2,b+1,r) if k>1 else 0)]
        if r: row.append(V(tr,sc,k-1,b,r-1))
        rows.append(row)
    if b:
        row=[V(tr,sc,k-1,b,r)] if k else []
        if r: row.append(V(tr,sc,k,b-1,r-1))
        rows.append(row)
    if tr: rows.append([Q(0)]*((k>0)+(r>0)))
    return solve(rows)
print("== quotient vs full tree search")
c=0
for tr in (0,1):
  for k in range(0,5):
    for b in range(0,3):
      for r in range(0,4):
        x=[TW]*k+[(1,())]*b+[R_]*r
        t=T(B(*x)) if tr else T(*x)
        g=game(t); assert g[0]==V(tr,0,k,b,r) and g[1]==V(tr,1,k,b,r); c+=1
print(c,"boards agree",flush=True)
print("== recurrence T_k (sec 6) vs quotient")
D=[{0:Q(1)},{1:Q(1)}]
for k in range(2,2001 if False else 41):
    d={}
    for w,e in ((Q(1,k),D[k-1]),(Q(k-1,k),D[k-2])):
        for a,p in e.items(): d[a+1]=d.get(a+1,0)+w*p
    D.append(d)
c=0
for tr in (0,1):
  for sc in (0,1):
    for k in range(0,15):
      for b in range(0,4):
        for r in range(0,9):
          f=(lambda x:max(0,1+x)) if tr else (lambda x:x)
          e=sum(p*(f(k+b-r-a) if sc else sgn(f(k+b-r-a))) for a,p in D[k].items())
          assert e==V(tr,sc,k,b,r); c+=1
print(c,"ok",flush=True)
print("== ground family h=1: first sign changes")
for n in range(1,14):
    k,r=2*n,n-1
    if r<0: continue
    print(k,r,"N",V(0,0,k,0,r),float(V(0,0,k,0,r)),"S",V(0,1,k,0,r),float(V(0,1,k,0,r)))
print("odd / other h small:")
for h in (Q(1,2),Q(1)):
    for k in range(1,30):
        r=Q(k,2)-h
        if r<0 or r.denominator>1: continue
        s=V(0,1,k,0,int(r));N=V(0,0,k,0,int(r))
        if s<0 or N<0: print("h",h,"k",k,"S",float(s),"N",float(N)); 
