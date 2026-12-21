"""Emit Lean terms from proposed bands. Lean checks all identities independently."""
import sys
sys.path.insert(0,'.')
from table import cases,small

def recipe(key,u):
    r=int(key.rstrip('eo'))
    if key in ('1','3'):
        t=u+2
    else:
        t=2*(u+(3 if key=='9e' else 1))+int(key.endswith('o'))
    s,g,e,typ,J,L,k=cases(t,t//2)[key]
    v=18*t+r
    bands=[]
    for a,b in ((0,t+1-e),(t+1-e,2*t+1)):
        skipped=[j for j in J if a<=j<b]
        for l,h in zip([a]+[j+1 for j in skipped],skipped+[b]):
            if l==h:continue
            def row(j):
                p=(j+t+e)%(2*t+1)
                m=3*t-j-p
                return s+1+(m if typ=='C' else j),s+2*t+2+g+(m if typ=='A' else p)
            x,y=row(l)
            X,Y=row(h-1)
            if typ=='B':
                bands.append(('rising',x-1,y-1,h-l))
            elif typ=='A':
                bands.append(('sloping',x-1,Y-1,h-l))
            else:
                bands.append(('sloping',y-1,X-1,h-l))
    return v,k,s,v//2-2*s,bands,L

def expr(a,b):
    A=b-a
    B=a-10*A
    assert min(A,B)>=0,(a,b)
    if A==0:return str(B)
    return f'({A}*u+{B})'
def emit(key):
    if type(key)==int:
        t=key
        v=18*t+9
        data=[(v,5*t+1,t,7*t+4,[],small[t])]*2
        name=f'exception{t}'
        param=''
    else:
        data=[recipe(key,u) for u in (10,11)]
        name='case'+key
        param='(u : ℕ) '
    (a,b)=data
    v,k,s,N=map(lambda xy:expr(*xy),zip(a[:4],b[:4]))
    print(f'''
theorem {name} {param}:
    ∃ S : STS (Fin {v}), Good S (Equiv.refl _) {k} := by
  apply complete (s := {s}) (N := {N}) (by omega) (by omega) (by omega)
  have odd : {v}%2=1 := by omega''')
    claims=[]
    for h,z in zip(a[4],b[4],strict=True):
        assert h[0]==z[0]
        x,y,L=[expr(i,j) for i,j in zip(h[1:],z[1:])]
        claims.append(f'{h[0]} (k := {k}) (X := {x}) (Y := {y}) (L := {L}) odd (by omega) (by omega)')
    def triple(v,p):
        x,y=p
        return x-1,y-1,min(x+y,v-x-y)-1
    for h,z in zip(a[5],b[5],strict=True):
        x,y,d=[expr(i,j) for i,j in zip(triple(a[0],h),triple(b[0],z))]
        claims.append(f'insertRow (k := {k}) (x := {x}) (y := {y}) (z := {d}) odd (by omega) (by omega) (by omega) (by omega)')
    if a[0]%3==0:
        d=expr(a[0]//3-1,b[0]//3-1)
        claims.append(f'shortOrbit (v := {v}) (k := {k}) (u := {d}) (by omega) (by omega)')
    extra='rise,' if any('rising' in c for c in claims) else 'slope,' if a[4] else ''
    res='p0'
    for i,h in enumerate(claims):
        print(f'  have p{i} := {h}')
        if i:res=f'({res}.plus p{i})'
    print(f'''  refine {res}.change ?_
  intro w
  simp only [middle,{extra}single,RP]
  ring_nf''')

print('''import Cosets

namespace Cyclic
set_option maxHeartbeats 2000000''')
for key in ('1','3','9e','9o','13e','13o','15e','15o',2,4):
    emit(key)
print('end Cyclic')
