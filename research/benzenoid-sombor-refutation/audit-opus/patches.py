"""Attack 1: rebuild both patches from the prose, as actual plane graphs with Euclidean (integer) vertex coordinates."""
import json,re
from collections import Counter
from math import isqrt,sqrt
OFF=[(0,2),(-1,1),(-1,-1),(0,-2),(1,-1),(1,1)]
def molecule(cells):
    E=Counter()
    for x,y in cells:
        X,Y=2*x+y,3*y
        V=[(X+i,Y+j) for i,j in OFF]
        for i in range(6): E[frozenset((V[i-1],V[i]))]+=1
    deg=Counter(v for e in E for v in e); per=[tuple(e) for e,m in E.items() if m==1]
    nb={}
    for u,v in per: nb.setdefault(u,[]).append(v); nb.setdefault(v,[]).append(u)
    assert all(len(t)==2 for t in nb.values()) and max(E.values())==2
    a=next(iter(nb)); p,c,n=a,nb[a][0],1
    while c!=a: p,c,n=c,[w for w in nb[c] if w!=p][0],n+1
    assert n==len(per)            # one boundary cycle, so connected (cells) and hole-free
    m=Counter(tuple(sorted(deg[v] for v in e)) for e in E)
    b33=sum(deg[u]==deg[v]==3 for u,v in per)
    ni=len(deg)-len(nb); assert len(deg)-len(E)+len(cells)==1
    return ni,b33,(m[2,2],m[2,3],m[3,3]),m[2,2]*sqrt(8)+m[2,3]*sqrt(13)+m[3,3]*sqrt(18)
def reg(r): return {(x,y) for x in range(-r,r+1) for y in range(-r,r+1) if abs(x+y)<=r}
def cutcorners(P,depths):
    # six outward support functionals in cyclic normal order; corner i lies between i and i+1
    F=[lambda x,y:x,lambda x,y:x+y,lambda x,y:y,lambda x,y:-x,lambda x,y:-x-y,lambda x,y:-y]
    M=[max(f(*p) for p in P) for f in F]; Q=set(P)
    for i,t in enumerate(depths): Q-={p for p in P if M[i]-F[i](*p)+M[(i+1)%6]-F[(i+1)%6](*p)<t}
    return Q
full1=[(a,A,l,u) for a in range(1,308) for A in range(1,308-a) for l in range(min(a,A)) for u in range(min(a,A)) if a+A+(a+A-1-l-u)<=308 and a*A-l*(l+1)//2-u*(u+1)//2>=7905] if False else None
def boxes(h,S):
    out=[]
    for a in range(1,S+1):
        for A in range(1,S-a+1):
            if a*A<h: continue
            t=max(0,2*(a+A)-1-S)      # l+u >= t; best split is even, so scan around it for all feasible
            for l in range(min(a,A)):
                for u in range(max(0,t-l),min(a,A)):
                    N=a*A-l*(l+1)//2-u*(u+1)//2
                    if N<h: break
                    out.append((a,A,l,u,N))
    return out
R7=cutcorners(reg(51),[4,4,4,4,3,3])
ext=reg(60)|{(61,y) for y in range(-61,62) if abs(61+y)<=60 and abs(y)<=60}
R10=cutcorners(ext,[4]*6)
cert=json.load(open('../certificates/patches.json'))
sites=lambda k:{(x,y) for x,l,r in cert[k] for y in range(l,r+1)}
norm=lambda P:{(x-min(a for a,_ in P),y-min(b for _,b in P)) for x,y in P}
for name,h,S,P,k,kk in [('7905',7905,308,R7,'first','7905'),('10981',10981,363,R10,'extended','10981')]:
    assert len(P)==h and (S-1)**2<12*h-3<=S*S
    bx=boxes(h,S); print(name,'boxes of semiperimeter <=S with room for h:',bx)
    assert all(N==h for *_,N in bx)
    base={(x,y) for x in range(bx[0][0]) for y in range(bx[0][1]) if bx[0][2]<=x+y<=bx[0][0]+bx[0][1]-2-bx[0][3]}
    a,b=molecule(base),molecule(P); print(' max-interior',a,'\n challenger ',b,'\n SO diff',b[3]-a[3])
    print(' equals certificate row data:',norm(sites(k))==norm(P))
src=open('../lean/Sombor.lean').read()
for nm,P in [('extended',R10),('first',R7)]:
    blk=src[src.index('def '+nm+' '):]; blk=blk[:blk.index('marks')]
    a,c,l,u=map(int,re.search(r'⟨(\d+),(\d+),(\d+),(\d+)⟩',blk).groups())
    cut={tuple(map(int,t)) for t in re.findall(r'\((\d+), (\d+)\)',blk)}
    L={(x,y) for x in range(a) for y in range(c) if l<=x+y<=a+c-2-u}-cut
    print('Lean',nm,'same cells up to translation:',norm(L)==norm(P),len(L),len(cut))
def images(P):
    out=[]
    for k in range(12):
        Q=P
        for _ in range(k%6): Q={(-y,x+y) for x,y in Q}
        if k>5: Q={(y,x) for x,y in Q}
        out.append(norm(Q))
    return out
print('7905 certificate/Lean patch congruent to mine:',norm(sites('first')) in images(R7),norm(L) in images(R7))
