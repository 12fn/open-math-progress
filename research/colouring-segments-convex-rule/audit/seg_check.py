# referee's own check: 10-point set, ray condition, extension lemma s=4..9 (exact integers)
import itertools, sys
P0=[(963,266),(803,595),(134,990),(-480,877),(-872,488),(-988,-154),(-484,-874),(-62,-998),(888,-459),(-78,-33)]
T={3:"14 24 34 35 36 39 49",2:"12 13 23 26 27 29",0:"07 08 18 28 38 48 78 89",4:"05 15 25 45 46 56 57 58 59",1:"01 02 03 04 09 16 17 19",9:"06 37 47 67 68 69 79"}
def o(a,b,c):
    v=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]); return (v>0)-(v<0)
def meet(P,e,f):
    if set(e)&set(f): return True
    a,b=(P[i] for i in e); c,d=(P[i] for i in f)
    return o(a,b,c)*o(a,b,d)<0 and o(c,d,a)*o(c,d,b)<0
def genpos(P): return all(o(*t) for t in itertools.combinations(P,3))
def valid(P,cl):
    allE=sorted(e for c in cl for e in c)
    assert allE==sorted(itertools.combinations(range(len(P)),2)),"not a partition"
    return all(meet(P,e,f) for c in cl for e,f in itertools.combinations(c,2))
def maxconvex(P):
    # largest subset in convex position: for each lowest point p, DP over convex chains, O(n^4) with memo
    from functools import lru_cache
    best=0; n=len(P); w=None
    for p in range(n):
        A=[q for q in range(n) if (P[q][1],P[q][0])>(P[p][1],P[p][0])]
        import functools
        A.sort(key=functools.cmp_to_key(lambda a,b:-o(P[p],P[a],P[b])))
        L={}
        for j,b in enumerate(A):
            L[p,b]=2
            for a in A[:j]:
                m=3
                L[a,b]=max([L[c,a]+1 for c in A[:A.index(a)] if o(P[c],P[a],P[b])>0]+[3])
        if L: best=max(best,max(L.values()))
    return best
s_of=lambda m:max(s for s in range(99) if s*(s+1)//2<=m)
cl=[sorted((int(x[0]),int(x[1])) for x in v.split()) for v in T.values()]; ap=list(T)
print("genpos",genpos(P0),"valid",valid(P0,cl),"classes",len(cl),"max convex",maxconvex(P0))
print("9 in tri 0,2,6:",o(P0[0],P0[2],P0[9]),o(P0[2],P0[6],P0[9]),o(P0[6],P0[0],P0[9]))
d=(-1564,-9877)
def ray(P,a,e,d):
    # ray from P[a] in direction d meets relative interior of e (or a in e)
    if a in e: return True
    p=P[a];q=(p[0]+d[0],p[1]+d[1]); b,c=P[e[0]],P[e[1]]
    x,y=o(p,q,b),o(p,q,c)
    if x*y>=0: return False
    # intersection param t>0 : sign
    den=d[0]*(c[1]-b[1])-d[1]*(c[0]-b[0]); num=(b[0]-p[0])*(c[1]-b[1])-(b[1]-p[1])*(c[0]-b[0])
    return num*den>0
print("ray condition:",all(ray(P0,a,e,d) for a,c in zip(ap,cl) for e in c))
u0=(-d[1],d[0]) # one of two directions across d
def build(smax,sgn=1,W=1000,D=10**7):
    P=list(P0); classes=[list(c) for c in cl]; apex=list(ap); s=4
    u=(sgn*u0[0],sgn*u0[1]); dot=lambda p:p[0]*u[0]+p[1]*u[1]
    Y0=sorted([i for i in range(10) if i not in apex],key=lambda i:-dot(P0[i])); Yarc=[]
    tot=smax*(smax+1)//2-10; j=0
    while s<smax:
        block=[]
        for _ in range(s+1):
            x=2*j-tot; j+=1
            # position D*d + W-spaced u, minus parabola*d ; irregular offset for general position
            h=D*10**4-x*x*7
            P.append((h*d[0]+x*u[0]*W+ (j*j*j)%17, h*d[1]+x*u[1]*W+(j*j)%13)); block.append(len(P)-1)
        Y=Y0+Yarc
        for a,c in zip(apex,classes): c+= [(a,b) for b in block]
        for r in range(1,s+1):
            m=s+1-r; ir=block[r-1]; ir1=block[r]
            c=[(Y[l-1],ir) for l in range(1,m+1)]+[(Y[l-1],ir1) for l in range(m,s+1)]+[(ir,b) for b in block[r:]]
            classes.append(c); apex.append(ir)
        Yarc.append(block[-1]); s+=1
    return P,[sorted(tuple(sorted(e)) for e in c) for c in classes],apex
if __name__=="__main__":
  for sgn in (1,-1):
    for s in range(5,10):
        P,C,A=build(s,sgn)
        m=maxconvex(P)
        print("sgn",sgn,"s",s,"n",len(P),"genpos",genpos(P),"valid",valid(P,C),"colours",len(C),"apexes distinct",len(set(A))==len(A),"m",m,"predicted",len(P)-s_of(m),flush=True)
