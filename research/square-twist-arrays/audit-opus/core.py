# independent flat-fold verifier: slab decomposition, exact rationals, metric diag(1,M)
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
import bisect
def area2(p): return sum(p[i][0]*p[(i+1)%len(p)][1]-p[(i+1)%len(p)][0]*p[i][1] for i in range(len(p)))
def trace(segs):
    """faces of planar straight-line graph given by segments (split at all contacts). returns CCW bounded faces"""
    segs=[(tuple(a),tuple(b)) for a,b in segs]
    out=set()
    def cr(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    for a,b in segs:
        pts={a,b}
        for c,d in segs:
            if (c,d)==(a,b): continue
            for q in (c,d):
                if cr(a,b,q)==0 and min(a[0],b[0])<=q[0]<=max(a[0],b[0]) and min(a[1],b[1])<=q[1]<=max(a[1],b[1]): pts.add(q)
            s1,s2=cr(a,b,c),cr(a,b,d); s3,s4=cr(c,d,a),cr(c,d,b)
            assert not(s1*s2<0 and s3*s4<0),"proper crossing"
        pts=sorted(pts)
        for p,q in zip(pts,pts[1:]): out.add((p,q))
    nb=defaultdict(list)
    for p,q in out: nb[p].append(q); nb[q].append(p)
    def half(d): return 0 if (d[1]>0 or (d[1]==0 and d[0]>0)) else 1
    import functools
    def cmp(u,v):
        if half(u)!=half(v): return half(u)-half(v)
        c=u[0]*v[1]-u[1]*v[0]; return -1 if c>0 else 1
    for p in nb:
        nb[p].sort(key=functools.cmp_to_key(lambda x,y:cmp((x[0]-p[0],x[1]-p[1]),(y[0]-p[0],y[1]-p[1]))))
    seen=set(); faces=[]
    for p in nb:
        for q in nb[p]:
            if (p,q) in seen: continue
            cyc=[];a,b=p,q
            while (a,b) not in seen:
                seen.add((a,b));cyc.append(a)
                i=nb[b].index(a); a,b=b,nb[b][i-1]
            if area2(cyc)>0: faces.append(cyc)
    # drop straight vertices? keep edges, but merge none
    return faces
class Fold:
    def __init__(s,faces,M=1,root=0):
        s.P=[[tuple(map(F,v)) for v in f] for f in faces];s.M=M;n=len(faces)
        for p in s.P:
            assert area2(p)>0
            for i in range(len(p)):
                a,b,c=p[i-1],p[i],p[(i+1)%len(p)]
                assert (b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0])>=0,"nonconvex"
        halfedge={}
        for f,p in enumerate(s.P):
            for i in range(len(p)):
                k=(p[i],p[(i+1)%len(p)]); assert k not in halfedge; halfedge[k]=(f,i)
        s.nb=[[None]*len(p) for p in s.P]; s.creases=[]
        for (a,b),(f,i) in halfedge.items():
            if (b,a) in halfedge:
                s.nb[f][i]=halfedge[(b,a)][0]
                if f<halfedge[(b,a)][0]: s.creases.append((f,halfedge[(b,a)][0]))
        # maps as affine (A,t): x-> A x + t
        T=[None]*n; T[root]=((F(1),F(0),F(0),F(1)),(F(0),F(0))); s.par=[0]*n
        def refl(a,b):
            d=(b[0]-a[0],b[1]-a[1]);N=d[0]**2+M*d[1]**2
            A=(2*d[0]*d[0]/N-1,2*d[0]*d[1]*M/N,2*d[1]*d[0]/N,2*d[1]*d[1]*M/N-1)
            t=(a[0]-A[0]*a[0]-A[1]*a[1],a[1]-A[2]*a[0]-A[3]*a[1]);return A,t
        def comp(X,Y):
            (A,t),(B,u)=X,Y
            return ((A[0]*B[0]+A[1]*B[2],A[0]*B[1]+A[1]*B[3],A[2]*B[0]+A[3]*B[2],A[2]*B[1]+A[3]*B[3]),(A[0]*u[0]+A[1]*u[1]+t[0],A[2]*u[0]+A[3]*u[1]+t[1]))
        st=[root]
        while st:
            f=st.pop();p=s.P[f]
            for i,g in enumerate(s.nb[f]):
                if g is None: continue
                U=comp(T[f],refl(p[i],p[(i+1)%len(p)]))
                if T[g] is None: T[g]=U;s.par[g]=1-s.par[f];st.append(g)
                else: assert T[g]==U and s.par[g]==1-s.par[f],"fold does not close"
        assert all(t is not None for t in T)
        s.T=T
        s.G=[[(A[0]*x+A[1]*y+t[0],A[2]*x+A[3]*y+t[1]) for x,y in p] for p,(A,t) in zip(s.P,T)]
        s.arr()
    def arr(s):
        E=set()
        for g in s.G:
            for i in range(len(g)):
                a,b=sorted((g[i],g[(i+1)%len(g)]));E.add((a,b))
        E=list(E);X={v[0] for g in s.G for v in g}
        for (a,b),(c,d) in combinations(E,2):
            if b[0]<=c[0] or d[0]<=a[0] : continue
            u=(b[0]-a[0],b[1]-a[1]);v=(d[0]-c[0],d[1]-c[1]);D=u[0]*v[1]-u[1]*v[0]
            if D==0: continue
            t=((c[0]-a[0])*v[1]-(c[1]-a[1])*v[0])/D
            w=((c[0]-a[0])*u[1]-(c[1]-a[1])*u[0])/D
            if 0<=t<=1 and 0<=w<=1: X.add(a[0]+t*u[0])
        X=sorted(X);s.cells=set();s.edges=set();s.nregions=0;s.nedges=0
        chains=[]
        for g in s.G:
            es=[]
            for i in range(len(g)):
                a,b=g[i],g[(i+1)%len(g)]
                es.append((a,b,i))
            chains.append(es)
        prev=None
        def ev(a,b,x): return a[1]+(b[1]-a[1])*(x-a[0])/(b[0]-a[0])
        def add(S1,S2,h1,h2):
            """S1,S2 face sets; h1[f]=edge index for vanishing f from S1..."""
            s.nedges+=1
            def side(Sa,Sb,h):
                van=Sa-Sb;pr=set()
                for f in van:
                    i=h(f);g=s.nb[f][i]
                    if g is not None:
                        assert g in van,"hinge partner missing"
                        pr.add((min(f,g),max(f,g)))
                return frozenset(pr)
            a=side(S1,S2,h1);b=side(S2,S1,h2)
            if a or b: s.edges.add((frozenset(S1&S2),a,b))
        s.where={}
        for x0,x1 in list(zip(X,X[1:]))+[(X[-1],None)]:
            cur=[]
            if x1 is not None:
                xm=(x0+x1)/2;iv={}
                for f,es in enumerate(chains):
                    r=[]
                    for a,b,i in es:
                        lo,hi=min(a[0],b[0]),max(a[0],b[0])
                        if lo<=x0 and hi>=x1 and lo<hi: r.append((ev(a,b,xm),i,a,b))
                    if r:
                        assert len(r)==2; r.sort(key=lambda t:t[0]);iv[f]=r
                vals=sorted({t[0] for r in iv.values() for t in r})
                rep={}
                for r in iv.values():
                    for t in r: rep[t[0]]=(t[2],t[3])
                cells=[]
                for v,w in zip(vals,vals[1:]):
                    S=frozenset(f for f,r in iv.items() if r[0][0]<=v and r[1][0]>=w)
                    cells.append(S);s.nregions+=1
                    if S: 
                        s.cells.add(S); s.where.setdefault(S,[]).append((x0,x1,ev(*rep[v],x0),ev(*rep[w],x0),ev(*rep[v],x1),ev(*rep[w],x1)))
                cc=[frozenset()]+cells+[frozenset()]
                for j,v in enumerate(vals):
                    add(cc[j],cc[j+1],lambda f:iv[f][1][1],lambda f:iv[f][0][1])
                for (v,w),S in zip(zip(vals,vals[1:]),cells):
                    y=[ev(*rep[v],x0),ev(*rep[w],x0),ev(*rep[v],x1),ev(*rep[w],x1)]
                    cur.append((y,S))
            L=[(y[2],y[3],S) for y,S in prev] if prev else []
            R=[(y[0],y[1],S) for y,S in cur]
            ys=sorted({v for l in (L,R) for q in l for v in q[:2]})
            def vert(f,x=x0):
                r=[i for a,b,i in chains[f] if a[0]==b[0]==x]
                assert len(r)==1;return r[0]
            iL=iR=0
            L=[q for q in L if q[0]<q[1]];R=[q for q in R if q[0]<q[1]]
            for v,w in zip(ys,ys[1:]):
                while iL<len(L) and L[iL][1]<=v: iL+=1
                while iR<len(R) and R[iR][1]<=v: iR+=1
                sl=L[iL][2] if iL<len(L) and L[iL][0]<=v else frozenset()
                sr=R[iR][2] if iR<len(R) and R[iR][0]<=v else frozenset()
                if sl!=sr: add(sl,sr,vert,vert)
            prev=cur
        s.pairs=sorted({p for S in s.cells for p in combinations(sorted(S),2)})
        s.stats=dict(faces=len(s.G),regions=s.nregions,cells=len(s.cells),segments=s.nedges,edges=len(s.edges),pairs=len(s.pairs),layers=max(map(len,s.cells)),
          tt=sum(len(a)*(len(a)-1)//2+len(b)*(len(b)-1)//2 for _,a,b in s.edges))
    # ---- verification of explicit stacks
    def check(s,order):
        """order(S)-> list bottom to top. returns dict pair->bool, raises on violation"""
        lt={}
        st={}
        for S in s.cells:
            o=order(S);assert set(o)==set(S) and len(o)==len(S),("not a permutation",o,S)
            st[S]={f:i for i,f in enumerate(o)}
            for i in range(len(o)):
                for j in range(i+1,len(o)):
                    a,b=o[i],o[j]
                    k,v=((a,b),True) if a<b else ((b,a),False)
                    assert lt.setdefault(k,v)==v,("through inconsistency",k)
        s.checkpairs(lt);return lt
    def checkpairs(s,lt):
        L=lambda a,b: lt[(a,b)] if a<b else not lt[(b,a)]
        for T,A,B in s.edges:
            for side in (A,B):
                for f,g in side:
                    for t in T: assert L(f,t)==L(g,t),("taco-tortilla",f,g,t)
                for (f,g),(p,q) in combinations(side,2):
                    n=L(f,p)+L(f,q)+L(g,p)+L(g,q)
                    assert n%2==0,("taco-taco",f,g,p,q)
    def solver(s):
        from pysat.solvers import Cadical153,Glucose4
        S=Glucose4();v={p:i+1 for i,p in enumerate(s.pairs)}
        def l(a,b): return v[(a,b)] if a<b else -v[(b,a)]
        s.l=l;tr=set()
        for c in s.cells:
            for t in combinations(sorted(c),3): tr.add(t)
        for a,b,c in tr:
            S.add_clause([-l(a,b),-l(b,c),-l(c,a)]);S.add_clause([l(a,b),l(b,c),l(c,a)])
        for T,A,B in s.edges:
            for side in (A,B):
                for f,g in side:
                    for t in T:
                        S.add_clause([-l(f,t),l(g,t)]);S.add_clause([l(f,t),-l(g,t)])
                for (f,g),(p,q) in combinations(side,2):
                    w=[l(f,p),l(f,q),l(g,p),l(g,q)]
                    for m in range(16):
                        if bin(m).count('1')%2: S.add_clause([-w[i] if m>>i&1 else w[i] for i in range(4)])
        return S
    def mv(s,f,g,valley):
        """literal: valley => face-down (par 1) above face-up"""
        u,d=(f,g) if s.par[f]==0 else (g,f)
        return s.l(u,d) if valley else s.l(d,u)
