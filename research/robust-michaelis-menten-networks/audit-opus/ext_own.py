"""Sections 7 and 9 tested pointwise with exact rationals, random rates."""
import random,sys
sys.dont_write_bytecode=True
import enum_own as O
from fractions import Fraction as Fr
from collections import Counter
def inv(M):
    n=len(M);A=[r[:]+[Fr(i==j) for j in range(n)] for i,r in enumerate(M)]
    for j in range(n):
        p=next(i for i in range(j,n) if A[i][j]); A[j],A[p]=A[p],A[j]
        q=A[j][j];A[j]=[v/q for v in A[j]]
        for i in range(n):
            if i!=j and A[i][j]: q=A[i][j];A[i]=[v-q*w for v,w in zip(A[i],A[j])]
    return [r[n:] for r in A]
def poly(vals,ts,p):
    for i in range(p+1,len(ts)):
        pred=Fr(0)
        for a in range(p+1):
            w=Fr(1)
            for b in range(p+1):
                if a!=b: w*=(ts[i]-ts[b])/(ts[a]-ts[b])
            pred+=w*vals[a]
        if pred!=vals[i]: return False
    return True
XS=[Fr(v) for v in (1,2,3,5,7,11,Fr(1,2),Fr(1,3))]; TS=[1/v for v in XS]
rng=random.Random(3)
def strong(n,ed):
    return all(len(O.reach(n,ed,(i,)))==n for i in range(n))
def stationary(n):
    pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    E=[(i,j,l) for i,j in pairs for l in (0,1) if rng.random()<.25]
    Rl=[(i,l,tuple(sorted(rng.sample(range(n),rng.randint(1,min(2,n)))))) for i in range(n) for l in (0,1) if rng.random()<.3]
    if not Rl: return
    cont=E+[(i,j,l) for i,l,s in Rl for j in s]
    if not strong(n,cont): return
    ml=[];sl=[]
    for _ in range(2):
        k=[Fr(rng.randint(1,10**6)) for _ in E]; kr=[Fr(rng.randint(1,10**6)) for _ in Rl]
        sp=[[rng.randint(1,5) for _ in s] for _,_,s in Rl]
        ms=[];ss=[]
        for x in XS:
            M=[[Fr(0)]*n for _ in range(n)];R=[[Fr(0)]*n for _ in range(n)]
            for (a,b,l),q in zip(E,k): M[a][a]+=q*x**l;M[a][b]-=q*x**l
            for (i,l,s),q,w in zip(Rl,kr,sp):
                M[i][i]+=q*x**l
                for j,v in zip(s,w): R[i][j]+=q*x**l*Fr(v,sum(w))
            G=inv(M);Q=[[M[i][j]-R[i][j] for j in range(n)] for i in range(n)]
            b=[sum(r) for r in R]
            # solve uQ=0, ub=1
            A=[[Q[j][i] for j in range(n)] for i in range(n)];A[-1]=b[:]
            u=[r[-1] for r in inv(A)]
            h=[sum(r) for r in G]
            ms.append(sum(u));ss.append(sum(p*q for p,q in zip(u,h)))
        ml.append(poly(ms,TS,1));sl.append(poly(ss,TS,2))
    KE=E+[(i,n,l) for i,l,s in Rl]
    cnt=O.closed(n,KE,0)+O.closed(n,KE,1)==n
    # mean test: tree degrees toward i in the continuing graph
    import itertools
    Z=set();TT=set()
    out=[[e for e in cont if e[0]==i] for i in range(n)]
    for i in range(n):
        for c in itertools.product(*[out[j] if j!=i else [None] for j in range(n)]):
            good=True
            for s in range(n):
                seen=set();v=s
                while v!=i:
                    if v in seen: good=False;break
                    seen.add(v);v=c[v][1]
                if not good:break
            if good:
                d=sum(e[2] for e in c if e);TT.add(d)
                for a,l,_ in Rl:
                    if a==i: Z.add(d+l)
    crit=len(Z)==1 and TT<={max(Z),max(Z)-1}
    return crit,all(ml),cnt,all(ml) and all(sl)
def reversible(n):
    h=[0]
    for _ in range(n-1): h.append(max(0,rng.choice(h)+rng.choice((-1,0,0,1))))
    P=[]
    for i in range(n):
        for j in range(i):
            if abs(h[i]-h[j])<=1 and rng.random()<.6:
                P.append((i,j,max(h[i],h[j])+(rng.randint(0,1) if h[i]==h[j] else 0)))
    for i in range(n):
        if rng.random()<.4: P.append((i,n,h[i]+rng.randint(0,1)))
    E=[]
    for i,j,d in P:
        E.append((i,j,d-h[i]))
        if j<n:E.append((j,i,d-h[j]))
    supp=tuple(sorted(rng.sample(range(n),1 if rng.random()<.6 else min(2,n))))
    if not O.ok(n,E,supp): return
    # active edges: simple undirected path support->ground
    act=set()
    def dfs(v,seen,used):
        if v==n: act.update(used);return
        for q,(i,j,d) in enumerate(P):
            w=j if i==v else i if j==v else None
            if w is not None and w not in seen: dfs(w,seen|{w},used+[q])
    for s in supp: dfs(s,{s},[])
    AV={n}|{v for q in act for v in P[q][:2]}
    import itertools
    deg=set()
    for S in itertools.combinations(sorted(act),len(AV)-1):
        par={v:v for v in AV}
        def f(v):
            while par[v]!=v:v=par[v]
            return v
        ok=True
        for q in S:
            a,b=f(P[q][0]),f(P[q][1])
            if a==b: ok=False;break
            par[a]=b
        if ok:deg.add(sum(P[q][2] for q in S))
    single=len(deg)==1
    ml=[];sl=[]
    for tr in range(3):
        g=[Fr(rng.randint(1,10**6)) if tr else Fr(1) for _ in P];w=[Fr(rng.randint(1,10**6)) for _ in range(n)]
        ms=[];ss=[];vs=[]
        for x in XS:
            M=[[Fr(0)]*n for _ in range(n)]
            for (i,j,d),q in zip(P,g):
                for a,b in ((i,j),(j,i)):
                    if a<n:
                        r=q*x**(d-h[a])/w[a];M[a][a]+=r
                        if b<n:M[a][b]-=r
            G=inv(M);u=[sum(G[i][j] for i in supp) for j in range(n)]
            hh=[sum(r) for r in G];ms.append(sum(u));ss.append(sum(p*q for p,q in zip(u,hh)));vs.append(u)
        ml.append(poly(ms,TS,1));sl.append(poly(ss,TS,2))
        if tr==0: occ=all(poly([v[j] for v in vs],TS,1) for j in range(n))
    cnt=O.closed(n,E,0)+O.closed(n,E,1)==n
    global LAST; LAST=(n,h,P,supp,sorted(act),deg,occ,ml,sl)
    return single and occ,all(ml),cnt,all(ml) and all(sl)
for nm,fn,N in (('stationary',stationary,{1:200,2:20000,3:60000}),('reversible',reversible,{2:5000,3:40000,4:40000})):
    for n,k in N.items():
        C=Counter()
        for _ in range(k):
            r=fn(n)
            if r: C[r]+=1
        print(nm,n,'(mean test, mean algebra, count, joint algebra)',dict(C)); 
        assert all(a==b and c==d for a,b,c,d in C); sys.stdout.flush()
