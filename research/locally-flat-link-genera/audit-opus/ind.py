"""Independent invariants from PD (Goeritz/Fox/fusion) and braid Seifert matrices. No author code imported."""
import json,re,itertools,random
from fractions import Fraction as Q
from math import gcd
P=2**61-1
def J(s): return json.loads(s.replace('{','[').replace('}',']'))
def bdet(M):
    M=[r[:] for r in M];n=len(M);s=1;prev=1
    for k in range(n-1):
        if M[k][k]==0:
            z=next((i for i in range(k+1,n) if M[i][k]),None)
            if z is None:return 0
            M[k],M[z]=M[z],M[k];s=-s
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[-1][-1] if n else 1
def inertia(A):
    """congruence diagonalisation over Q -> (pos,neg,zero)"""
    A=[[Q(x) for x in r] for r in A];n=len(A);pos=neg=0;act=list(range(n))
    while act:
        i=next((i for i in act if A[i][i]!=0),None)
        if i is None:
            pr=next(((i,j) for i in act for j in act if A[i][j]!=0),None)
            if pr is None:break
            i,j=pr
            for k in range(n):A[i][k]+=A[j][k]
            for k in range(n):A[k][i]+=A[k][j]
        p=A[i][i]
        if p>0:pos+=1
        else:neg+=1
        act.remove(i)
        for a in act:
            f=A[a][i]/p
            if f:
                for b in range(n):A[a][b]-=f*A[i][b]
        for a in act:A[a][i]=A[i][a]=Q(0)
    return pos,neg,len(act)
class PD:
    def __init__(s,row):
        s.c=J(row['pd_notation_vector']);n=len(s.c);lk=J(row['linking_matrix'])
        # components: union over opposite ports
        par={i:i for i in range(1,2*n+1)}
        def f(x):
            while par[x]!=x:x=par[x]
            return x
        for a,b,c,d in s.c:
            par[f(a)]=f(c);par[f(b)]=f(d)
        cl={}
        for i in par:cl.setdefault(f(i),[]).append(i)
        s.comp=sorted(cl.values());s.lab={x:i for i,C in enumerate(s.comp) for x in C}
        for C in s.comp:assert C==list(range(C[0],C[-1]+1))
        nx={x:(x+1 if x+1 in C else C[0]) for C in s.comp for x in C}
        amb=[];s.sg=[]
        for i,(a,b,c,d) in enumerate(s.c):
            assert nx[a]==c
            bd,db=nx[b]==d,nx[d]==b
            assert bd or db
            if bd and db:amb.append(i);s.sg.append(0)
            else:s.sg.append(1 if db else -1)
        # an ambiguous crossing sits on a 2-label component's overstrand; resolve by port usage then linking
        sols=[]
        for ch in itertools.product((1,-1),repeat=len(amb)):
            sg=s.sg[:]
            for i,x in zip(amb,ch):sg[i]=x
            ins=[];outs=[]
            for (a,b,c,d),x in zip(s.c,sg):
                ins+=[a,d if x>0 else b];outs+=[c,b if x>0 else d]
            if len(set(ins))==2*n==len(set(outs)):
                L=[[0]*len(s.comp) for _ in s.comp]
                for (a,b,c,d),x in zip(s.c,sg):
                    i,j=s.lab[a],s.lab[b]
                    if i!=j:L[i][j]+=x;L[j][i]+=x
                if L==[[2*y for y in r] for r in lk]:sols.append(sg)
        s.nsol=len(sols);assert sols,'orientation/linking mismatch'
        s.sg=sols[0];s.lk=lk;s.n=n
    def faces(s):
        # corners (i,k) between port k and k+1 ccw
        where={}
        for i,x in enumerate(s.c):
            for k,a in enumerate(x):where.setdefault(a,[]).append((i,k))
        seen={};nf=0
        for i in range(s.n):
            for k in range(4):
                if (i,k) in seen:continue
                h=(i,k)
                while h not in seen:
                    seen[h]=nf
                    # corner between ports k and k+1: travel along edge at port k+1, arrive elsewhere; next corner
                    e=(h[0],(h[1]+1)%4);a=s.c[e[0]][e[1]]
                    o=[y for y in where[a] if y!=e]
                    o=o[0] if o else e
                    h=(o[0],o[1])
                nf+=1
        assert nf==s.n+2,(nf,s.n)
        return seen,nf
    def signature(s,colour=0):
        """Gordon-Litherland via checkerboard; returns (sig,null,|det|)"""
        F,nf=s.faces();col={}
        st=[(0,0)];adj={}
        for i in range(s.n):
            for k in range(4):
                adj.setdefault(F[i,k],set()).add(F[i,(k+1)%4]);adj.setdefault(F[i,(k+1)%4],set()).add(F[i,k])
        while st:
            f,c=st.pop()
            if f in col:assert col[f]==c;continue
            col[f]=c;st+=[(g,1-c) for g in adj[f]]
        W=[f for f in col if col[f]==colour];ix={f:i for i,f in enumerate(W)}
        G=[[0]*len(W) for _ in W];mu=0
        for i in range(s.n):
            ks=[k for k in range(4) if col[F[i,k]]==colour];k=ks[0]
            # corner 0 (between under-in a and b): sweeping overstrand ccw hits corners 1->? over ports 1,3; rotate over (1->2) ccw covers corner 1 and 3
            eta=1 if k%2==1 else -1
            f,g=ix[F[i,ks[0]]],ix[F[i,ks[1]]]
            if f!=g:
                G[f][g]-=eta;G[g][f]-=eta;G[f][f]+=eta;G[g][g]+=eta
            # type II: surface (other colour) not orientable-compatible at crossing.
            # The surface is the shaded one = other colour. corners k'=other parity. strands bounding shaded corner
            kk=(k+1)%4
            inp={0,3 if s.sg[i]>0 else 1}
            # shaded corner between ports kk,kk+1: coherent iff one in, one out
            coh=((kk in inp)!=((kk+1)%4 in inp))
            if not coh:mu+=eta
        G=[r[1:] for r in G[1:]]
        p,n,z=inertia(G);d=abs(bdet(G)) if G else 1
        return p-n,mu,z,d
    def alex(s,t,mod=P):
        """|minor| of Fox matrix (single variable) at t mod prime"""
        # arcs: over arcs
        par={i:i for i in range(1,2*s.n+1)}
        def f(x):
            while par[x]!=x:x=par[x]
            return x
        for a,b,c,d in s.c:par[f(b)]=f(d)
        ids={r:i for i,r in enumerate(sorted({f(x) for x in par}))};m=len(ids)
        M=[]
        for (a,b,c,d),x in zip(s.c,s.sg):
            r=[0]*m;o=ids[f(b)]
            # out = over^{-+} in over^{+-};  abelianised Fox row
            r[o]+=1-t
            if x>0:   # x_c = o^-1 a o or inverse; choose one convention and swap for negative
                r[ids[f(a)]]+=t;r[ids[f(c)]]-=1
            else:
                r[ids[f(a)]]-=1;r[ids[f(c)]]+=t
            M.append(r)
        # delete column & row (a diagram component w/o undercrossings gives m>n? handle)
        if m!=s.n:return None
        return moddet([r[1:] for r in M[1:]],mod)
    def fuse_arf(s):
        """proper link: oriented-smooth r-1 crossings between distinct comps to get a knot, Arf from det mod 8"""
        succ={}
        for (a,b,c,d),x in zip(s.c,s.sg):
            succ[a]=c
            if x>0:succ[d]=b
            else:succ[b]=d
        def cyc(S):
            lab={};k=0
            for i in S:
                if i in lab:continue
                while i not in lab:lab[i]=k;i=S[i]
                k+=1
            return lab,k
        smooth=set();lab,k=cyc(succ)
        for i,((a,b,c,d),x) in enumerate(zip(s.c,s.sg)):
            if k==1:break
            oi,oo=(d,b) if x>0 else (b,d)
            if lab[a]!=lab[oi]:
                succ[a],succ[oi]=succ[oi],succ[a];smooth.add(i);lab,k=cyc(succ)
        assert k==1
        # determinant by Goeritz-like: use Fox at t=-1 for the smoothed diagram
        par={i:i for i in range(1,2*s.n+1)}
        def f(x):
            while par[x]!=x:x=par[x]
            return x
        rel=[]
        for i,((a,b,c,d),x) in enumerate(zip(s.c,s.sg)):
            oi,oo=(d,b) if x>0 else (b,d)
            if i in smooth:par[f(a)]=f(oo);par[f(oi)]=f(c)
            else:par[f(b)]=f(d);rel.append((a,b,c))
        roots=sorted({f(x) for x in par});ids={r:i for i,r in enumerate(roots)}
        M=[]
        for a,b,c in rel:
            r=[0]*len(roots);r[ids[f(b)]]+=2;r[ids[f(a)]]-=1;r[ids[f(c)]]-=1;M.append(r)
        if len(roots)!=len(M):return None  # knot diagram with m arcs = crossings (0-crossing: 1 arc)
        d=abs(bdet([r[1:] for r in M[1:]])) if len(M)>1 else 1
        assert d%2
        return 0 if d%8 in(1,7) else 1
def moddet(M,p):
    M=[[x%p for x in r] for r in M];n=len(M);d=1
    for k in range(n):
        z=next((i for i in range(k,n) if M[i][k]),None)
        if z is None:return 0
        if z!=k:M[k],M[z]=M[z],M[k];d=-d
        d=d*M[k][k]%p;iv=pow(M[k][k],-1,p)
        for i in range(k+1,n):
            f=M[i][k]*iv%p
            if f:M[i]=[(x-f*y)%p for x,y in zip(M[i],M[k])]
    return d%p
def valex(V,t,p=P):
    n=len(V);return moddet([[V[i][j]-t*V[j][i] for j in range(n)] for i in range(n)],p)
def sym(V):return [[V[i][j]+V[j][i] for j in range(len(V))] for i in range(len(V))]
def same_alex(f,g,p=P,span=60):
    """f(t)=+-t^k g(t) tested at fixed random points: k determined at first, verified on others"""
    rnd=random.Random(5);ts=[rnd.randrange(2,p) for _ in range(5)]
    a=[f(t) for t in ts];b=[g(t) for t in ts]
    if None in a+b:return None
    if not any(a) and not any(b):return True
    for k in range(-span,span+1):
        for e in(1,-1):
            if all((x-e*y*pow(t,k,p))%p==0 for x,y,t in zip(a,b,ts)):return True
    return False
def braidV(n,w):
    """closed braid Seifert matrix (Collins type); variant fixed by calibration below"""
    last={};gen=[]
    for i,x in enumerate(w):
        k=abs(x)
        if k in last:gen.append((k,last[k],i))
        last[k]=i
    m=len(gen);V=[[0]*m for _ in gen];sg=lambda i:1 if w[i]>0 else -1
    for a,(k,i,j) in enumerate(gen):
        V[a][a]=-(sg(i)+sg(j))//2
        for b,(l,u,v) in enumerate(gen):
            if l==k and u==j:      # b follows a, share crossing j
                if sg(j)>0:V[a][b]+=1
                else:V[b][a]-=1
            if l==k+1:
                if i<u<j<v:V[b][a]+=CH[0]
                if u<i<v<j:V[b][a]+=CH[1]
    return V
CH=[-1,1]
