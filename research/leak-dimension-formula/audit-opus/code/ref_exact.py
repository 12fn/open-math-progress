"""Referee's own test, exact rational arithmetic at random integer points (no modular step). Written from the definitions.
For each (graph, In, Out, L): d(L) from the definition (rank of the Jacobian in rates and leaks), then
 T1  criterion of Theorem 1 at ONE generic A per model (new d for each L); T1' one-missed-sink drop formula (EXTENSION)
 T2  d(L) <= min(d(V), |E|+nu);  T3  equality if maximal;  L3  rank A[V-T,V-L] on Lambda_L
 RED reduction of section 1;  SRC  source convention (drop outputs no input reaches);  DIV  map divided by common factors
usage: ref_exact.py N all|COUNT SEED"""
import sys,itertools,random,collections
from fractions import Fraction as F
from math import gcd
n0=int(sys.argv[1]); mode=sys.argv[2]; R=random.Random(int(sys.argv[3]))
def rank(M):
    M=[r[:] for r in M]; rk=0; nc=len(M[0]) if M else 0
    # integer fraction-free elimination
    I=[]
    for r in M:
        l=1
        for x in r:
            if isinstance(x,F): l=l*x.denominator//gcd(l,x.denominator)
        r=[int(x*l) for x in r]
        if any(r): I.append(r)
    for c in range(nc):
        p=next((k for k in range(rk,len(I)) if I[k][c]),None)
        if p is None: continue
        I[rk],I[p]=I[p],I[rk]; P=I[rk]
        for k in range(rk+1,len(I)):
            if I[k][c]:
                a,b=P[c],I[k][c]; g=gcd(a,b); a//=g; b//=g; r=[a*x-b*y for x,y in zip(I[k],P)]
                g=0
                for x in r: g=gcd(g,x)
                I[k]=[x//g for x in r] if g>1 else r
        rk+=1
    return rk
def inv(M):
    n=len(M); A=[[F(x) for x in r]+[F(int(i==j)) for j in range(n)] for i,r in enumerate(M)]; det=F(1)
    for c in range(n):
        p=next((k for k in range(c,n) if A[k][c]),None)
        if p is None: return None,0
        if p!=c: A[c],A[p]=A[p],A[c]; det=-det
        det*=A[c][c]; q=A[c][c]; A[c]=[x/q for x in A[c]]
        for k in range(n):
            if k!=c and A[k][c]: f=A[k][c]; A[k]=[x-f*y for x,y in zip(A[k],A[c])]
    return [r[n:] for r in A],det
def null(M,nc):  # basis of {x: M x=0}
    A=[[F(x) for x in r] for r in M]; piv=[]; rk=0
    for c in range(nc):
        p=next((k for k in range(rk,len(A)) if A[k][c]),None)
        if p is None: continue
        A[rk],A[p]=A[p],A[rk]; q=A[rk][c]; A[rk]=[x/q for x in A[rk]]
        for k in range(len(A)):
            if k!=rk and A[k][c]: f=A[k][c]; A[k]=[x-f*y for x,y in zip(A[k],A[rk])]
        piv.append(c); rk+=1
    B=[]
    for c in range(nc):
        if c in piv: continue
        x=[F(0)]*nc; x[c]=F(1)
        for k,pc in enumerate(piv): x[pc]=-A[k][c]
        B.append(x)
    return B
def up(E,o,V):
    S={o}; ch=True
    while ch:
        ch=False
        for j,i in E:
            if i in S and j not in S: S.add(j); ch=True
    return S
def down(E,X):
    S=set(X); ch=True
    while ch:
        ch=False
        for j,i in E:
            if j in S and i not in S: S.add(i); ch=True
    return S
def jac(V,E,In,Out,A,srcconv=False,divided=False):
    """rows: covectors on S (coordinates: edges, then diagonal). spans the coefficient differentials: values at enough points s"""
    rows=[]; ed=list(E)+[(v,v) for v in V]
    for o in Out:
        H=sorted(up(E,o,V)); h=len(H); pos={v:k for k,v in enumerate(H)}; ins=[i for i in In if i in pos]
        if (srcconv or divided) and not ins: continue
        s=R.randint(-50,50); cnt=0
        while cnt<(2*h if divided else h):
            s+=1; RR,det=inv([[ (s if a==b else 0)-A.get((b,a),0) for b in H] for a in H])   # A[(j,i)] = weight j->i
            if RR is None: continue
            cnt+=1; io=pos[o]
            if not divided:   # d det(s-A) = -det tr(R dA)
                rows.append([ -det*RR[pos[j]][pos[i]] if j in pos and i in pos else 0 for j,i in ed])
            for i0 in ins:
                b=pos[i0]
                if divided: rows.append([RR[io][pos[i]]*RR[pos[j]][b] if j in pos and i in pos else 0 for j,i in ed])
                else: rows.append([det*(RR[io][pos[i]]*RR[pos[j]][b]-RR[pos[j]][pos[i]]*RR[io][b]) if j in pos and i in pos else 0 for j,i in ed])
    return rows,ed
def pt(V,E,L):   # generic point of Lambda_L
    A={e:R.choice([-1,1])*R.randint(1,10**4) for e in E}
    for v in V: A[(v,v)]=-sum(A[e] for e in E if e[0]==v)+(R.randint(-10**4,10**4) if v in L else 0)
    return A
def restrict(rows,ed,E,L):
    k={e:c for c,e in enumerate(ed)}
    return [[r[k[e]]-r[k[(e[0],e[0])]] for e in E]+[-r[k[(v,v)]] for v in sorted(L)] for r in rows]
def dim(V,E,In,Out,L,**kw):
    if not Out: return 0
    A=pt(V,E,L); rows,ed=jac(V,E,In,Out,A,**kw); M=restrict(rows,ed,E,L)
    return rank(M) if M and M[0] else 0
def nu(V,E,T,L):
    # vertex-disjoint paths by flow on split graph
    adj=collections.defaultdict(set)
    for v in V: adj[(v,0)].add((v,1))
    for j,i in E: adj[(j,1)].add((i,0))
    for t in T: adj['s'].add((t,0))
    for l in L: adj[(l,1)].add('t')
    f=0
    while True:
        par={'s':None}; q=['s']
        for x in q:
            for y in adj[x]:
                if y not in par: par[y]=x; q.append(y)
        if 't' not in par: return f
        y='t'
        while par[y] is not None: x=par[y]; adj[x].discard(y); adj[y].add(x); y=x
        f+=1
def sinks(V,E):
    out=[]; seen=set()
    for v in V:
        if v in seen: continue
        D=down(E,[v]); 
        if all(v in down(E,[w]) for w in D): out.append(sorted(D)); seen|=D
    return out
ct=collections.Counter(); bad=[]
def chk(name,ok,info):
    ct[name,'ok' if ok else 'FAIL']+=1
    if not ok and len(bad)<20: bad.append((name,info))
def model(V,E,In,Out,Ls):
    n=len(V); N=len(E)+n
    H=set().union(*[up(E,o,V) for o in Out]); red=len(H)<n
    AH=pt(V,E,V); JS,ed=jac(V,E,In,Out,AH); dV=rank(JS); T=set(In)|set(Out)
    W=down(E,In); SK=sinks(V,E)
    for L in Ls:
        d=dim(V,E,In,Out,L); info=(E,In,Out,L,d,dV)
        if red:
            H_=sorted(H); EH=[e for e in E if e[0] in H and e[1] in H]; LH=sorted((set(L)&H)|{j for j,i in E if j in H and i not in H})
            chk('RED',d==dim(H_,EH,[i for i in In if i in H],Out,LH) and dV==dim(H_,EH,[i for i in In if i in H],Out,H_),info)
        else:
            Vc=[v for v in V if v not in L]; miss=[C for C in SK if not set(C)&set(L)]; ct['missed sinks',min(len(miss),3)]+=1
            def crit(A,J):
                Bd=null([[A.get((v,i),0) for i in V] for v in Vc],n) if Vc else [[F(int(i==j)) for j in range(n)] for i in range(n)]
                cf=[R.choice([-1,1])*R.randint(1,999) for _ in Bd]; dd=[sum(c*b[k] for c,b in zip(cf,Bd)) for k in range(n)]
                # row for column v: sum_i d_i delta_iv
                C=[[dd[V.index(i)] if j==v else 0 for j,i in ed] for v in Vc]
                return rank(J+C)-rank(J)
            r=crit(AH,JS); chk('T1',(d==dV)==(r==len(Vc)),info); ct['T1 kept']+=d==dV
            if len(miss)==0: chk('drop0',d==dV-len(Vc)+r,info)
            if len(miss)==1:   # generic point of {det A_C=0}, inside S, not in Lambda_L
                C=miss[0]; A=dict(AH); v=C[0]
                def dt(x): A[(v,v)]=x; return inv([[A.get((b,a),0) for b in C] for a in C])[1]
                f0,f1=dt(F(0)),dt(F(1))
                if f1!=f0:
                    dt(f0/(f0-f1)); J2,_=jac(V,E,In,Out,A); r=crit(A,J2); chk('drop1',rank(J2)==dV and d==dV-len(Vc)+r,info)
            m=nu(V,E,T,L); chk('T2',d<=min(dV,len(E)+m),info)
            AL=pt(V,E,L); rr=[[AL.get((v,i),0) for v in Vc] for i in V if i not in T]
            chk('L3',(rank(rr) if rr and Vc else 0)==n-len(T)-len(L)+m,info)
            if dV==len(E)+len(T):
                chk('T3',d==len(E)+m,info); ct['T3 with missed sinks',len(miss)]+=1
                if len(L): chk('Cor3',(d==len(E)+len(L))==(m==len(L)),info)
            else: ct['T2 equality, not maximal',d==min(dV,len(E)+m)]+=1
            # naive use of Theorem 1 under the source convention
            if any(not(set(In)&up(E,o,V)) for o in Out):
                ds=dim(V,E,In,Out,L,srcconv=True); dsV=dim(V,E,In,Out,V,srcconv=True); ct['SRC naive T1',(ds==dsV)==(r0:=(d==dV))]+=1
        O2=[o for o in Out if set(In)&up(E,o,V)]
        chk('SRC',dim(V,E,In,Out,L,srcconv=True)==dim(V,E,In,O2,L),info)
        W_=sorted(W); EW=[e for e in E if e[0] in W]; ct['div differs from undiv',dim(V,E,In,Out,L,divided=True)==dim(V,E,In,O2,L)]+=1
        chk('DIV',dim(V,E,In,Out,L,divided=True)==dim(W_,EW,In,[o for o in Out if o in W],[l for l in L if l in W]),info)
def subs(V): return [c for k in range(len(V)+1) for c in itertools.combinations(V,k)]
if mode=='all':
    for n in range(1,n0+1):
        V=list(range(n)); P=[(j,i) for j in V for i in V if i!=j]
        for m in range(1<<len(P)):
            E=[e for k,e in enumerate(P) if m>>k&1]
            if E!=min(sorted((p[j],p[i]) for j,i in E) for p in itertools.permutations(V)): continue
            for In in subs(V)[1:]:
                for Out in subs(V)[1:]: model(V,E,In,Out,subs(V))
else:
    V=list(range(n0)); P=[(j,i) for j in V for i in V if i!=j]
    for _ in range(int(mode)):
        q=R.choice([.2,.3,.4,.6]); E=[e for e in P if R.random()<q]
        model(V,E,tuple(sorted(R.sample(V,R.randint(1,2)))),tuple(sorted(R.sample(V,R.randint(1,3)))),R.sample(subs(V),6))
print(n0,mode,sys.argv[3])
for k in sorted(ct,key=str): print('  ',k,ct[k])
for b in bad: print('  BAD',b)
