"""Independent enumeration (written before reading decide.py).
Vertices 0..n-1 enzyme states, n = absorbing. Edge = (tail, head, label). Parallel edges allowed.
Combinatorial tests: brute-force out-edge choices.  Algebra: exact integer polynomials in x."""
import itertools, random, sys
from fractions import Fraction as Fr
from collections import Counter
from multiprocessing import Pool

def padd(a,b,s=1):
    r=[0]*max(len(a),len(b))
    for i,c in enumerate(a): r[i]+=c
    for i,c in enumerate(b): r[i]+=s*c
    while r and r[-1]==0: r.pop()
    return r
def pmul(a,b):
    if not a or not b: return []
    r=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,d in enumerate(b): r[i+j]+=c*d
    while r and r[-1]==0: r.pop()
    return r
def det(M):
    if not M: return [1]
    r=[]
    for j in range(len(M)):
        if M[0][j]:
            r=padd(r,pmul(M[0][j],det([row[:j]+row[j+1:] for row in M[1:]])),(-1)**j)
    return r
def reach(n,E,src):
    s=set(src); st=list(src)
    while st:
        v=st.pop()
        for (a,b,l) in E:
            if a==v and b!=n and b not in s: s.add(b); st.append(b)
    return s
def ok(n,E,supp):
    if len(reach(n,E,supp))<n: return False
    good={n}; ch=True
    while ch:
        ch=False
        for a,b,l in E:
            if b in good and a not in good: good.add(a); ch=True
    return len(good)==n+1
def degs(n,E,supp):
    out=[[e for e in E if e[0]==i] for i in range(n)]
    def root(c,i,j):
        seen=set()
        while i!=n and i!=j:
            if i in seen: return None
            seen.add(i); i=c[i][1]
        return i
    T=set(); V=set(); Fall=set()
    for c in itertools.product(*out):
        if all(root(c,i,None)==n for i in range(n)): T.add(sum(e[2] for e in c))
    for j in range(n):
        for c in itertools.product(*[out[i] if i!=j else [(j,j,0)] for i in range(n)]):
            R=[root(c,i,j) for i in range(n)]
            if None in R: continue
            d=sum(e[2] for e in c); Fall.add(d)
            if any(R[s]==j for s in supp): V.add(d)
    return T,V,Fall
def closed(n,E,l):
    ed=[(a,b) for a,b,m in E if m==l]
    R=[[i==j for j in range(n+1)] for i in range(n+1)]
    for a,b in ed: R[a][b]=True
    for k in range(n+1):
        for i in range(n+1):
            if R[i][k]:
                for j in range(n+1): R[i][j]|=R[k][j]
    cl=set()
    for i in range(n):
        if all(R[j][i] for j in range(n+1) if R[i][j]): cl.add(frozenset(j for j in range(n+1) if R[i][j]))
    return len(cl)
def alg(n,E,rates,rho):
    """returns (mean affine?, eq23 polynomial?, support in t of E T^2 if D is a monomial)"""
    M=[[[] for _ in range(n)] for _ in range(n)]
    for (a,b,l),k in zip(E,rates):
        m=[0]*l+[k]
        M[a][a]=padd(M[a][a],m)
        if b<n: M[a][b]=padd(M[a][b],m,-1)
    D=det(M)
    F=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            c=det([[M[r][s] for s in range(n) if s!=i] for r in range(n) if r!=j])
            F[i][j]=[x*(-1)**(i+j) for x in c]
    u=[]
    for j in range(n):
        s=[]
        for i in range(n):
            if rho[i]: s=padd(s,pmul([rho[i]],F[i][j]))
        u.append(s)
    h=[]
    for i in range(n):
        s=[]
        for j in range(n): s=padd(s,F[i][j])
        h.append(s)
    N=[]
    for s in u: N=padd(N,s)
    S=[]
    for a,b in zip(u,h): S=padd(S,pmul(a,b))
    def lead(P,deg): return P[deg] if 0<=deg<len(P) else 0
    def is_poly_t(P,Q,p):
        """P/Q == sum_{k<=p} c_k x^-k ?  <=> x^p P = Q * (poly deg<=p): exact division"""
        R=[Fr(0)]*p+[Fr(c) for c in P]
        dq=len(Q)-1
        if len(R)-1-dq>p: return False
        while len(R)-1>=dq and any(R):
            c=R[-1]/Q[-1]; sh=len(R)-1-dq
            for i,q in enumerate(Q): R[sh+i]-=c*q
            R.pop()
        return not any(R)
    mean=is_poly_t(N,D,1); sec=is_poly_t(S,pmul(D,D),2)
    supp=None
    nz=[i for i,c in enumerate(D) if c]
    if len(nz)==1: supp=frozenset(2*nz[0]-i for i,c in enumerate(S) if c)
    return mean,sec,supp

def test(arg):
    n,E,supp,seed=arg
    rng=random.Random(seed)
    if not ok(n,E,supp): return None
    T,V,Fa=degs(n,E,supp)
    d=max(T)
    crit=len(T)==1 and V<={d,d-1}
    cnt=closed(n,E,0)+closed(n,E,1)==n
    rho=[(rng.randint(1,9) if i in supp else 0) for i in range(n)]
    tot=sum(rho)
    RA=[[rng.randint(1,10**6) for _ in E] for _ in range(2)]
    if crit: RA+=[[10**rng.randint(0,9) for _ in E] for _ in range(2)]+[[1]*len(E)]
    res=[alg(n,E,r,rho) for r in RA]
    # rho unnormalised only scales E T^q linearly: affine-ness of raw moments unaffected
    bad=[]
    if crit and not all(r[0] for r in res): bad.append('mean crit true, algebra false')
    if not crit and all(r[0] for r in res): bad.append('mean crit false, algebra true')
    if cnt and not crit: bad.append('count true, mean crit false')
    if crit and any(r[1]!=cnt for r in res): bad.append('eq23 vs count')
    if cnt and not Fa<={d,d-1}: bad.append('forest all')
    if crit and not cnt and Fa<={d,d-1}: bad.append('forest all converse')
    s=res[0][2] if crit else None
    if crit and len({r[2] for r in res})!=1: bad.append('support varies')
    if s is not None and not s<=set(range(-1,4)): bad.append('support outside -1..3')
    par=any((a,b,1-l) in E for a,b,l in E)
    return crit,cnt,par,(tuple(sorted(s)) if s is not None else None),bad,(n,E,supp)

def gen(n,supp):
    pairs=[(i,j) for i in range(n) for j in range(n+1) if i!=j]
    for ch in itertools.product(range(4),repeat=len(pairs)):
        E=tuple((a,b,l) for (a,b),c in zip(pairs,ch) for l in (0,1) if c>>l&1)
        yield E
def rgen(n,supp,N,rng):
    pairs=[(i,j) for i in range(n) for j in range(n+1) if i!=j]
    for _ in range(N):
        p=rng.choice([.2,.3,.4])
        yield tuple((a,b,l) for (a,b) in pairs for l in (0,1) if rng.random()<p*(.6 if l else .6))
if __name__=='__main__':
    jobs=[]
    for n in (1,2,3):
        for k in range(1,n+1):
            jobs.append((n,tuple(range(k)),'full'))
    jobs+= [(4,(0,),'rand'),(4,(0,1),'rand'),(5,(0,),'rand')]
    with Pool(8) as P:
        for n,supp,mode in jobs:
            it=gen(n,supp) if mode=='full' else rgen(n,supp,400000 if n==4 else 300000,random.Random(5))
            C=Counter(); ex=[]; ns={}
            for r in P.imap_unordered(test,((n,E,supp,i) for i,E in enumerate(it)),chunksize=500):
                if r is None: continue
                C['valid']+=1; C['crit' if r[0] else 'nocrit']+=1
                if r[0]: C['count' if r[1] else 'fail23']+=1; C['crit&parallel']+=r[2]; C['supp',r[3]]+=1
                if r[1] and r[2]: C['count&parallel']+=1
                if r[4]: C['BAD']+=1; ex.append((r[4],r[5]))
                if r[0] and not r[1]: ns.setdefault(len(r[5][1]),r[5])
            print(n,supp,mode,dict(C)); print('  first mismatches',ex[:3]); 
            if ns: print('  sparsest failure',ns[min(ns)])
            sys.stdout.flush()
