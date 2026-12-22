"""Independent audit checker. Shares no code with checks/*.py or scout/walk.py.
Everything labelled 'exact' is integer or Fraction arithmetic over a full enumeration."""
import numpy as np, itertools, random, sys
from fractions import Fraction as Q
rng=np.random.default_rng(20261222); random.seed(5)
def ok(c,msg):
    if not c: print("FAIL",msg); sys.exit(1)

def colouring(n,cols):
    a=np.zeros(1,dtype=np.int64)
    for c in cols: a=np.concatenate([a,a^c])     # word x, bit j -> xor of cols
    return a
def columns(n):
    m=1
    while m*2<=n+1: m*=2
    lab=list(range(1,m)); random.shuffle(lab)     # "any order"
    return m,[lab[i%(m-1)] for i in range(n)]
def nbrs(n):
    x=np.arange(2**n); return np.stack([x^(1<<j) for j in range(n)],1)
def greedy_lengths(f,N):
    """generic walk: knows nothing of the code. f: fitness vector, N: neighbour table"""
    g=f[N]; best=g.argmax(1); peak=f>g.max(1); nxt=N[np.arange(len(f)),best]
    pos=np.arange(len(f)); L=np.zeros(len(f),dtype=int)
    for _ in range(len(f)+1):
        go=~peak[pos]
        if not go.any(): return L,peak
        pos=np.where(go,nxt[pos],pos); L+=go
    ok(False,"walk did not stop")
def spatial_cov(f,N,unit):
    f=f.astype(object) if int(f.max())**2*N.size>2**62 else f.astype(np.int64)
    s=int(f.sum()); pr=int((f*f[N].sum(1)).sum())
    return (Q(pr,N.size)-Q(s,len(f))**2)/unit**2

def structure(n):
    m,c=columns(n); col=colouring(n,c); N=nbrs(n)
    ok((np.bincount(col,minlength=m)==2**n//m).all(),"fibres")
    seen=np.zeros((2**n,m),bool)
    for j in range(n): seen[np.arange(2**n),col[N[:,j]]]=True
    ok(not seen[np.arange(2**n),col].any(),"same colour neighbour")
    ok((seen.sum(1)==m-1).all(),"not all other colours seen")
    for i in range(n):
        b=(np.arange(2**n)>>i)&1
        ok((2*np.bincount(col,weights=b,minlength=m)==2**n//m).all(),"bit balance")
    return m,col,N

def main_construction(n,full):
    """section 2 field. full: enumerate the entire probability space."""
    m,col,N=structure(n); D=2**n; unit=100*D
    r=rng.permutation(D)                          # arbitrary bijection
    B=2*unit*(col==0)+r; x=np.arange(D)
    seeds=[(z,i,b) for z in range(D) for i in range(n) for b in (0,1)]
    if not full: seeds=random.sample(seeds,12)
    tab=np.empty((len(seeds),D),dtype=np.int64); mins=None; dist=set(); 
    for t,(z,i,b) in enumerate(seeds):
        f=B[x^z]+unit*(((x>>i)&1)^b); tab[t]=f
        ok(len(np.unique(f))==D and f.min()>=0,"ties / negative")
        L,pk=greedy_lengths(f,N)
        ok(int(pk.sum())*m==D and Q(int(L.sum()),D)==1-Q(1,m) and L.max()==1,"mean/peaks")
        ok((pk==(col[x^z]==0)).all(),"peak set")
        c=spatial_cov(f,N,unit); mins=c if mins is None else min(mins,c)
    ok(mins>0,"spatial covariance")
    out=f"n={n} m={m} hamming={n==m-1} seeds={len(seeds)} {'FULL' if full else 'sample'} mean={1-Q(1,m)} min spatial cov={float(mins):.6f}"
    if full:
        s=np.sort(tab,0); ok((s==s[:,:1]).all(),"marginals"); del s
        mu=Q(int(tab[:,0].sum()),len(seeds)); worst=None
        for j in range(n):
            pr=(tab*tab[:,N[:,j]]).sum(0)         # < 2^63 for n<=11
            lo=int(pr.min()); c=(Q(lo,len(seeds))-mu**2)/unit**2
            worst=c if worst is None else min(worst,c)
        ok(worst>0,"fixed edge covariance")
        out+=f" marginals identical at all {D} words; min fixed-edge cov over all {n*D//2} edges={float(worst):.6f}"
    print(out,flush=True)

def raw_and_appendix(n):
    m,col,N=structure(n) if n>=3 else None; D=2**n; x=np.arange(D)
    raw=2*(col==0)+(x&1)
    c=spatial_cov(raw,N,1); ok(c==Q(n-2,4*n)-Q(4,m*m),"raw formula")
    f=100*D*raw+x; d=spatial_cov(f,N,100*D)
    ok(d-c==Q(n-2,n)*(Q(1,200*D)+Q(D*D-1,12*(100*D)**2)),"appendix formula")
    print(f"n={n} raw cov={c} appendix increment ok, m={m}",flush=True)

def jitter7():
    """section 4 at n=7: all 5040 permutations and 128 translations."""
    n=7; m,col,N=structure(n); x=np.arange(128); raw=2*(col==0)+(x&1)
    img=np.stack([sum((((x>>i)&1)<<p[i]) for i in range(n)) for p in itertools.permutations(range(n))])
    S=[raw[img^z] for z in range(128)]
    hist=sum(np.stack([(s==v).sum(0) for v in range(4)]) for s in S)
    ok((hist==hist[:,:1]).all(),"sec4 marginals")
    tot=5040*128; mu=Q(int(sum(v*int(hist[v,0]) for v in range(4))),tot)
    for j in range(n):
        pr=sum((s*s[:,N[:,j]]).sum(0) for s in S)
        ok((pr==pr[0]).all() and Q(int(pr[0]),tot)-mu**2==Q(13,112),"sec4 covariance")
    print("section 4, n=7: marginals identical, every fixed edge has raw covariance 13/112 exactly")
    for _ in range(200):
        s=S[random.randrange(128)][random.randrange(5040)]
        f=s*10**9+rng.integers(0,10**7,128,endpoint=True); L,pk=greedy_lengths(f,N)
        ok(Q(int(L.sum()),128)==Q(7,8) and spatial_cov(f,N,10**9)>0,"sec4 walk")

def lemma_law(M,t):
    """exact joint law of first t digits at one representative per colour"""
    cnt={}
    for bits in itertools.product((0,1),repeat=M*t):
        st=[bits[i*t:(i+1)*t] for i in range(M)]
        K=next((d for d in range(1,t+1) if len({s[:d] for s in st})==M),t)
        free=M*(t-K); w=2**(M*t-free)
        for fr in itertools.product((0,1),repeat=free):
            key=tuple(st[i][:K]+fr[i*(t-K):(i+1)*(t-K)] for i in range(M))
            cnt[key]=cnt.get(key,0)+w
    ok(len(cnt)==2**(M*t) and len(set(cnt.values()))==1,"lemma law")
    print(f"section 5 lemma: M={M} colours, first {t} digits exactly i.i.d. uniform")

def qary(q,n):
    h=0
    while q**(h+1)<=n+1: h+=1
    M=q**h; G=list(itertools.product(range(q),repeat=h))
    order=lambda v: next(k for k in range(1,q+1) if all(k*a%q==0 for a in v))
    C=[v for v in G if order(v)==q]; random.shuffle(C); ok(len(C)<=n,"too many columns")
    C=[C[i%len(C)] for i in range(n)]
    W=np.array(list(itertools.product(range(q),repeat=n))); D=len(W)
    col=((W@np.array(C))%q)@np.array([q**i for i in range(h)])
    ok((np.bincount(col,minlength=M)==D//M).all(),"q fibres")
    pw=np.array([q**(n-1-j) for j in range(n)]); x=np.arange(D)
    N=np.stack([x+(((W[:,j]+d)%q)-W[:,j])*pw[j] for j in range(n) for d in range(1,q)],1)
    seen=np.zeros((D,M),bool)
    for j in range(N.shape[1]): seen[x,col[N[:,j]]]=True
    ok(not seen[x,col].any() and (seen.sum(1)==M-1).all(),"q colours")
    covs=[]
    for _ in range(5):
        st=rng.integers(0,2,(M,60)); K=next(d for d in range(1,61) if len({tuple(s[:d]) for s in st})==M)
        dg=rng.integers(0,2,(D,60)); dg[:,:K]=st[col][:,:K]
        f=dg@(2**np.arange(59,-1,-1,dtype=np.int64))
        L,pk=greedy_lengths(f,N); ok(Q(int(L.sum()),D)==1-Q(1,M),"q mean")
        covs.append(float(spatial_cov(f,N,2**60)))
    print(f"section 5 q={q} n={n} M={M} columns={len(set(C))} mean={1-Q(1,M)}; within-landscape covs {[round(c,4) for c in covs]}",flush=True)

for n in (7,8,9,10,11): main_construction(n,True)
for n in (12,13,14,15,16,18): main_construction(n,False)
for n in (3,4,5,6,7,8,10,12,15,16): raw_and_appendix(n)
jitter7()
lemma_law(2,4); lemma_law(3,3); lemma_law(4,2)
for q,n in ((2,3),(2,7),(2,10),(3,2),(3,5),(3,8),(3,9),(4,3),(4,6),(6,5),(6,6)): qary(q,n)
print("ALL AUDIT CHECKS PASSED")
