"""Checks the steps of section 3 of proof.md from the definition. Refuses python -O.
 0 inequality (2) and Lemma 6 on the k x k grid, where nobody hears the own item and both are equalities with delta = (k-1)^2;
 1 arithmetic of the final inequality (3) and of the exceptional case (4); 2 removal of a person who hears the own item (Lemma 5),
 sizes exact; 3 Lemma 8 and (2) along complete removal processes; 4 the identity for sum l(d_v) in section 3.3.
 In most random processes delta ends at 0, and then (2) does not depend on its coefficient b-q-2. Part 0 tests that coefficient."""
import sys, random, math
if not __debug__: sys.exit("refusing to run under -O")
rng=random.Random(11)
def play(n,calls):
    K={p:1<<p for p in n}
    for c in calls:
        u=0
        for p in c:u|=K[p]
        for p in c:K[p]=u
    return K
def missing(P,K):
    return {(p,i) for p in P for i in P if not K[p]>>i&1}
def Dg(n,k,m):
    q=k-1; g=-(-(n-1)//q); r=n-1-(g-1)*q; M=n-1-(m-g+1)*q
    return sum(r+q*((i-1)//q) for i in range(1,M+1))
def bound2(b,q,d,W): return b*b+q*b+d*(b-q-2)+W   # right side of (2)
# 0 the grid: k row calls, then k column calls
for k in range(2,10):
    q=k-1; n=k*k; C=[[i*k+j for j in range(k)] for i in range(k)]+[[i*k+j for i in range(k)] for j in range(k)]
    d2=2*len(missing(range(n),play(range(n),C))); B=q*2*k; b=2*(n-1)-q-B; d=n-b-k
    assert d==(k-1)**2 and d2==0==2*n*(n-1)-(n+k)*B,"Lemma 6 on the k x k grid"
    assert d2==bound2(b,q,d,0),"(2) on the k x k grid"
# 1 arithmetic
eq=0
for q in range(1,41):
    for r in range(1,q+1):
        for J in range(1,9):
            Mb=(J-1)*q+2*r
            for F in range(1,6):
                g=J+F+1; m=g+F-1; n=1+(g-1)*q+r
                assert Mb==2*(n-1)-q-q*m and 2*Dg(n,q+1,m)==Mb*Mb+q*Mb+2*r*(q-r)
                for h in range(0,F*q-r+1):
                    d=F*q-r-h; rho=h%q; e=d*(Mb-q-2)+2*rho*(q-rho)-2*r*(q-r)
                    if J>=3 or r==q: assert e>=0 or (r==q and q==1 and J<3),(q,r,J,F,h,e)
                    if J==2 and e<0: assert rho==0 and (d==q-r or r==1) and e==-2*(q-r); eq+=1
# 2,3
def find(calls,v):
    idx=[t for t,c in enumerate(calls) if v in c and len(c)>1]
    for a in idx:
        for u0 in sorted(calls[a]):
            if u0==v: continue
            par={u0:(a,None)}
            for t in range(a+1,len(calls)):
                c=calls[t]; inf=[p for p in sorted(c) if p in par]
                if v in c and inf:
                    p=inf[0]; hold={}; end=t
                    while p is not None:
                        s,pp=par[p]
                        for tt in range(s+1,end+1): hold[tt]=p
                        end=s; p=pp
                    return idx,a,t,hold
                if inf and v not in c:
                    for p in c: par.setdefault(p,(t,inf[0]))
    return None
def remove(P,calls,v,w):
    idx,a,b,hold=w; new=[set(c) for c in calls]; Q=[p for p in P if p!=v]
    oth=lambda t:rng.choice([p for p in sorted(calls[t]) if p!=v])
    pos={t:i for i,t in enumerate(idx)}
    for t in idx:
        new[t].discard(v)
        if t in (idx[0],idx[-1]): continue
        if a<t<b: s=hold[t]
        elif t<=a: s=oth(idx[pos[t]-1])
        else: s=oth(idx[pos[t]+1])
        if s in new[t]: s=rng.choice([p for p in Q if p not in new[t]])
        new[t].add(s)
    return Q,[c if len(c)>1 else set() for c in new]
qs=lambda C:[max(len(c)-1,0) for c in C]
stat=dict(removals=0,chains=0,mixed=0,ends=0)
def process(n,k,calls):
    q=k-1; B0=q*len(calls); Mb=2*(n-1)-q-B0
    if Mb<1 or n<Mb+k: return
    P=list(range(n)); C=[set(c) for c in calls]; K=play(P,C); miss=missing(P,K); D0=len(miss); loss=0
    st=[0]*len(C); en=[0]*len(C); h=0
    while len(P)>Mb+k:
        order=P[:]; rng.shuffle(order); w=None
        for v in order:
            w=find(C,v)
            if w: break
        if not w: break
        x,y=w[0][0],w[0][-1]; before=qs(C)
        a=sum(1 for p,i in miss if i==v); b=sum(1 for p,i in miss if p==v)
        P,C=remove(P,C,v,w); aft=qs(C)
        assert all(aft[t]==before[t]-(t in (x,y)) for t in range(len(C)))
        K=play(P,C); m2=missing(P,K); assert m2<={(p,i) for p,i in miss if p!=v and i!=v}
        assert len(m2)<=len(miss)-a-b
        miss=m2; loss+=a+b; st[x]+=1; en[y]+=1; h+=1; stat['removals']+=1
    W=sum(x*(q-x) for x in qs(C)); assert [q-x for x in qs(C)]==[s+e for s,e in zip(st,en)]
    stat['mixed']+=any(s and e for s,e in zip(st,en))
    assert W+2*loss>=sum(s*(q-s) for s in st)+sum(e*(q-e) for e in en)
    rho=h%q; assert W+2*loss>=2*rho*(q-rho)
    d=len(P)-Mb-k; assert 2*len(miss)>=bound2(Mb,q,d,W)
    assert 2*D0>=bound2(Mb,q,d,2*rho*(q-rho))
    J=2*(-(-(n-1)//q))-2-len(calls)
    if J>=2: assert D0>=Dg(n,k,len(calls))
    stat['chains']+=1; stat['ends']+=d==0
def D(n,C): return len(missing(range(n),play(range(n),C)))
def fast(n,C):
    K=[1<<p for p in range(n)]
    for c in C:
        u=0
        for p in c:u|=K[p]
        for p in c:K[p]=u
    return n*n-sum(x.bit_count() for x in K)
for _ in range(12000):
    k=rng.randint(3,6); q=k-1; n=rng.randint(k+1,16); g=-(-(n-1)//q); 
    m=rng.randint(g,max(g,2*g-3)); process(n,k,[rng.sample(range(n),k) for _ in range(m)])
for _ in range(500):
    k=rng.randint(3,5); q=k-1; g=rng.randint(3,7); r=rng.randint(1,q); n=1+(g-1)*q+r; m=rng.randint(g,2*g-3)
    C=[tuple(rng.sample(range(n),k)) for _ in range(m)]; d=fast(n,C); T=4.
    for it in range(4000):
        E=C[:]; i=rng.randrange(m)
        if rng.random()<.25: j=rng.randrange(m); E[i],E[j]=E[j],E[i]
        else:
            c=list(E[i]); c[rng.randrange(k)]=rng.choice([p for p in range(n) if p not in c]); E[i]=tuple(c)
        e=fast(n,E)
        if e<=d or rng.random()<math.exp((d-e)/T): C,d=E,e
        T=max(.05,T*.9985)
        if it%800==0: process(n,k,C)
    for _ in range(4): process(n,k,C)
# 4 section 3.3: J=2, F = g-3; the last term vanishes for F=1 and for r=1
for q in range(2,30):
    for r in range(1,q):
        for g in range(4,40):
            n=1+(g-1)*q+r; m=2*g-4; F=g-3
            assert n*(2*r+2*q)-q*(q+1)*m==2*Dg(n,q+1,m)-2*(q-r)+2*q*(r-1)*(F-1),"sum of l(d_v)"
print("ok",stat,"exceptional rows",eq)
