"""Independent referee check 2. All decisions in exact rational arithmetic.
(i)   Lemma 1: P(TU(2BU-1)>=D) from the beta integral (ref_definition.surv) equals the exponential-race probability (1).
(ii)  Gaffke validity P(K<=k)<=k at every attained k, identical pairs, all (x,m).
(iii) Same for NON-identical pairs with E S_i >= D for every i (V&T Theorem 1 scope; wider than the paper's model).
(iv)  Lemma 2: k_eff >= K, where k_eff is the level above which the paper's limit U is in error.
(v)   Lemma 4 identity (7), theta monotone, on random chains with a_i arbitrary, from own code; and a wrong-order control.
usage: ref_gaffke.py nmax"""
import sys, random
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from ref_definition import surv, m_
random.seed(99); nmax=int(sys.argv[1])
def race(P,N):
    """P(sum P_i E_i >= sum N_j E_j) by a forward occupancy walk"""
    P=[p for p in P if p]; N=[q for q in N if q]
    if not N: return F(1)
    dist=[F(0)]*(len(N)+1); dist[0]=F(1); win=F(0)
    for p in P:            # current positive term p meets the negative terms in turn
        new=[F(0)]*(len(N)+1); carry=F(0)
        for j in range(len(N)):
            tot=dist[j]+carry; q=N[j]
            carry=tot*p/(p+q)          # negative term q used up first, p goes on
            new[j]=tot*q/(p+q)         # p used up, next p meets the residual q (memoryless)
        win+=carry                      # all negatives used up
        dist=new
    return win
def K(D,x,m,n):
    P=[1-D]*(x+1)+([-D]*(n-m) if D<0 else []); N=[1+D]*(m-x)+([D]*(n-m) if D>0 else [])
    return race(P,N)
def excess(n,D,pr,k):
    order=sorted(k,key=k.get); tot=F(0); w=F(-9); i=0
    while i<len(order):
        j=i
        while j<len(order) and k[order[j]]==k[order[i]]: tot+=pr.get(order[j],F(0)); j+=1
        w=max(w,tot-k[order[i]]); i=j
    assert tot==1; return w
bad=0; c1=c2=c3=c4=0
for n in range(1,nmax+1):
    Ds=[F(k,20) for k in range(-19,20)]+[F(random.randint(-999,999),1000) for _ in range(8)]
    for D in Ds:
        k={(x,m):K(D,x,m,n) for m in range(n+1) for x in range(m+1)}
        if n<=9:
            for (x,m),v in k.items():
                s=surv(D,m+1,n-m,x+1,m-x); assert s[1]==v,(n,D,x,m); c1+=1
                pU=m_(race([F(1)]*(x+1),[F(1)]*(m-x)))
                kL=surv(D,m,n-m+1,x+1,m-x)[0]; kU=s[0]
                # error at level a iff (a<pU and a>kU) or (a>=pU and a>kL)
                inf=kU if kU<pU else max(kL,pU) if kL<1 else 1
                assert inf>=kU-1e-60; c4+=1
        s=abs(D)
        for t in sorted({s+(1-s)*F(i,14) for i in range(15)}|{s+(1-s)*F(1,1000),s+(1-s)*F(999,1000)}):
            b=(1+D/t)/2 if t else F(1,2)
            pr={(x,m):comb(n,m)*t**m*(1-t)**(n-m)*comb(m,x)*b**x*(1-b)**(m-x) for (x,m) in k}
            c2+=1
            if excess(n,D,pr,k)>0: bad+=1; print("VIOLATION iid",n,D,t)
        for rep in range(6):          # non-identical pairs
            pr={(0,0):F(1)}
            for i in range(n):
                Di=D if rep<4 else D+(1-D)*F(random.randint(0,6),12)*random.randint(0,1)
                t=abs(Di)+(1-abs(Di))*F(random.choice([0,0,1,2,5,9,10,10]),10); u=(t+Di)/2; d=(t-Di)/2; q={}
                for (x,m),v in pr.items():
                    for kk,w in (((x+1,m+1),u),((x,m+1),d),((x,m),1-t)):
                        if w: q[kk]=q.get(kk,F(0))+v*w
                pr=q
            c3+=1
            if excess(n,D,pr,k)>0: bad+=1; print("VIOLATION hetero",n,D,rep)
    print("n",n,"done",flush=True)
print("violations",bad,"Lemma1 equalities",c1,"iid",c2,"non-identical",c3,"Lemma2",c4)
wrong=0; ok=0
for tr in range(4000):
    k=random.randint(1,7); a=[F(random.randint(1,12),12) for _ in range(k)]
    if tr%2==0: a.sort(reverse=True)
    b=[F(random.randint(1,30),random.randint(1,12)) for _ in range(k)]
    perm=random.sample(range(k-1),k-1); c,d=a[-1],b[-1]
    KK=lambda S,kk:race([F(1)]+[a[i] for i in range(kk) if i not in S],[b[i] for i in S])
    S=[set(perm[:j]) for j in range(k)]; K0=[KK(s,k-1) for s in S]+[F(0)]; Km=[KK(s,k) for s in S]; Kp=[KK(s|{k-1},k) for s in S]+[F(0)]
    th=[(K0[j]-Kp[j])/(Km[j]-Kp[j]) for j in range(k)]+[F(0)]
    assert th[0]==1 and all(th[j]>=th[j+1] for j in range(k))
    for j in range(k):
        aa=a[perm[j]] if j<k-1 else F(1)
        lhs=(c+d)*(1-th[j+1])*(Kp[j]-Kp[j+1])-c*(K0[j]-K0[j+1])
        assert lhs==(aa-c)*(th[j]-th[j+1])*(Km[j]-Kp[j])
        if lhs<0: wrong+=1; assert tr%2==1
        ok+=1
print("Lemma 4 identity (7) exact on",ok,"steps; negative steps (unsorted a only):",wrong)
