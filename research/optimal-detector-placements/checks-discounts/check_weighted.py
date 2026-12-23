"""Exact attack on the weighted ordering theorem (discounts-and-large-numbers.md, Theorem 1) and on its key inequality (Lemma 3).
 A  brute force over all partitions with at most K parts: argmax sets of S_w(v)=sum_j w_j prod_{i<=j}(1-f^{v_i})
    order in f, and order in the discount ratios.  Integers/Fractions only, ties included.
 B  the key inequality E_r-E_{r+1} <= D(l_r)-(u_{r+1}-u_r)h(b) at stage k, 60 digits (mpmath), random ratios
 C  P_D=1 for EVERY number of sites N (also N<M): closed form against the definition, then order in f
 --plant : three false variants which must be caught
usage: check_weighted.py [--plant]"""
import sys, random
from fractions import Fraction as Q
from math import comb
from itertools import product
def parts(n,cap,k):
    if n==0: yield (); return
    if k==0: return
    for a in range(min(n,cap),0,-1):
        for r in parts(n-a,a,k-1): yield (a,)+r
def comps(n,k):
    if n==0: yield (); return
    if k==0: return
    for a in range(1,n+1):
        for r in comps(n-a,k-1): yield (a,)+r
def val(v,f,beta):
    x=Q(1)
    for j in range(len(v)-1,-1,-1): x=1+beta[j]*(1-f**v[j])*x
    return x
def maj(a,b):
    s=t=0
    for i in range(max(len(a),len(b))):
        s+=a[i] if i<len(a) else 0; t+=b[i] if i<len(b) else 0
        if s<t: return False
    return True
def opt(P,f,beta):
    x=[val(v,f,beta) for v in P]; m=max(x); return [v for v,y in zip(P,x) if y==m]
FS=sorted({Q(a,b) for b in (11,12,17) for a in range(1,b)}|{Q(1,1000),Q(1,60),Q(59,60),Q(999,1000)})
def part_a(order=maj,top=11,rounds=60,seed=1):
    rng=random.Random(seed); n=ties=0
    fam=[[Q(b)]*40 for b in (Q(1,10**6),Q(1,100),Q(1,3),Q(9,10),Q(1),Q(11,10),Q(2),Q(7),Q(10**6))]
    fam+=[[Q(rng.choice([1,1,2,3,7,50]),rng.choice([1,2,3,10,200])) for _ in range(40)] for _ in range(rounds)]
    for beta in fam:
        M=rng.randint(6,top); K=rng.choice([M,M,2,3,4,5])
        P=list(parts(M,M,K)); before=None
        for f in FS:
            now=opt(P,f,beta); ties+=len(now)>1
            assert before is None or all(order(x,y) for x in now for y in before),("f-order",M,K,f,now,before)
            before=now; n+=1
        f=rng.choice(FS); before=None
        for q in (Q(1,50),Q(1,5),Q(2,3),Q(1),Q(3,2),Q(4),Q(30)):
            now=opt(P,f,[b*q for b in beta])
            assert before is None or all(order(y,x) for x in now for y in before),("beta-order",M,K,f,now,before)
            before=now; n+=1
    # ordered sequences: optimal ones are nonincreasing
    for beta in fam[:25]:
        C=list(comps(8,5))
        for f in FS[::5]: assert all(list(v)==sorted(v,reverse=True) for v in opt(C,f,beta)); n+=1
    print("A. ordered in",n,"exact cases,",ties,"with ties")
def part_a2():
    """ties forced: solve for beta so that two partitions tie, constant ratio"""
    n=t=0
    for M in range(4,10):
        P=list(parts(M,M,M))
        for f in FS[::3]:
            # tie between k and k-1+... with two-part structures: value linear in beta when K=2
            P2=[v for v in P if len(v)<=2]
            for a in P2:
                for b in P2:
                    if len(a)==len(b)==2 and a!=b:
                        # beta1(1-f^a)+beta1 beta2 (..)(..): solve beta2
                        d=(1-f**b[0])*(1-f**b[1])-(1-f**a[0])*(1-f**a[1]); c=(1-f**a[0])-(1-f**b[0])
                        if d!=0 and c/d>0:
                            be=[Q(1),c/d]+[Q(1)]*M; now=opt(P2,f,be); t+=len(now)>1; n+=1
                            for g in FS[::4]:
                                o=opt(P2,g,be)
                                assert g<=f or all(maj(x,y) for x in o for y in now)
                                assert g>=f or all(maj(y,x) for x in o for y in now)
    print("A2. K=2 with solved ties:",n,"cases,",t,"true ties at the optimum")
def part_b(factor=1,trials=250,seed=5):
    import mpmath as mp
    mp.mp.dps=60; rng=random.Random(seed); n=0; worst=mp.inf
    for _ in range(trials):
        f=mp.mpf(rng.choice([rng.random(),rng.random()**6,1-rng.random()**4*.9])); f=min(max(f,mp.mpf(10)**-6),1-mp.mpf(10)**-4)
        K=rng.choice([3,5,30]); M=24
        be=[None]+[mp.mpf(10)**rng.uniform(-3,3) if rng.random()<.6 else mp.mpf(1) for _ in range(K)]
        if rng.random()<.4: be=[None]+[mp.mpf(10)**rng.uniform(-2,2)]*K
        h=lambda k:k*f**k/(1-f**k)
        ell=lambda k:mp.log((1-f**(k+1))/(1-f**k))
        def D(l):   # k from l: (1-f z)/(1-z)=e^l, z=f^k
            if l==0: return mp.mpf(0)
            z=(mp.e**l-1)/(mp.e**l-f); k=mp.log(z)/mp.log(f); return h(k)-h(k+1)
        V=[mp.mpf(1)]*(M+1); E=[mp.mpf(0)]*(M+1)
        for k in range(1,K+1):
            W=[mp.mpf(1)];F=[mp.mpf(0)];C=[0]
            for m in range(1,M+1):
                x,c=max(((1-f**c)*V[m-c],c) for c in range(1,m+1)); w=1+be[k]*x
                W.append(w);C.append(c);F.append((1-1/w)*(h(c)+E[m-c]))
            for r in range(M):
                rhs=factor*D(mp.log(W[r+1]/W[r]))-(1/W[r]-1/W[r+1])*h(C[r+1]); s=rhs-(F[r]-F[r+1])
                assert s>=-mp.mpf(10)**-35*(1+abs(rhs)),("key inequality",float(f),k,r,float(s)); worst=min(worst,s); n+=1
            V,E=W,F
    print("B. key inequality at",n,"points, least slack",mp.nstr(worst,3))
def direct(v,N,f):
    s=list(v)+[0]*(N-len(v)); tot=Q(0)
    for cs in product(*[range(x+1) for x in s]):
        w=1
        for x,c in zip(s,cs): w*=comb(x,c)
        best=0
        for i in range(N):
            if cs[i]==s[i]:
                p=Q(1)
                for j in range(N):
                    if j!=i: p*=f**cs[j]*(1-f)**(s[j]-cs[j])
                best=max(best,p)
        tot+=w*best
    return tot
def site_val(v,N,f):  # sum_{j=0}^{N-1} prod_{i<=j}
    t=Q(0);p=Q(1)
    for j in range(N):
        if j: p*=1-f**(v[j-1] if j<=len(v) else 0)
        t+=p
    return t
def part_c():
    n=0
    for M in range(1,8):
        for N in range(1,M+3):
            for v in parts(M,M,N):
                for f in (Q(2,7),Q(3,4)): assert direct(v,N,f)==site_val(v,N,f); n+=1
    m=0
    for M in range(2,15):
        for N in range(2,M+2):
            P=list(parts(M,M,N)); before=None
            for f in FS:
                x=[site_val(v,N,f) for v in P]; b=max(x); now=[v for v,y in zip(P,x) if y==b]
                assert all(len(v)<N for v in now)
                assert before is None or all(maj(x,y) for x in now for y in before),("sites",M,N,f)
                before=now; m+=1
    print("C. every N: closed form",n,"cases; order",m,"cases, M<=14")
if __name__=="__main__":
    if "--plant" in sys.argv:
        for name,g in (("order reversed",lambda:part_a(order=lambda a,b:maj(b,a))),("comparison strictly nested (one part larger only)",lambda:part_a(order=lambda a,b:a[0]>=b[0] and a[-1]>=b[-1])),("D shrunk by 1%",lambda:part_b(factor=.99))):
            try: g()
            except AssertionError as e: print("caught:",name,e.args[0][:3])
            else: print("NOT CAUGHT",name); sys.exit(1)
    else: part_a();part_a2();part_b();part_c();print("ALL PASSED")
