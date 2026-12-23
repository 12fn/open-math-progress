"""Numerical and exact tests of section 7 of proof.md (P_D=1). Not part of the proof, which is on paper; these try to break it.
Test 1 (exact fractions): for M<=22 and PF=i/40, ALL maximisers of S are found by exhaustive search over partitions,
        and every optimum at a larger PF must majorize every optimum at a smaller PF.
Test 2 (exact fractions): recursion (7.1) equals the exhaustive maximum.
Test 3 (50 digits): inequality (7.3), E_r-E_{r+1} < D(l_r), for r<120 and 199 values of PF.   needs mpmath"""
import sys
from fractions import Fraction as Q
def partitions(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in partitions(n-k,k): yield (k,)+r
def maj(a,b):
    sa=sb=0
    for i in range(max(len(a),len(b))):
        sa+=a[i] if i<len(a) else 0; sb+=b[i] if i<len(b) else 0
        if sa<sb: return False
    return True
def tests12(Mmax,G):
    n=ties=0
    for M in range(1,Mmax+1):
        P=list(partitions(M,M)); prev=None
        for i in range(1,G):
            pw=[i**a*G**(M-a) for a in range(M+1)]; one=G**M     # f^a = pw[a]/one
            best=None; arg=[]
            # integer S scaled by one^len is awkward: use Horner in Fractions only for near-optimal candidates
            f=i/G; fl=[1-f**a for a in range(M+1)]; val=[]
            for v in P:
                s=1.0
                for a in reversed(v): s=1+fl[a]*s
                val.append(s)
            top=max(val)
            for v,s in zip(P,val):
                if s>top-1e-9:
                    x=Q(1)
                    for a in reversed(v): x=1+(1-Q(i,G)**a)*x
                    if best is None or x>best: best,arg=x,[v]
                    elif x==best: arg.append(v)
            B=[Q(1)]
            for m in range(1,M+1): B.append(max(1+(1-Q(i,G)**a)*B[m-a] for a in range(1,m+1)))
            assert B[M]==best,("recursion",M,i)
            ties+=len(arg)>1
            if prev: assert all(maj(a,b) for a in arg for b in prev),("order",M,i,arg,prev)
            prev=arg; n+=1
    print(f"tests 1, 2: {n} pairs (M,PF) up to M={Mmax}, {ties} with ties: optimum increases with PF, recursion exact")
def test3():
    import mpmath as mp
    mp.mp.dps=50; worst=mp.inf
    for i in range(1,200):
        f=mp.mpf(i)/200; lam=-mp.log(f); h=lambda k: k/(mp.e**(lam*k)-1); B=[mp.mpf(1)]; E=[mp.mpf(0)]
        for n in range(1,121):
            b,k=max((1+(1-f**k)*B[n-k],k) for k in range(1,n+1)); B.append(b); E.append((1-1/b)*(h(k)+E[n-k]))
            R=B[n]/B[n-1]; q=(R-1)/(R-f); kk=mp.log(q)/mp.log(f); D=h(kk)-h(kk+1); s=(D-(E[n-1]-E[n]))/D
            assert s>0,(i,n,s); worst=min(worst,s)
    print("test 3: (7.3) holds, smallest relative slack",mp.nstr(worst,5))
tests12(int(sys.argv[1]) if len(sys.argv)>1 else 22,40)
test3()
