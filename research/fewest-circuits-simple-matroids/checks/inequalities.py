"""Exact integer checks of the inequalities used in proof.md (sanity checks; the proof does not depend on them)."""
import sys
if not __debug__: sys.exit('refusing to run under -O')
from math import comb
from fractions import Fraction as Q
def Cp(z,j): return comb(z,j) if z>=0 else 0
def parts(n,mx):
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def e23(y):
    s1=s2=s3=0
    for a in y: s3+=a*s2; s2+=a*s1; s1+=a
    return s2,s3
T=lambda q: comb(q,3)-q+2
n1=n2=0
for q in range(1,10):
    N=q+1;K=comb(N,3);phi=lambda a:Cp(N-a,3)
    G=[y for Y in range(2,13) for y in parts(Y,Y-1)]
    for x in range(1,N+3):
        D=[]
        for y in G:
            a,b=e23(y);d=(len(y)-1)*K+phi(sum(y))-sum(map(phi,y))-x*a-b
            assert d<=phi(x); 
            if N-x>=2: assert d<=(N-x-2)*a
            n1+=1
            if d>0: D.append((d,a))
        # best total over any multiset of groups: only the Pareto-best d for each e2 matters
        best={}
        for d,a in D: best[a]=max(best.get(a,0),d)
        it=sorted(best.items())
        def rec(i,s,p,depth):   # s=sum of d minus products so far, p=sum of e2
            global n2; n2+=1
            assert s<=phi(x),(q,x)
            if depth==7: return
            for j in range(i,len(it)):
                a,d=it[j]
                if d-p*a>0 : rec(j,s+d-p*a,p+a,depth+1)
        rec(0,0,0,0)
for q in range(1,60):
    psi=lambda a:comb(q+1,3)-Cp(q+1-a,3)
    for b in range(1,150):
        df=b*psi(1)-psi(b); assert df<=(q-1)*comb(b,2)
        if b<=q+1: assert df==q*comb(b,2)-comb(b+1,3)
f=lambda v: comb(v-1,3)-v+4
for v in range(4,300):
    assert f(v)==comb(v-2,3)+1+comb(v-3,2)
    assert 24*(Q(comb(v,4))-Q(v*(v-1)*(v-4),6)-f(v))==(v-3)*(v-4)*(v*v-7*v-6)
    for k in range(4,v-1):
        b=v-k; assert comb(k,3)+comb(b,2)*(comb(k-1,2)+1)+comb(b,3)>=f(v)
for q in range(2,200):
    h=lambda v:f(v)-comb(q,2)*v+3*comb(q+1,3)
    H=[h(v) for v in range(4,q+60)]
    assert min(H)==h(q+2)==T(q) and H.count(T(q))==1
# main step: worst total loss, by brute force over all admissible (b_j) with the bounds of the proof, against R
cases=0
for q in range(5,120):
    for k in range(3,q):
        g=comb(k-1,2)
        if q<g+4: break
        A=q-2-g; R=comb(k,3)-k*comb(q,2)+2*comb(q+1,3)-T(q)
        assert R==comb(q,3)-(k-2)*comb(q,2)+comb(k,3)+q-2 and R>0
        lam={}
        for b in range(2,q+2):
            E=comb(b,2)
            if E<=A-1 or (b-1)*(g+1)<=q-3:
                om=E*(g+1)
                if b==2 and k>=4: om=comb(k,2)      # no 3-point lines in this case
                lam[E]=q*E-comb(b+1,3)-om
        # exact maximum of (sum of losses - sum of products E_i E_j) over all multisets; it depends on the set chosen so far only
        # through p = the sum of its E, and in a best multiset every element has positive gain in any order
        it=[(E,l) for E,l in lam.items() if l>0]; best={0:0}; todo={0}
        while todo:
            nxt=set()
            for p in todo:
                for E,l in it:
                    w=best[p]+l-p*E
                    if l-p*E>0 and w>best.get(p+E,-1): best[p+E]=w; nxt.add(p+E)
            todo=nxt
        bestL=max(best.values()); cases+=1
        assert bestL<R,(q,k,bestL,R)
# case tables of Theorem 3: every m>n is in one block, conj equals the S_q formula
def conj(n,m):
    t=n//2
    if m==n: return 0
    M=m if n%2==0 else m-2
    s=[M//t+(i<M%t) for i in range(t)]
    return sum(comb(x,3) for x in s)+(0 if n%2==0 else 1+comb(s[-1]-1,2))
for n in range(2,30):
    t=n//2
    for m in range(n+1,12*n):
        q,j=divmod(m-(2 if n%2 else 0),t); assert q>=2
        v=comb(q,2)*m-comb(q+1,3)*n+(T(q) if n%2 else 0); assert v==conj(n,m)
        if n%2: assert (q==4)==(2*n<=m and 2*m<=5*n-3); assert (q==5)==(5*n-1<=2*m and m<=3*n-2)
print('main step: pairs (q,k), 5 <= q < 120, with the exact worst loss:',cases); print('one-group cases',n1,'several-group nodes',n2); print('ALL CHECKS PASSED')
