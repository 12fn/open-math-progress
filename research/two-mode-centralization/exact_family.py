"""Exact finite part of Theorem 1 in proof.md.  Standard library only; Fractions and isqrt.
For 2<=n0, n0+2<=n1<=63 compares the tree T(n0,n1) with H(n0,n1) in six conventions.
Each comparison is decided by disjoint rational intervals; undecided comparisons raise."""
from fractions import Fraction as Q
from math import isqrt
P=10**18
def sq(a,up):               # rational bound for sqrt(a)
    r=isqrt(int(a*P*P));return Q(r+(1 if up else 0),P)
def bracket(f,lo,hi):       # f increasing, f(lo)<0<f(hi); endpoints k/P
    a,b=int(lo*P),int(hi*P)+1
    assert f(Q(a,P))<0<f(Q(b,P))
    while b-a>1:
        m=(a+b)//2
        if f(Q(m,P))<=0:a=m
        else:b=m
    assert f(Q(a-1,P))<0<f(Q(b+1,P))
    return Q(a-1,P),Q(b+1,P)
def six(N,p,Slo,Shi,Plo,Phi,Rlo,Rhi):
    """intervals of the six scores; root value 1, sums S,P, |P0 part|^2 in [Rlo,Rhi]"""
    Llo,Lhi=sq(2*Rlo,0),sq(2*Rhi,1);out=[]
    for n,lo,hi in ((N,Slo,Shi),(p,Plo,Phi)):
        assert n-hi>0
        out+=[((n-hi)/Lhi,(n-lo)/Llo),(n-hi,n-lo),((n-hi)/Shi,(n-lo)/Slo)]
    return out
def tree_T(n0,n):
    q=n0-1;k=n-q
    f=lambda b:b*(n-3+b-(q-1)/(k+b))-1
    lo,hi=bracket(f,Q(0),Q(1))
    def val(b,up):
        c=b/(k+b);z=n-1+b;pp=1+b+(q-1)*c
        assert (1+b)**2<z and c*c*z<1     # P1 entries (1+b)/sqrt z, c sqrt z are <1
        return pp+sq(z,up)*(1+c),pp,1+b*b+(q-1)*c*c
    a,b=val(lo,0),val(hi,1);assert hi<1
    return six(n0+n,n0,a[0],b[0],a[1],b[1],a[2],b[2])
def tree_H(n0,n):           # needs n0-1<=n1
    q=n0-1
    f=lambda b:b*(n-1+q*b)-1
    lo,hi=bracket(f,Q(0),Q(1))
    def val(b,up):
        z=n+q*b;assert (1+b)**2<z
        return 1+q*b+sq(z,up),1+q*b,1+q*b*b
    a,b=val(lo,0),val(hi,1);assert hi<1
    return six(n0+n,n0,a[0],b[0],a[1],b[1],a[2],b[2])
NAMES=["all-l2","all-max","all-sum","part-l2","part-max","part-sum"]
if __name__=="__main__":
    t=tree_T(3,7);h=tree_H(3,7)
    for k in range(6): print(NAMES[k],float(t[k][0]),float(h[k][0]))
    lose={k:[] for k in NAMES};cnt=0
    for n in range(4,64):
        for n0 in range(2,n-1):
            t,h=tree_T(n0,n),tree_H(n0,n);cnt+=1
            for k in range(6):
                if t[k][0]>h[k][1]: pass
                elif t[k][1]<h[k][0]: lose[NAMES[k]].append((n0,n))
                else: raise SystemExit(f"undecided {n0,n,NAMES[k]}")
    print("pairs decided:",cnt)
    for k in NAMES:
        L=lose[k]
        if k.startswith("part"):
            two=[n for m,n in L if m==2];L=[x for x in L if x[0]!=2]
            print(k,"T loses for n0=2 at n1 in",two[0],"..",two[-1],f"({len(two)} values), and for n0>=3 exactly at",L)
        else: print(k,"T loses exactly at",L)
    ALL=[(2,4),(2,5),(2,6),(3,5),(4,6)];E=[(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(4,6),(5,7)]
    assert cnt==1830 and sorted(lose["all-l2"])==E                                       # Theorem 1(a)
    assert all(sorted(lose[k])==ALL for k in NAMES[1:3])                                 # Theorem 1(b)
    for k,top in zip(NAMES[3:],(63,63,12)):
        assert sorted(x for x in lose[k] if x[0]>2)==[(3,5),(3,6),(4,6)]                 # Theorem 1(c)
        assert [n for m,n in lose[k] if m==2]==list(range(4,top+1))                      # n0=2
    full=[x for k in NAMES[:3] for x in lose[k]];part=[x for k in NAMES for x in lose[k] if x[0]>2]
    assert all(n<=6 or (n0,n) in ((2,7),(2,8),(5,7)) for n0,n in full)
    assert all(n<=6 or (n0,n)==(5,7) for n0,n in part)
    print("OK: three all-vertex scores: T wins for all 8<=n1<=63, n0>=3 and 9<=n1<=63, n0=2; six scores: n0>=3, n1>=8")
