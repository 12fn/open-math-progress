"""Random tests of Theorems A, B and C from the definition, in exact integer arithmetic: all orders of the ballots are counted. No formula of the proof is used.
Rule: strict=True means a-b > c sqrt(a+b), strict=False means a-b >= c sqrt(a+b); in both cases only once a+b>=1. c^2 is rational."""
import math,random
from fractions import Fraction as Fr
def passes(a,b,c2,strict,m=None):
    """the comparison; m: number under the root (default a+b)"""
    m=a+b if m is None else m
    if a+b<1 or a<b: return False
    l=(a-b)**2*c2.denominator; r=c2.numerator*m; return l>r if strict else l>=r
def risk(cnt,c2,strict,times=None,allroot=False,zero=False):
    """probability that candidate 0 is accepted. cnt: ballots for candidate 0, for each other candidate, and last the invalid ones. Accepted when the
    comparison holds against every other candidate at the same time. times: only at these numbers of drawn ballots. zero: compare also when a+b=0 (0>=0)"""
    def mult(rem):
        r=1; s=0
        for x in rem: s+=x; r*=math.comb(s,x)
        return r
    n=sum(cnt); v={(0,)*len(cnt):1}; hit=0
    for t in range(1,n+1):
        w={}
        for x,c in v.items():
            for i in range(len(cnt)):
                if x[i]<cnt[i]: y=x[:i]+(x[i]+1,)+x[i+1:]; w[y]=w.get(y,0)+c
        v={}
        for x,c in w.items():
            ok=(times is None or t in times) and all(passes(x[0],b,c2,strict,t if allroot else None) or (zero and not strict and x[0]==b==0) for b in x[1:-1])
            if ok: hit+=c*mult([p-q for p,q in zip(cnt,x)])
            else: v[x]=c
    return Fr(hit,mult(cnt))
def fair(n,c2,strict):
    v={0:Fr(1)}; hit=Fr(0)
    for t in range(1,n+1):
        w={}
        for a,p in v.items():
            for b in (a,a+1): w[b]=w.get(b,0)+p/2
        v={}
        for a,p in w.items():
            if passes(a,t-a,c2,strict): hit+=p
            else: v[a]=p
    return hit
R=lambda n,c2,st:risk(((n+1)//2,n//2,0),c2,st)
def main():
    rnd=random.Random(1701); k=dict(A=0,B=0,C=0); pos=0
    def c2_(lo2):
        """a square of a constant: an attainable value s^2/t or a random rational"""
        while True:
            t=rnd.randint(1,30); c=Fr(rnd.randint(1,t)**2,t) if rnd.random()<.5 else Fr(rnd.randint(1000,9000),1000)
            if c<=9 and (c>=1 if lo2==1 else c>2): return c
    for _ in range(400):
        st=rnd.random()<.5; n=2*rnd.randint(1,24); c=c2_(1); r=R(n,c,st); assert r<=R(n+2,c,st) and r<=fair(n,c,st),(n,c,st); k['A']+=1
        n=2*rnd.randint(0,24)+1; c=c2_(2); r=R(n,c,st); assert r<=R(n+2,c,st) and r<=fair(n,c,st),(n,c,st); k['B']+=1
    for _ in range(4000):
        st=rnd.random()<.5; c=c2_(1); c=min(c,Fr(4)) if rnd.random()<.6 else c; m=rnd.choice((1,1,2)); n=rnd.randint(2,26 if m==1 else 13)
        a=rnd.randint(min(1,n//2),n//2); b=min(n-a,a+rnd.choice((0,0,0,1,1,2,5))); rest=n-a-b; d=rnd.randint(0,rest) if m==2 else 0
        cnt=[a,b]+([d] if m==2 else [])+[rest-d]                    # candidate 0 did not win: b>=a
        times={t for t in range(1,n+1) if rnd.random()<.6} if rnd.random()<.3 else None
        r=risk(tuple(cnt),c,st,times,rnd.random()<.2); q=R(n,c,st); assert r<=q,(cnt,c,st); k['C']+=1; pos+=r>0
    # where the hypotheses are needed
    assert [R(n,Fr(2),False) for n in (3,5,7)]==[Fr(1,3),Fr(3,10),Fr(2,7)]          # Theorem B is false at b=sqrt 2 (rule "at least")
    assert R(3,Fr(1),False)==Fr(2,3) and fair(3,Fr(1),False)==Fr(1,2)
    x=(1,1,2); assert risk(x,Fr(4),False,zero=True)>=Fr(1,2)>R(4,Fr(4),False)          # without a+b>=1 Theorem C is false for "at least"
    assert risk((0,0,1),Fr(4),False,zero=True)==1 and risk((0,0,1),Fr(4),False)==0
    assert pos>1000; print('random cases: Theorem A %(A)d, Theorem B %(B)d, Theorem C %(C)d'%k,'(risk above 0 in %d)'%pos); print('ALL OK')
if __name__=='__main__': main()
