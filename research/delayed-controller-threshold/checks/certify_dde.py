"""Checker, independent of explore_fixedpoint.py. Ball arithmetic (python-flint/Arb).
Integrates u'(t)=w|1-u(t-1)|^b, u=w t on [0,1], by the method of steps with v=1-u, breakpoints at the integers,
exact Taylor coefficients at element centres and a rigorous Lagrange remainder on every element.
Decides 'overshoot' (v(n)<0 proved) or 'no overshoot' (Lemma 6 of proof.md) and so brackets g(b) rigorously."""
import sys
if sys.flags.optimize: sys.exit('refusing to run under -O')
from flint import arb, arb_series, ctx, fmpq
M=24; K=40
def setup(dps=60,k=40,m=24):
    global K,M
    K=k; M=m; ctx.dps=dps; ctx.cap=K+1
def hull(lo,hi):
    return lo.union(hi)
def ser_pow(s,b): return (s.log()*b).exp()
class Sol:
    def __init__(S,b,w):
        S.b=arb(b); S.w=arb(w); S.unit=[]; S.left=[]
        S.r=arb(1)/(2*M)
        # unit 0: v=1-w x, x in [0,1]
        C=[];B=[];L=[]
        for i in range(M):
            c=arb(2*i+1)/(2*M)
            C.append([1-S.w*c,-S.w]); B.append([1-S.w*hull(arb(i)/M,arb(i+1)/M),-S.w]); L.append(1-S.w*arb(i)/M)
        S.unit.append((C,B)); L.append(1-S.w); S.left.append(L)
    def at_int(S,n): return arb(1) if n==0 else S.left[n-1][-1]     # v(n)
    def step(S):
        """v on the next unit; the previous unit must be proved positive"""
        C0,B0=S.unit[-1]; v=S.left[-1][-1]; C=[];B=[];L=[v]; r=S.r
        assert v>0
        for i in range(M):
            f=ser_pow(arb_series(C0[i],K+1),S.b); F=ser_pow(arb_series(B0[i],K+1),S.b)
            f=[f[j] for j in range(K+1)]; F=[F[j] for j in range(K+1)]
            rem=abs(F[K])*r**(K+1)/(K+1)                 # |int_c^{c+-r} remainder|
            e=arb(0,1)*rem
            plus=sum((f[j]*r**(j+1)/(j+1) for j in range(K)),arb(0))+e
            minus=sum((f[j]*r**(j+1)*(-1)**j/(j+1) for j in range(K)),arb(0))+e
            vc=v-S.w*minus; vr=vc-S.w*plus
            C.append([vc]+[-S.w*f[j]/(j+1) for j in range(K)])
            B.append([hull(vr,v)]+[-S.w*F[j]/(j+1) for j in range(K)])
            v=vr; L.append(v)
        S.unit.append((C,B)); S.left.append(L)
def classify(b,w,nmax=60):
    S=Sol(b,w)
    for n in range(1,nmax):                              # v known on [0,n]
        vn=S.at_int(n)
        if vn<0: return +1,n,S
        if not vn>0: return 0,n,S
        # Lemma 6: q=-v'/v<=1 on [n-1,n] and e*w*v(n-1)^(b-1)<1  =>  v>0 for ever
        if arb(1).exp()*S.w*S.at_int(n-1)**(S.b-1)<1:
            C1,B1=S.unit[-1]
            if n==1: ok=all(S.w/B1[i][0]<1 for i in range(M))
            else:
                B0=S.unit[-2][1]; ok=all(S.w*B0[i][0]**S.b/B1[i][0]<1 for i in range(M))
            if ok: return -1,n,S
        S.step()
    return 0,nmax,S
def bracket(b,lo,hi,digits):
    lo=fmpq(lo.numerator,lo.denominator); hi=fmpq(hi.numerator,hi.denominator)
    assert classify(b,lo)[0]==-1 and classify(b,hi)[0]==1
    while hi-lo>fmpq(1,10**digits):
        m=(lo+hi)/2; q=2**(int(digits*3.33)+4); m=fmpq(int(m*q),q)
        c=classify(b,m)[0]
        if c==0: break
        if c>0: hi=m
        else: lo=m
    return lo,hi
if __name__=='__main__':
    from fractions import Fraction as Q
    import time
    setup(90,44,64)
    out=[]
    for b in ('6/5','3/2','2','5/2','3','4','6','10'):
        t=time.time(); bq=fmpq(*map(int,(b.split('/')+['1'])[:2]))
        setup(90,44,64 if bq<fmpq(12,5) else 200)
        lo,hi=bracket(bq,Q(2,5),Q(int(bq.p),int(bq.p+bq.q)),25)
        L=arb(lo);H=arb(hi); eps=arb(bq)/(bq+1)-L.union(H); ra=eps*arb(bq+1)**(bq+3)
        print('beta',b,'g in [',L.str(28,radius=False),',',H.str(28,radius=False),'] eps(b+1)^(b+3)=',ra.str(10),'%.0fs'%(time.time()-t),flush=True)
        assert arb(hi-lo)<eps/1000; assert ra>0
        if bq>=2: assert ra<1
