"""Checks at the threshold w=g(b), in ball arithmetic, from the delay equation (certify_dde.Sol).
v_g is enclosed between the solutions at the two ends of a certified bracket of g (Theorem 1), so (3.9), the order of q,
log-concavity and q>=b q(t-1) are tested rigorously at sample times. Then the inequalities of Theorem 7 on a grid of b."""
import sys
if sys.flags.optimize: sys.exit('refusing to run under -O')
from fractions import Fraction as Q
from flint import arb, fmpq
import certify_dde as C
BS=[fmpq(11,10),fmpq(6,5),fmpq(3,2),fmpq(2),fmpq(21,10),fmpq(3),fmpq(4),fmpq(6)]
C.setup(110,60,64)
D={}
for b in BS:
    lo,hi=C.bracket(b,Q(37,100),Q(int(b.p),int(b.p+b.q)),40)
    A=C.Sol(b,lo);B=C.Sol(b,hi); rows=[]; n=0
    # samples: element left ends t=n+i/M
    while n<9:
        for i in range(0,C.M,4):
            a=A.left[n][i]; c=B.left[n][i]
            v=a.union(c); rows.append((n,i,v))
        if not (B.left[n][-1]>0 and B.left[n][-1]>arb(10)**(-30)): break
        A.step(); B.step(); n+=1
    val={(n,i):v for n,i,v in rows}; w=arb(lo).union(arb(hi))
    q={(n,i):(w*(arb(1) if n==0 else val[(n-1,i)])**arb(b)/v) for (n,i),v in val.items() if v>0}
    D[b]=(w,val,q)
    ks=sorted(q); good=[k for k in ks if q[k].rad()<arb(10)**-6*q[k].mid()]
    for x,y in zip(good,good[1:]): assert q[x]<q[y],(b,x,y)                 # log-concave: q strictly increasing
    for (n,i) in good:
        if n>=1 and (n-1,i) in q: assert q[(n,i)]>arb(b)*q[(n-1,i)],(b,n,i)   # q > b q(t-1)
    print('beta',b,'g=',w.str(25),'log-concave and q>b*q(t-1) at',len(good),'times up to t=',good[-1][0]+good[-1][1]/C.M,flush=True)
for b1,b2 in zip(BS,BS[1:]):
    w1,v1,q1=D[b1]; w2,v2,q2=D[b2]; assert w1<w2; m=0
    for k in sorted(set(v1)&set(v2)):
        if k==(0,0): continue
        if not (v1[k]>0): continue
        if k in q1 and k in q2 and q1[k].rad()<arb(10)**-6*q1[k].mid() and q2[k].rad()<arb(10)**-6*q2[k].mid(): 
            assert v1[k]>v2[k] and q1[k]<q2[k],(b1,b2,k); m+=1; last=k
    print('(3.9) and q-order',b1,b2,'at',m,'times up to t=',last[0]+last[1]/C.M)
# ---- Proposition 5b: for b=6 the limit P(s)=lim phi(s+n)/b^(s+n) is not constant (rigorous)
w,val,q=D[fmpq(6)]; b=arb(6); lows=[];ups=[]; lb=b.log(); c=(2/w).log()
for (n,i) in sorted(q):
    T=arb(n)+arb(i)/C.M
    if not (T>arb(19)/10) or not q[(n,i)].rad()<arb(10)**-6*q[(n,i)].mid(): continue
    f=-val[(n,i)].log(); s1=1/(b-1); s2=b/(b-1)**2
    lo=b**(-T)*(f+s1*(q[(n,i)]/w).log()+s2*lb)
    up=b**(-T)*(f+s1*(2*lb+((f+c/(b-1))/w).log())+s2*2*lb)
    lows.append((lo,T));ups.append((up,T))
L=max(lows,key=lambda z:float(z[0].mid())); U=min(ups,key=lambda z:float(z[0].mid()))
print('b=6: P(%s)>='%L[1].str(5),L[0].str(8),'and P(%s)<='%U[1].str(5),U[0].str(8)); assert L[0]>U[0]
# ---- Theorem 7, inequality chain on a grid 3<=B=b+1<=40 (B=3 is the worst case of every line)
E=arb(1).exp()
for j in range(0,741):
    B=arb(3)+arb(j)/20; be=B-1; e=B**(-B-2); w=be/B-e; N=B*B-B+1
    lower=1/N-B**(1-B)/be-E*B**(1-2*B); assert lower>1/(2*N)
    v2=e+(1/B+e)**B/B; assert v2<arb('1.371')*B**(-B-1)
    assert w*v2**be/e < arb(1)/(3*N)
    assert 1/N+B*((1+B*e)**B-1)+B**3/N*(1/B+e)**N<1
    assert 12*N*B**(-B-2)<1 and E*e<1
    assert B*((1+B*e)**B-1)<2*B**(1-B) and B**3/N*(1/B+e)**N<B**(1-B)
    if j: assert lower*N>pl[0] and (be/B)*arb('1.371')**be*B**(3+B-B*B)*N<pl[1]
    pl=(lower*N,(be/B)*arb('1.371')**be*B**(3+B-B*B)*N)
for b,g in ((2,'0.6629241815475705184452'),(3,'0.7497734566168014270048'),(4,'0.7999878046448020289638'),(6,'0.8571428329381913803283'),(10,'0.90909090909088038543001')):
    B=arb(b)+1; r=((B-1)/B-arb(g))*B**(B+2); assert 1-1/(B*B-B+1)-3*B**(1-B)<r and r<1
# direct: v(3) at w* for sample b versus the claimed lower bound
for j in range(0,17):
    b=fmpq(2)+fmpq(j,4); C.setup(80,40,64 if b<4 else 128); B=arb(b)+1; e=B**(-B-2)
    S=C.Sol(b,(B-1)/B-e); S.step(); S.step(); v2=S.at_int(2); v3=S.at_int(3)
    N=B*B-B+1; lower=1/N-B**(1-B)/(B-1)-E*B**(1-2*B)
    assert v3/e>lower and v3/e<1/N+B*((1+B*e)**B-1)+B**3/N*(1/B+e)**N, (b,v3/e,lower)
    assert (v2-(e+(1/B+e)**B/B)).contains(0)
print('Theorem 7 chain passed; all assertions passed')
