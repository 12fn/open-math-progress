# (a) l''<0 on [1.13,1.9] and l'<0 on [1.9,2.35], so l has one maximiser c* there; (b) kappa' = int R(c*,t) dt. Arb balls. (c) second evaluation with mpmath quadrature.
import sys
if not __debug__: sys.exit("Run this without -O: the checks are assert statements.")
from flint import arb, ctx
import mpmath as mp
ctx.prec=200
def J(a): return arb.pi().sqrt()/2*(a*a/4).exp()*(a/2).erfc()          # int_0^inf exp(-at-t^2) dt
def l2(c):  # second derivative. K(a)=a J(a): Ytilde = 2K(c)-K(2c);  J'=(aJ-1)/2, J''=(J+aJ')/2
    def K2(a): j=J(a); j1=(a*j-1)/2; return 2*j1+a*(j+a*j1)/2
    d=1+c*c; return (2-6*c*c)/d**3-(2*K2(c)-4*K2(2*c))
def l1(c):
    def K1(a): j=J(a); return j+a*(a*j-1)/2
    return 2*c/(1+c*c)**2-(2*K1(c)-2*K1(2*c))
def cells(lo,hi,N):
    for i in range(N):
        u=arb(lo)+(arb(hi)-arb(lo))*i/N; yield u.union(u+(arb(hi)-arb(lo))/N)
one=all(bool(l2(c)<0) for c in cells(1.129,1.901,4000)); two=all(bool(l1(c)<0) for c in cells(1.899,2.351,4000)); assert one and two and l1(arb(1.13))>0 and l1(arb(2.35))<0
print("l''<0 on [1.13,1.9]:", one, "  l'<0 on [1.9,2.35]:", two)
a,b=arb(1.13),arb(2.35)
for _ in range(150):
    m=((a+b)/2).mid()
    if l1(m)>0: a=m
    elif l1(m)<0: b=m
    else: break
assert l1(a)>0 and l1(b)<0; cs=a.union(b); ls=cs*cs/(1+cs*cs)-2*cs*(J(cs)-J(2*cs)); print("c* =",cs.str(30)); print("l* =",ls.str(30))
def within(z,lo,hi): assert z>arb(lo) and z<arb(hi),z
within(cs,"1.562239440914717","1.562239440914718"); within(ls,"0.199808674053132294","0.199808674053132295")
# R = 2c(e1 E1 - e2 E2), e1=exp(-ct-t^2), e2=exp(-2ct-t^2), E1=c^2t/2-c+ct^2-t/2, E2=c^2t-c-(t+c)/2
def mom(a,n): # int t^n exp(-at-t^2)
    m=[J(a),(1-a*J(a))/2]
    for k in range(1,n): m.append((k*m[k-1]-a*m[k])/2)
    return m[n]
def kap(c): return 2*c*((c*c/2-arb(1)/2)*mom(c,1)-c*mom(c,0)+c*mom(c,2)-(c*c-arb(1)/2)*mom(2*c,1)+arb(3)/2*c*mom(2*c,0))
print("kappa' =",kap(cs).str(30)); within(kap(cs),"0.290127165636778345","0.290127165636778346")
mp.mp.dps=30; c=mp.findroot(lambda c: mp.diff(lambda z: z*z/(1+z*z)-2*z*mp.quad(lambda t:(mp.exp(-z*t)-mp.exp(-2*z*t))*mp.exp(-t*t),[0,1,3,12]),c),1.56)
R=lambda t:2*c*(mp.exp(-c*t-t*t)*(c*c*t/2-c+c*t*t-t/2)-mp.exp(-2*c*t-t*t)*(c*c*t-c-(t+c)/2)); k2=mp.quad(R,[0,1,3,12]); print("mpmath: c*",mp.nstr(c,15)," kappa'",mp.nstr(k2,20)); assert abs(c-mp.mpf("1.562239440914717547"))<1e-15 and abs(k2-mp.mpf("0.290127165636778345"))<1e-15
def Y0(n,c,K=None): # exact Y_0 of p(n,x), by number of colours seen
    x=c/(c+mp.sqrt(n)); import numpy as np
    x=float(x); q=1-x; u=q/n; K=int(40/x)+5; d=np.arange(min(n,K)+2); P=np.zeros(len(d)); P[0]=1; w=np.minimum(u*d,q); A=np.ones(len(d)); C=np.ones(len(d)); S=0.; Q=1.
    for k in range(K):
        S+=Q*(P*(A*(2-w)-C*(1+q-w))).sum(); A*=1-w; C*=q-w; N_=P*d/n; N_[1:]+=P[:-1]*(n-d[:-1])/n; P=N_; Q*=q
    return x*S
cf=float(c); far=9
for n in (100,1000,10000,40000):
    v=(float(n)**.5*(Y0(n,c)-float(2*c*mp.quad(lambda t:(mp.exp(-c*t)-mp.exp(-2*c*t))*mp.exp(-t*t),[0,1,3,12]))))
    print(n,"sqrt(n)(Y_0-Ytilde) at c*:",v); assert abs(v-float(k2))<.6*far and abs(v-float(k2))<.25/n**.5; far=abs(v-float(k2))
print("ALL OK")
