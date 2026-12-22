"""Independent recomputation. Starts from the physical signal model, not from the author's formula.
Relay gain G^2 = Pr/(Ps|hsr|^2+V+Nr), V = a Pr^b; two-tap destination signal."""
import sys, numpy as np, mpmath as mp
mp.mp.dps = 50
def fixed(C,D,B,T,q,A=1,b=1):
    q=mp.mpf(q); u=1-q; s=C*q/(1+A*u**b)
    return D*q, B*u*(s-T)/(1+s), s
def closed(C,D,B,T,q,**k):
    m,z,_=fixed(C,D,B,T,q,**k)
    if z<=0: return 1-m*mp.exp(-T/m)/(m-z)
    return 1-(m*mp.exp(-T/m)-z*mp.exp(-T/z))/(m-z)
def quad(C,D,B,T,q):
    # condition on X instead of Y (opposite order to the paper); direct SINR threshold in Y
    m,z,s=fixed(C,D,B,T,q); u=1-mp.mpf(q)
    def pY(x):                       # P(sinr<T | X=x), solved from the SINR
        n=(1+s)*(T-m*x); return 1-mp.exp(-n/(B*u*(s-T)))
    top=T/m; pts=[top*mp.mpf(j)/40 for j in range(41)]
    return mp.quad(lambda x: pY(x)*mp.exp(-x), pts)
W=[((100,1,2,5),('0.3','0.7','0.9')),((1000,100,mp.mpf('1.00199'),1),('0.95','0.99','0.999'))]
for P,qs in W:
    v=[]
    for q in qs:
        a,b=closed(*P,q),quad(*P,q); v.append(a)
        print(P[0],q,mp.nstr(a,25),'quad diff',mp.nstr(a-b,3)); assert abs(a-b)<mp.mpf(10)**-30
    g=v[1]-max(v[0],v[2]); print(' gap',mp.nstr(g,8),'gap/outage',mp.nstr(g/v[1],4),'success ratio mid/right',mp.nstr((1-v[1])/(1-v[2]),6))
# Monte Carlo with complex Gaussian channels and the signal chain
rng=np.random.default_rng(20261222); C,D,B,T=100.,1.,2.,5.; N=2_000_000; R=50
for q in (.3,.7,.9):
    fail=0
    for _ in range(R):
        cn=lambda v:(rng.standard_normal(N)+1j*rng.standard_normal(N))*np.sqrt(v/2)
        hsd,hrd=cn(D),cn(B); Ps,Pr=q,1-q; V=Pr
        G2=Pr/(Ps*C+V+1)
        noise=1+abs(hrd)**2*G2*(V+1)
        sinr=(Ps*abs(hsd)**2+Ps*C*G2*abs(hrd)**2)/noise
        fail+=np.count_nonzero(sinr<T)
    n=N*R; p=fail/n; se=(p*(1-p)/n)**.5; e=float(closed(100,1,2,5,str(q)))
    print('MC',q,p,'se %.2e'%se,'z-score %.2f'%((p-e)/se))
