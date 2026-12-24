# mu=1. Bifurcation coefficient at R0=1, any gamma: h = u.A1.v/(u.v), A(eps v)=A0+eps A1. h>0 <=> backward.
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
from mpmath import mp,mpf
import numpy as np
JIT=[0]
mp.dps=70   # resonant rates are split by a relative 1e-16 shift, harmless at 70 digits
def mul(f,g):
    o={}
    for a,x in f.items():
        for b,y in g.items(): o[a+b]=o.get(a+b,0)+x*y
    return o
def add(*fs):
    o={}
    for c,f in fs:
        for a,x in f.items(): o[a]=o.get(a,0)+c*x
    return o
def conv(q,f): # int_0^a e^{-q(a-u)} f(u) du
    JIT[0]+=1;q=q+(q+1)*mpf(10)**-16*JIT[0]
    o={}
    for l,x in f.items(): o[l]=o.get(l,0)+x/(q-l);o[q]=o.get(q,0)-x/(q-l)
    return o
I=lambda f:sum(x/(1+l) for l,x in f.items())   # int e^{-a} f
def setup(r,s,b,g,n):
    JIT[0]=0
    D=r+s;F=(s+1)/(s+1+r);R=r/F;Z=mpf(0);x0={Z:s/D,D:r/D};E=lambda f:conv(s,f);K=lambda f:conv(s+b+g,f)
    e=E(x0);Kx=K(x0);Ke=K(e);c=b/(1+g+D);om=add((c*(s*n/(1+g)),{Z:mpf(1)}),(c*(n-1),x0));m=(n-1)*b*R;L=s+1
    A0=[[R*I(mul(om,Kx)),R*I(mul(om,Ke))],[m*L*I(mul(e,Kx)),m*L*I(mul(e,Ke))]]
    return locals()
def coef(r,s,b,g,n):
    q=setup(r,s,b,g,n);x0,E,K,e,Kx,Ke,om,m,L,A0,D,R,c=[q[i] for i in('x0','E','K','e','Kx','Ke','om','m','L','A0','D','R','c')]
    tr=A0[0][0]+A0[1][1];rho=(tr+mp.sqrt((A0[0][0]-A0[1][1])**2+4*A0[0][1]*A0[1][0]))/2
    Y=A0[0][1];k=rho-A0[0][0];u=(A0[1][0],rho-A0[0][0])   # right (Y,k), left u
    X=add((Y,Kx),(k,Ke));Z=mpf(0);dp=add((-b*r,conv(Z,X)));dx=add((s,conv(D,dp)));de=add((1,E(dx)),(-k,conv(s,e)))
    dom=add((c*s*n*(n-1)/(1+g),dp),(c*(n-1),dx),(c*(n-1)*(n-2),mul(x0,dp)))
    dKe=K(de);dKx=K(dx);pe=add((1,de),(n-2,mul(dp,e)))
    a1=R*(I(mul(dom,X))+I(mul(om,add((Y,dKx),(k,dKe)))))
    a2=m*(2*k*I(mul(e,X))+L*(I(mul(pe,X))+I(mul(e,add((Y,dKx),(k,dKe))))))
    return rho,(u[0]*a1+u[1]*a2)/(u[0]*Y+u[1]*k),k/Y,(Y,k)
def crit(r,s,g,n):
    f=lambda b:setup(r,s,b,g,n)
    def rh(b):
        a=setup(r,s,b,g,n)['A0'];return (a[0][0]+a[1][1]+mp.sqrt((a[0][0]-a[1][1])**2+4*a[0][1]*a[1][0]))/2
    hi=mpf(1)
    while rh(hi)<1:
        hi*=4
        if hi>1e9: return None
    lo=mpf(0)
    for _ in range(60):
        md=(lo+hi)/2
        if rh(md)<1: lo=md
        else: hi=md
    return hi
if __name__=='__main__':       # usage: bifg.py SETS SEED ; asserts h < 0 (forward) at every sampled critical point, gamma = 0 and gamma > 0
    N,seed=int(sys.argv[1]),int(sys.argv[2]);rng=np.random.default_rng(seed);cnt={'gamma=0':0,'gamma>0':0,'no critical beta below 1e9':0};top={'gamma=0':-1e9,'gamma>0':-1e9}
    for t in range(N):
        W=rng.choice([1,2,3]);r,z=[mpf(float(10**x)) for x in rng.uniform(-W,W,2)];g=mpf(0) if rng.random()<.2 else mpf(float(10**rng.uniform(-W,W)));n=int(1+rng.choice([1,1,2,3,10,100]))
        b=crit(r,1+z,g,n)
        if b is None: cnt['no critical beta below 1e9']+=1;continue
        b+=mpf('1.2345e-9')*b
        rho,h,c,(Y,k)=coef(r,1+z,b,g,n);v=h/(Y+k)*(2+z);nm='gamma>0' if g>0 else 'gamma=0'
        assert abs(rho-1)<1e-6 and v<0 and Y>0 and k>0,('not forward',[float(x) for x in(r,1+z,b,g,n,v)])      # nan fails here too
        cnt[nm]+=1;top[nm]=max(top[nm],float(v))
    assert cnt['gamma=0']>=N//10 and cnt['gamma>0']>=2*N//5 and sum(cnt.values())==N,cnt
    print(N,'sets, seed',seed,cnt,'; largest scaled coefficient (negative = forward)',top);print('ALL OK')
