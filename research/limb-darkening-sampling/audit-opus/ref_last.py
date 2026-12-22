src=open('ref_mc.py').read(); exec(src[:src.index('N=600_000')])
from scipy.stats import binom
rng=np.random.default_rng(424242)
s18=18**.5
J=lambda v:9*s18*(np.arctan(s18*(v-2/3))+s18*(v-2/3)/(1+18*(v-2/3)**2))
D=12+J(1.)-J(0.);A=118.981586238961517
lo=np.array([0,-(8+6*2**.5),-1.]);hi=np.array([9.,0,9.]);n=e=m=0
for _ in range(900):
    c=lo+(hi-lo)*rng.random((2_000_000,3));c=c[phys(c)];n+=len(c);e+=(8*c[:,2]<=-3*c[:,1]).sum();m+=mod(c).sum()
for nm,x,p in(('endpoint',e/n,12/D),('modified',m/n,A/D)):print(n,nm,x,p,'z',(x-p)/math.sqrt(p*(1-p)/n))
# condition III dropped: volume over a wide box, closed-form min of quadratic on [0,1]
def pos(c):
    a,b,cc=c[:,0],-.75*c[:,1],2*c[:,2]
    with np.errstate(all='ignore'):
        t=b/cc; vm=np.where((cc>0)&(t>0)&(t<1),a-b*b/cc,np.inf)
    return (c.sum(1)<1)&(a>0)&(a-2*b+cc>0)&(vm>0)
l=np.array([0,-17.,-8.]);h=np.array([9.5,6.,10.]);k=t=0;ext=[]
for _ in range(100):
    c=l+(h-l)*rng.random((2_000_000,3));c=c[pos(c)];k+=len(c);t+=2_000_000;ext.append(np.r_[c.min(0),c.max(0)])
v=k/t*np.prod(h-l);print('no III volume',v,'+-',v/k**.5,'predicted',D/9+4/3,np.min(ext,0)[:3],np.max(ext,0)[3:])
print('ratios without III: P/',(D/9)/(D/9+4/3),'A-G/',(A/9)/(D/9+4/3))
p=A/D
print('two sided',binom.sf(9529,10000,p)+binom.cdf(math.floor(1e4*(2*p-.953)),10000,p),binom.sf(9524,10000,p)+binom.cdf(math.floor(1e4*(2*p-.9525)),10000,p))
def vec(U):
    u,w,h=U.T;s=D*u;r=np.cbrt(w);p=r*np.sqrt(h);e=s<=12;tau=s/3-1
    y=2*s*p/3;x=tau*p;tt=D*(1-u[~e]);a=np.zeros(len(tt));b=np.ones(len(tt));J0=J(0.)
    for _ in range(52):
        q=(a+b)/2;g=J(q)-J0<tt;a=np.where(g,q,a);b=np.where(g,b,q)
    v=(a+b)/2;X=p[~e]/(2*((v-2/3)**2+1/18));x[~e]=X;y[~e]=8*v*X/3
    return np.c_[r+y-x,-y,x]
U=rng.random((2_000_000,3));t0=time.time();S=vec(U);print('vectorised transform us/draw',(time.time()-t0)/2)
ref=np.array([sing.transform(*q) for q in U[:20000]]);print('max diff vs author',abs(ref-S[:20000]).max())
print('all physical (float test)',phys(S).mean())
# total refused mass
import random
rd=random.Random(1);tot=0
for k in range(44,53):
    f=0
    for _ in range(4000):
        for which in(1,2):
            q=[rd.random() or .5 for _ in range(3)];q[which]=1-2.0**-k*rd.uniform(.5,1)
            try:sing.transform(*q)
            except ArithmeticError:f+=1
    tot+=f/4000*2.0**-(k+1)
print('refused probability about',tot+2*2.0**-53)
