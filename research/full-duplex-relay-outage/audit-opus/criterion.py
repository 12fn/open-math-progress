"""H<T criterion: quasiconvex <=> mu(q)(z-qz') <= T wherever s>T. Also unit-gain witness and gap-size table for D->infinity."""
import mpmath as mp, random
mp.mp.dps=40; random.seed(2)
def z(q,C,B,T,A,b): u=1-q; s=C*q/(1+A*u**b); return B*u*(s-T)/(1+s)
def F(q,C,D,B,T,A,b):
    m=D*q; v=z(q,C,B,T,A,b)
    if v<=0: return 1-m*mp.exp(-T/m)/(m-v)
    return 1-(m*mp.exp(-T/m)-v*mp.exp(-T/v))/(m-v)
def mu(m,v,T):
    w=T/v; d=w-T/m
    if abs(d)<mp.mpf(10)**-10: return w*(mp.mpf(1)/2-d/12)
    return w*(1/d-1/mp.expm1(d))
agree=nq=0
for _ in range(400):
    T=mp.mpf(10)**random.uniform(-1,1);C=T*(1+mp.mpf(10)**random.uniform(0,5));D=T*mp.mpf(10)**random.uniform(-1.,1.5)
    A=mp.mpf(10)**random.uniform(-3,1);b=mp.mpf(random.choice([1,random.uniform(.05,1)]));B=T*(1+C)/(C-T)*mp.mpf(random.uniform(.3,.999))
    P=(C,B,T,A,b); g=[1-mp.mpf(10)**(-4*mp.mpf(j)/150) for j in range(1,151)]
    crit=True
    for q in g:
        v=z(q,*P)
        if v<=0: continue
        dz=mp.diff(lambda x:z(x,*P),q); 
        if mu(D*q,v,T)*(v-q*dz)>T: crit=False
    f=[F(q,C,D,B,T,A,b) for q in g]+[1-mp.exp(-T/D)]
    mn=f[0];pre=[]
    for x in f: mn=min(mn,x);pre.append(mn)
    ok=True;suf=f[-1]
    for i in range(len(f)-1,-1,-1):
        suf=min(suf,f[i])
        if f[i]>max(pre[i],suf)+mp.mpf(10)**-30: ok=False
    nq+=not ok; agree+=ok==crit
print('criterion agrees with grid quasiconvexity in',agree,'of 400;',nq,'violations')
for C in (100,10**4):
    print('unit gains D=B=1,T=2,C',C,[mp.nstr(F(mp.mpf(q),C,1,1,2,1,1),12) for q in ('0.2','0.5','0.95')])
