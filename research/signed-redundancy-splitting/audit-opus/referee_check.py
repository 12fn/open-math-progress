import numpy as np
from fractions import Fraction as F
from math import log2
from scipy.optimize import minimize_scalar
def ipf(P,ab=True,n=20000):
    q=np.ones_like(P)/P.size
    for _ in range(n):
        q0=q.copy()
        q=q*(P.sum(2)/q.sum(2))[:,:,None]
        q=q*(P.sum(1)/q.sum(1))[:,None,:]
        if ab: q=q*(P.sum(0)/q.sum(0))[None]
        if abs(q-q0).max()<1e-16: break
    return q
def split(q,P):
    s=q.sum((1,2));a=q.sum((0,2));b=q.sum((0,1));sa=q.sum(2);sb=q.sum(1);ab=q.sum(0)
    out={}
    with np.errstate(all='ignore'):
        x=np.log2(sa/np.outer(s,a));y=np.log2(sb/np.outer(s,b));j=np.log2(q/(s[:,None,None]*ab[None]))
        jP=np.log2(P/(s[:,None,None]*P.sum(0)[None]))
    X=x[:,:,None]+0*q;Y=y[:,None,:]+0*q;C=X+Y-j
    for d in(1,-1):
        g=(d*X>1e-12)&(d*Y>1e-12)&(d*j>1e-12)&(d*C>1e-12)&(q>0)
        R=d*(q*np.where(g,C,0)).sum()
        f=lambda p,v:d*np.where((p>0)&(d*v>0),p*np.nan_to_num(v),0).sum()
        mass=q[g].sum()
        out[d]=dict(R=R,A=f(sa,x),B=f(sb,y),AB=f(P,jP),massR=mass,massB=sb[(d*y>0)].sum())
    return out
if __name__=='__main__':
    P=np.array([1,2,4,2,3,4,3,1]).reshape(2,2,2)/20
    print('fit err',abs(ipf(P)-P).max())
    # one-dimensional feasible family: counts + t*parity, exact stationarity
    par=np.array([1,-1,-1,1,-1,1,1,-1]).reshape(2,2,2)
    H=lambda t:(lambda r:(r*np.log(r)).sum())(P+t*par)
    print('1d opt t',minimize_scalar(H,bounds=(-.049,.049),method='bounded',options=dict(xatol=1e-12)).x)
    for n,q in(('Phat',ipf(P)),('Pind',ipf(P,False))):
        r=split(q,P);print(n)
        for d in r:print(d,{k:round(v,6) for k,v in r[d].items()},'cond means',r[d]['R']/max(r[d]['massR'],1e-99),r[d]['B']/r[d]['massB'])
    T=np.zeros((2,2,2));T[0,0,0]=.4;T[0,0,1]=.1;T[1,1,1]=.5
    print('T7',split(T,T))
    # random: prop 2, positive upper edge, Thm4
    rng=np.random.default_rng(1);viol=both=0;bad=0
    for _ in range(4000):
        p=rng.dirichlet(np.ones(8)*rng.choice([.5,1,5])).reshape(2,2,2)
        if p.min()<1e-4: continue
        q=ipf(p,n=3000);r=split(q,p)
        s=p.sum((1,2))[1];a=p.sum((0,2))[1];b=p.sum((0,1))[1]
        c=lambda m,u,v:(m-u*v)/np.sqrt(u*(1-u)*v*(1-v))
        rsa=c(p.sum(2)[1,1],s,a);rsb=c(p.sum(1)[1,1],s,b);rab=c(p.sum(0)[1,1],a,b)
        vs=[r[d]['R']>r[d]['B']+1e-9 for d in(1,-1)]
        viol+=any(vs);both+=all(vs)
        if any(vs) and rsb*(rsb-rsa*rab)>=0: bad+=1
        if r[1]['B']>r[1]['AB']+1e-9 or r[1]['A']>r[1]['AB']+1e-9: bad+=100
    print('viol',viol,'both',both,'bad',bad)
    # Thm 4 path, bits
    e=.3;p=np.zeros((2,2,2))
    for S in(0,1):
        for B in(0,1):
            t=.5+e*(S+B-1);p[S,1,B]=t/4;p[S,0,B]=(1-t)/4
    q=ipf(p)
    print('at indep',split(q,p))
    for t in(.1,.01,.001,1e-4):
        k=q[1,:,:].copy();qt=q.copy()
        # b* minimises beta
        bs=int(np.argmin(q[1,0]/q[0,0]));qt[1,:,bs]*=np.exp(t);qt/=qt.sum()
        Pt=p+qt-q;f=ipf(Pt);r=split(f,Pt);print(t,abs(f-qt).max(),[(round(r[d]['R'],5),r[d]['B']) for d in r])
    # Thm4 S ternary/quaternary, B binary, A 3
    ok=0
    for _ in range(100):
        nS=int(rng.integers(3,5)); ps=rng.dirichlet(np.ones(nS)*3);pb=rng.dirichlet([3,3]);A=rng.dirichlet(np.ones(3)*3,size=(nS,2))
        p=np.einsum('s,b,sba->sab',ps,pb,A);q=ipf(p)
        v=(q[:,0,1]/q[:,0,0]);ss=int(np.argmin(v));t=1e-5;qt=q.copy();qt[ss,:,1]*=np.exp(t);qt/=qt.sum()
        r=split(qt,qt)
        ok+=all(r[d]['R']>50*r[d]['B']>0 for d in r)
    print('Thm4 B-binary ok',ok,'/100')
    # Pind with |S|=3 search
    best=None
    for _ in range(200000):
        w=rng.integers(1,10,3);a=rng.integers(1,10,3);b=rng.integers(1,10,3)
        ps=w/w.sum();pa=np.stack([a/10,1-a/10],1);pb=np.stack([b/10,1-b/10],1)
        q=np.einsum('s,sa,sb->sab',ps,pa,pb);r=split(q,q)
        m=min(r[d]['R']/r[d]['B'] if r[d]['B']>1e-9 else 0 for d in r)
        if best is None or m>best[0]:best=(m,w,a,b,r);
    print('Pind S=3',best)
