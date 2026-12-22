"""Look for something faster than Theorem 2.
A: N pieces, free durations t_i and areas a_i, |a_i|<=t_i, minimise sum t (SLSQP, random starts).
B: GRAPE-like, 120 equal slices at fixed T, minimise the gate defect below and at the claimed minimum."""
from common import *
import sys
from scipy.optimize import minimize
from multiprocessing import Pool
def step(t,a,d):                  # smooth quaternion of one piece and derivatives in t, a
    r=sqrt(a*a+d*d*t*t+1e-300); s,c=sin(r/2),cos(r/2); g=s/r; gp=(c/2-g)/r
    q=np.array([c,-a*g,0,-d*t*g]); rt,ra=d*d*t/r,a/r
    dt=np.array([-s/2*rt,-a*gp*rt,0,-d*g-d*t*gp*rt]); da=np.array([-s/2*ra,-g-a*gp*ra,0,-d*t*gp*ra])
    return q,dt,da
def word(t,a,d):
    S=[step(x,y,d) for x,y in zip(t,a)];n=len(t);P=[np.array([1.,0,0,0])]
    for s in S:P.append(qm(s[0],P[-1]))
    R=np.array([1.,0,0,0]);J=np.zeros((4,2*n))
    for i in range(n-1,-1,-1):
        J[:,i]=qm(R,qm(S[i][1],P[i]));J[:,n+i]=qm(R,qm(S[i][2],P[i]));R=qm(R,S[i][0])
    return P[-1],J
def runA(arg):
    memo={}
    def word(t,a,d,W=globals()['word']):
        k=(t.tobytes(),a.tobytes())
        if k not in memo: memo.clear(); memo[k]=W(t,a,d)
        return memo[k]
    d,A,N,seed=arg;rng=np.random.default_rng(seed);f=F(A,d)
    t=rng.dirichlet(np.ones(N)*rng.choice([.4,1,4]))*f*rng.uniform(.7,1.6)
    a=t*(rng.uniform(-1,1,N) if rng.random()<.5 else rng.choice([-1,1],N))
    con=[dict(type='eq',fun=lambda x:np.append(word(x[:N],x[N:],d)[0][1:],x[N:].sum()-A),
              jac=lambda x:np.vstack([word(x[:N],x[N:],d)[1][1:],np.r_[np.zeros(N),np.ones(N)]])),
         dict(type='ineq',fun=lambda x:np.r_[x[:N]-x[N:],x[:N]+x[N:]],jac=lambda x:np.block([[np.eye(N),-np.eye(N)],[np.eye(N),np.eye(N)]]))]
    try:r=minimize(lambda x:x[:N].sum(),np.r_[t,a],jac=lambda x:np.r_[np.ones(N),np.zeros(N)],constraints=con,method='SLSQP',options=dict(maxiter=400,ftol=1e-11))
    except Exception:return 9e9
    x=r.x;err=np.linalg.norm(con[0]['fun'](x));viol=min(con[1]['fun'](x).min(),0)
    return x[:N].sum() if err<1e-7 and viol>-1e-7 else 9e9
def runB(arg):
    d,A,frac,seed=arg;N=120;rng=np.random.default_rng(seed);T=F(A,d)*frac;h=T/N;t=np.full(N,h)
    u=np.repeat(rng.uniform(-1,1,12),10)*rng.choice([1,3])
    def fun(u):
        q,J=word(t,u*h,d);e=(u.sum()*h-A)/2
        return q[1:]@q[1:]+e*e,2*h*(q[1:]@J[1:,N:])+e*h
    r=minimize(fun,np.clip(u,-1,1),jac=True,bounds=[(-1,1)]*N,method='L-BFGS-B',options=dict(maxiter=250,ftol=1e-15,gtol=1e-10));return sqrt(r.fun)
if __name__=="__main__":
    pts=[(.2,pi/300),(.2,2*pi+pi/300),(.2,-2*pi+pi/300),(.2,pi/2),(.1,1.),(.5,.3),(.5,4.),(.5,9.),(1.,.5),(1.,4.4429),(1.,11.),(sqrt(3),pi/2),(sqrt(3),4.),(3.,1.),(3.,3.),(3.,5.5),(8.,2.)]
    with Pool(10) as p:
        print("A   Delta     area     Theorem2    best found   gap     feasible/hits(1e-6)")
        for d,A in pts:
            v=[]
            for N in (3,5,8): v+=p.map(runA,[(d,A,N,1000*N+s) for s in range(100)],chunksize=5)
            v=np.array(v);b=v.min();f=F(A,d)
            print("  %7.4f %8.4f %12.7f %12.7f %9.1e  %d/%d"%(d,A,f,b,b-f,(v<1e9).sum(),(v<f+1e-6).sum()),"FASTER" if b<f-1e-6 else "",flush=True)
        print("B   Delta     area  best defect over 20 starts at T/T2 =0.90 0.95 0.98 1.00 (1.00 limited by slice grid)")
        for d,A in pts[:1]+pts[3:4]+pts[5:7]+pts[9:10]+pts[15:17]:
            print("  %7.4f %8.4f "%(d,A),*["%.2e"%min(p.map(runB,[(d,A,q,s) for s in range(20)])) for q in (.90,.95,.98,1.)],flush=True)
