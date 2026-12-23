import sys,time,math; sys.path.insert(0,sys.argv[1])
from dp import *
from fractions import Fraction as Fr
from mpmath import mp,mpf,log
mp.dps=100
# crude Bernoulli discrete-time DP on V itself as a check of the solver
def crude(l1,l2,p1,p2,N,dt):
    V=np.zeros(N+1);T=[0]*(N+1);t=0.;m=0
    while m<N:
        D=V[1:]-V[:-1]
        if D[m]>=p2: m+=1;T[m]=t;continue
        W=V.copy();W[1:]+=dt*(l1*np.maximum(p1-D,0)+l2*np.maximum(p2-D,0));V=W;t+=dt
    return T
s=DP([1,1],[2,1],6,200).run();c1=crude(1,1,2,1,6,1e-3);c2=crude(1,1,2,1,6,5e-4)
print([round(s.f(x),6) for x in s.T[1]]);print([round(2*b-a,5) for a,b in zip(c1,c2)])
sets=[((1,1),(2,1),400,400),((1,1),(10,1),400,400),((1,1),(1001,1),300,400),((1,1),(Fr(1001,1000),1),300,400),((1,3),(2,1),200,500),((1,20),(2,1),150,900),((Fr(1,10),10),(50,1),100,1200),((5,Fr(1,2)),(4,3),300,300),((1,1),(10**6,1),200,400)]
for lam,p,N,P in sets:
    t0=time.time();s=DP(lam,p,N,P).run();T=[mpf(x)/mpf(2)**P for x in s.T[1]]
    de=log(1+mpf(Fr(lam[1]).numerator)/Fr(lam[1]).denominator/(mpf(Fr(lam[0]).numerator)/Fr(lam[0]).denominator))/(mpf(Fr(lam[1]).numerator)/Fr(lam[1]).denominator)
    print(lam,p,'delta=%.8f'%de)
    for n in sorted({N//4,N//2,N}): print('  n',n,'width-delta %.3e  n^2* %.5f  T_n-delta n %.6f'%(T[n]-T[n-1]-de,n*n*(T[n]-T[n-1]-de),T[n]-de*n))
    print('  %.0fs'%(time.time()-t0),flush=True)
