# referee, float: Theorem 1 with random G1<G2 (G2 not monotone) and random non-increasing histories; Theorem 8(d); Theorem 7 constants
import numpy as np
rng=np.random.default_rng(7); N=1500
def solve(G,psi,T):
    v=np.empty((T+1)*N+1); v[:N+1]=psi
    for n in range(T):
        f=G(np.abs(v[n*N:(n+1)*N+1])); c=np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2/N)]); v[(n+1)*N:(n+2)*N+1]=v[(n+1)*N]-c
        if abs(v[(n+2)*N])>50: return v[:(n+2)*N+1]
    return v
bad=0;m=0;cross=0;worst=9
for _ in range(1500):
    a,b,c=rng.uniform(.2,4),rng.uniform(.05,1.3),rng.uniform(0,.8)
    st=rng.uniform(0,2)
    G1=lambda x:b*(x**a+c*np.minimum(x,st)) if a>.3 else b*x
    k,ph,am=rng.uniform(1,25),rng.uniform(0,6),rng.uniform(.01,.6)
    G2=lambda x:G1(x)*(1+am*(1.02+np.sin(k*x+ph)))
    inc=rng.exponential(1,N)*(rng.random(N)<.02); psi=np.concatenate([[0],np.cumsum(inc)]); psi=1+rng.uniform(0,2)*(psi[-1]-psi)/max(psi[-1],1e-9)
    x=solve(G1,psi,9);y=solve(G2,psi,9);L=min(len(x),len(y)); d=(x[:L]-y[:L])[N+1:]
    scale=1e-6*(1+np.abs(x[N+1:L]))*0+1e-9; bad+=(d<-2e-6*(1+np.abs(y[N+1:L]))).any(); worst=min(worst,(d/(1+np.abs(y[N+1:L]))).min()); m+=1; cross+=(y[-1]<0)
print('Theorem 1 random:',m,'pairs',cross,'with overshoot; violations beyond trapezoid error',bad,'worst rel diff %.1e'%worst)
def thr(F):
    lo,hi=0,1/F(np.array([1.]))[0]
    for _ in range(45):
        w=(lo+hi)/2; v=solve(lambda x:w*F(x),1.,30); lo,hi=(lo,w) if v.min()<=0 else (w,hi)
    return lo,solve(lambda x:lo*F(x),1.,4)
# elasticities: F1=x^2(2-x)?: e=2-x/(2-x); F2=x^2: 2 ; F3=x^2(1+x)^-.5... ; F4 = x^3/(1+x^2): 3-2x^2/(1+x^2) non-increasing
fam={'x^2/(1+x)^2 (2-2x/(1+x))':lambda x:x**2/(1+x)**2,'x^2':lambda x:x**2,'x^3/(1+x^2)':lambda x:x**3/(1+x**2),'x^3':lambda x:x**3,'x(1+x)  e=1+x/(1+x) incr':lambda x:x+x*x}
R={k:thr(F) for k,F in fam.items()}
for k,F in fam.items(): print('%-30s w F(1)=%.6f'%(k,R[k][0]*F(np.array([1.]))[0]))
K=list(fam)
for i,j in((0,1),(1,2),(2,3),(0,2),(1,3)): 
    d=R[K[i]][1]-R[K[j]][1]; print(K[i],'<=',K[j],'min(v1-v2)=%.1e'%d.min())
# constants of Theorem 7, B from 3 to 60
from mpmath import mp,mpf,e as E
mp.dps=60; prev=None; ok=True
for i in range(0,2000):
    B=mpf(3)+mpf(i)*3/100; b=B-1; N=B*B-B+1; e=B**(-B-2); w=b/B-e
    t1=N*B**(1-B)/b; t2=N*E*B**(1-2*B); v2=e+B**(-B-1)*(1+B*e)**B; t3=N*(1-1/B)*mpf('1.371')**(B-1)*B**(-(B*B-B-3)); t4=v2*B**(B+1); t5=12*N*e; t6=mp.exp(N*B**(-B-1))
    ok&= t1+t2<.5 and w*v2**b/e*N<=t3<mpf(1)/3 and t4<=mpf('1.371') and t5<1 and t6<=1.1 and mpf('1.1')*B**(3-N)/N<=B**(1-B) and B*((1+B*e)**B-1)<=2*B**(1-B) and b*(b-1)<=2*(B*B-3*B+1)
    ok&= 1/N+B*((1+B*e)**B-1)+B**3/N*(1/B+e)**N<1 and E*e**(b-1)<1
    if prev: ok&=all(x<=y for x,y in zip((t1,t2,t3,t4,t5,t6),prev))
    prev=(t1,t2,t3,t4,t5,t6)
    if i==0: print('B=3:',[mp.nstr(x,7) for x in prev],mp.nstr(t1+t2,6))
print('Theorem 7 constants, monotone and within bounds on 3<=B<63:',bool(ok))
