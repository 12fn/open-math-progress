"""small-ceiling gap, and shortest / largest monotone violations with single-jump coins"""
from core import *
import sys
def b1(S,K,M): return [0.]+[M if k>=K else 0. for k in range(1,S+1)]
print('scaling: lambda_max-1 with K=kappa/M, n=c^2/M^2')
for M in (.1,.05,.025):
    for kap in (.15,.3,.5,.8):
        row=[]
        for c2 in (.25,1,2,4):
            n=int(c2/M**2); 
            if n>2000: row.append(float('nan'));continue
            K=max(1,round(kap/M)); S=min(n,K+int(12/M)+3); b=b1(S,K,M)
            C=cov(b,n,np.eye(2*S+1)[S]); row.append(lam(C)-1)
        print(M,kap,np.round(row,5))
n=36;
# author's constants: K=ceil(sqrt n), c=1/300 would need n=1/(9e4 M^2): predict 1+cA
from scipy.integrate import quad
g=lambda u:u**-.5*np.exp(-1/(2*u)) if u>0 else 0.
A=2*np.sqrt(2/np.pi)*quad(lambda u:(1-u)*(g(u)-g(1-u)),.5,1)[0]; print('A',A,'best eta=A^2/(4sqrt2)',A*A/(4*2**.5))
for M,n in ((.005,400),(.01,400),(.01,900),(.001,1600)):
    K=int(np.ceil(n**.5)); C=cov(b1(n,K,M),n); x=np.r_[np.ones(n//2),-np.ones(n//2)]
    Q=x@C@x/n; print('M',M,'n',n,'Q-1',Q-1,'M sqrt n A',M*n**.5*A,'err bound',2**.5*n*M*M, 'lam',lam(C)-1)
best=None
for n in range(4,80):
    hit=[]
    for K in range(2,n):
        for M in (1e-4,.001,.01,.03,.1):
            l=lam(cov(b1(n,K,M),n))-1-M
            if l>1e-10*1: hit.append((l/M,K,M))
    if hit: print('first n with single-jump violation (float grid)',n,max(hit)); break
