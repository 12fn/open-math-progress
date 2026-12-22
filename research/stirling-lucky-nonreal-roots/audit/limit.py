# referee: LIMIT.md checks. (a) symbolic variance; (b) exact E I_i via backward cut chain; (c) simulation of the comparison and of D_i
import sympy as sp, numpy as np, math
u,w=sp.symbols('u w',positive=True); l=sp.log(2)
c=sp.integrate(u**2*sp.exp(-u),(u,0,w))+sp.integrate((2*u-w-1)**2*sp.exp(-u),(u,w,l))+sp.Rational(1,2)*(2*l-w-1)**2
print('cond2nd-diff',sp.simplify(sp.expand(c-(3*sp.exp(-w)-4*l+2*w))),'v',sp.simplify(sp.integrate(sp.expand(c*sp.exp(w)),(w,0,l))))
m1=sp.integrate(u*sp.exp(-u),(u,0,w))+sp.integrate((2*u-w-1)*sp.exp(-u),(u,w,l))+sp.Rational(1,2)*(2*l-w-1); print('cond mean',sp.simplify(m1))
# (b) P(I_{K+1}=1): chain (g_k), need b_K-b_j<=0 all j<K. for each start g=g_K uniform on 0..2K
def EI(K):
    tot=0.0
    # state arrays: rows start g, cols current g
    G=2*K+1; P=np.eye(G)
    bK=np.arange(G)-K
    for k in range(K,0,-1):
        n=2*k-1; g=np.arange(G); 
        p2=np.clip(g-1,0,n)/n; p1=((g>=1)&(g-1<=n-1))/n; p0=1-p2-p1
        p0=np.clip(p0,0,1)
        N=P*p0; N[:,:-1]+=(P*p1)[:,1:]; N[:,:-2]+=(P*p2)[:,2:]
        b=g-(k-1); N[(bK[:,None]-b[None,:])>0]=0; P=N
    return P.sum()/G
import sys
rows={}
from fractions import Fraction
for L in open('rows_mine.txt'):
    a=list(map(int,L.split())); rows[a[0]]=a[1:]
mean={n:float(Fraction(sum(j*x for j,x in enumerate(r)),sum(r))) for n,r in rows.items()}
S=1.0; mu=1-math.log(2)
for K in range(1,301):
    S+=EI(K); n=K+1
    if n in(2,3,10,25): print('n',n,'chain',S,'rows',mean[n])
    if n in(25,50,100,200,300): print('  n',n,'E X-mu n',S-mu*n,'/n^(1/3)',(S-mu*n)/n**(1/3))
