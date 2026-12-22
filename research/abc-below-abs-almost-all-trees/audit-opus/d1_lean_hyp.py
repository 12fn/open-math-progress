"""Are the hypotheses of lean/Main.lean (Critical, hQ', hN) true for the real UA critical values?"""
from mpmath import mp, mpf, sqrt, findroot
mp.dps=30
N=400
t=[0]*(N+1); t[1]=1; c=[0]*(N+1)
for n in range(1,N):            # rooted trees A000081
    c[n]=sum(d*t[d] for d in range(1,n+1) if n%d==0)
    t[n+1]=sum(c[k]*t[n-k+1] for k in range(1,n+1))//n
P=lambda x: sum(t[n]*x**n for n in range(1,N+1))
from mpmath import exp
# tau=1: 1 = rho*exp(1+sum_{h>=2}P(rho^h)/h)
g=lambda r: r*exp(1+sum(P(r**h)/h for h in range(2,60)))-1
rho=findroot(g,(mpf('0.338'),mpf('0.339'))); print('rho',rho,rho>=mpf('0.33832'))
M=45
Pk={k:(mpf(1) if k==1 else P(rho**k)) for k in range(1,M*8+1) if k<=M*8}
poly=lambda s:s+s**2+2*s**3+4*s**4
x0=mpf('0.33832')
R={}
for k in range(1,M+1):
    R[k]=[0,rho**k]
    for a in range(1,M+1):
        R[k].append(sum(R[k][a+1-h]*(Pk[k*h] if k*h in Pk else rho**(k*h)) for h in range(1,a+1))/a)
print('first',all(R[k][1]>=x0**k for k in R),'init',all(Pk[k]>=poly(x0**k) for k in range(2,61)))
print('sum R1',sum(R[1]))
f=lambda i,j: sqrt(mpf(i+j-2)/(i*j))-sqrt(mpf(i+j-2)/(i+j))
def mass(A,J,w): return sum(w(a+1,j)*sum(R[1][a+1-h]*R[h][j] for h in range(1,a+1)) for a in range(1,A+1) for j in range(1,J+1))
L=mass(9,10,lambda i,j:1-f(i,j)); H1=mass(M-1,M,lambda i,j:1)
# Q=rho*phi_x = 1+sum_{h>=2} rho^h P'(rho^h).  H1 is only the direct (undifferentiated) part of N_1=Q.
Q=1+sum(sum(n*t[n]*rho**(h*n) for n in range(1,N+1)) for h in range(2,60))
mu=mpf('-0.020677081457')   # independent value from a2_finite_n.py
print('H1',H1,'Q',Q,'<=1.218',Q<=mpf('1.218'))
print('localMass',L,'(1-mu)Q',(1-mu)*Q,'hN',L<=(1-mu)*Q,'>1.218',L>mpf('1.218'))
