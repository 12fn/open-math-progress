"""FLOATING POINT, evidence for an open question only. Equal rates rho, q = exp(2 pi i k/L). The total is rho^n times a
polynomial of degree at most n in rho. Are its zeros ever real when it is not the zero polynomial? Needs numpy.
"""
import numpy as np, cmath, math
from math import gcd
def Z(rho,q,n,r):
    # rho a^2 -(1-q)a - rho=0
    a=((1-q)+cmath.sqrt((1-q)**2+4*rho*rho))/(2*rho); b=a;c=d=-1/a
    def po(x,m):
        v=1
        for i in range(m): v*=1-x*q**i
        return v
    B=[[0]*(n+r+1) for _ in range(n+r+1)]
    for i in range(n+r+1):
        B[i][0]=1
        for j in range(1,i+1): B[i][j]=B[i-1][j-1]+(q**j*B[i-1][j] if j<i else 0)
    s1=0
    for s in range(n+1):
        h=[1]+[0]*(n-s)
        for i in range(r+s+1):
            y=2+a*q**i+1/(a*q**i)
            for m in range(1,n-s+1): h[m]+=y*h[m-1]
        s1+=(-1/a)**s*q**(-(r*s+s*(s-1)//2))*B[r+s][r]*po(a*b*q**r,s)*po(a*c*q**r,s)*po(a*d*q**r,s)*po(q**(2*r+s),n-s)*h[n-s]
    return s1*(rho*rho/(1-q))**n
cnt=pol=0; roots=0; worst=9
for L in range(2,10):
  for k in range(1,L//2+1):
    if gcd(k,L)>1: continue
    q=cmath.exp(2j*math.pi*k/L)
    for r in range(0,L+1):
      for n in range(1,9):
        M=2*n+1; pts=[cmath.exp(2j*math.pi*(t+.13)/M) for t in range(M)]
        v=[Z(p,q,n,r) for p in pts]
        co=np.linalg.solve(np.array([[p**m for m in range(M)] for p in pts]),np.array(v))
        co=co[n:]
        if max(abs(co))<1e-6: continue
        cc=np.where(abs(co)<1e-7*max(abs(co)),0,co)
        rt=np.roots(cc[::-1]); pol+=1
        for z in rt:
            if abs(z)>1e-6: roots+=1; worst=min(worst,abs(z.imag)/abs(z)); cnt+=abs(z.imag)<1e-6*abs(z)
print('orders 2..9, r<=L, n<=8: %d nonzero polynomials, %d nonzero roots, real ones %d, smallest |Im z|/|z| = %.2f'%(pol,roots,cnt,worst))
