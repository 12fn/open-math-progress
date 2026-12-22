"""Referee code. Broad search for more sign changes than claimed, continuous (a,b,U) and real polygons."""
import numpy as np
from math import gcd,sin,pi
rng=np.random.default_rng(11)
def C(a,b,s,U):
    d=1-a
    return np.stack([a*b,0*a,4*a*d-b+2*a*U,2*s*(b*d-a)*U,d*(b-4*a*d)-(b-a)*U*U,2*s*d*(2*a-b)*U,(b-a)*U*U],-1)
def roots(c):
    M=np.zeros((len(c),6,6)); M[:,0,:]=-c[:,1:]/c[:,:1]; M[:,range(1,6),range(5)]=1
    return np.linalg.eigvals(M)
def count(a,b,s,U):
    r=roots(C(a,b,s,U)); near=(np.abs(r.imag)<1e-3*np.abs(r)); return ((np.abs(r.imag)<1e-10*(1+np.abs(r)))&(r.real>1+1e-9)).sum(1), (near&(r.real>1)).sum(1)
for s in (1,-1):
    h=np.zeros(8,int);hn=np.zeros(8,int)
    for _ in range(20):
        N=200000
        b=np.where(rng.random(N)<.4,1.,rng.uniform(.75,1,N)); a=b*np.where(rng.random(N)<.7,10**rng.uniform(-7,0,N),1-10**rng.uniform(-6,0,N)); a=np.clip(a,1e-9,.999999*1)
        U=10**rng.uniform(-6,8,N); c,cn=count(a,b,s,U)
        h+=np.bincount(c,minlength=8);hn+=np.bincount(cn,minlength=8)
    print('continuous eps',s,'#roots K>1 histogram',h,'near-real',hn)
for s in (1,-1):
    h=np.zeros(8,int); A=[];B=[];first=None
    for n in range(3,121):
        for v in range(1,n//2+1):
            if gcd(n,v)==1: A.append(sin(pi*v/n)**2);B.append(sin(pi*(n//2)/n)**2)
    A=np.array(A);B=np.array(B)
    for g in np.logspace(-3,2,400):
        c,_=count(A,B,s,(1-A)/g**2); h+=np.bincount(c,minlength=8)
    print('polygons n<=120 eps',s,h)
# smallest n with three ranges, v=1
for n in range(3,60):
    a=sin(pi/n)**2;b=sin(pi*(n//2)/n)**2; g=np.linspace(.02,5,20000); c,_=count(np.full_like(g,a),np.full_like(g,b),1,(1-a)/g**2)
    if c.max()>=4: print('first n (v=1) with three ranges on a g-grid',n,'g from',g[c>=4].min(),'to',g[c>=4].max()); break
