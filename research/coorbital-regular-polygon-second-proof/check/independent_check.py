"""Second check of the constants and of the whole certificate, written from the formulas and not from verify.cpp.

It uses floating-point numbers without error bounds, so it is evidence and not a proof.
Usage: python3 independent_check.py [certificate file]     (needs NumPy)
"""
import sys
from pathlib import Path
import numpy as np
trapezoid=getattr(np,'trapezoid',None) or np.trapz    # NumPy 2 or 1
try:                                            # 30 digits for the sums L and S if mpmath is there
    from mpmath import mp, sin, pi
    mp.dps=30; show=lambda x: mp.nstr(x,8)
except ImportError:                             # otherwise ordinary double precision
    from math import sin, pi
    show=lambda x: '%.7f'%x
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/'paths.txt'
# --- part 1: constants for n >= 120, with separate quadrature and maximisation
def L(n): return sum(2/sin(pi*k/n)-sin(pi*k/n) for k in range(1,n))/4
def S(n): return sum(1/sin(pi*k/n) for k in range(1,n))/4
print('L(120)/120',show(L(120)/120),'L(119)/119',show(L(119)/119),'S(472)/472',show(S(472)/472),'S(473)/473',show(S(473)/473))  # the paper uses only L(120)
t=np.linspace(-np.pi,np.pi,40001); al=np.linspace(0,np.pi,2001)
for u,v in ((0,1),(1,1.2)):
    M=np.array([np.max(u*np.sin(t)**2+v*(a-t)*np.sin(t)) for a in al]); print('mean of M',(u,v),trapezoid(M,al)/np.pi)
# --- part 2: certificate for 9 <= n <= 119, double precision with 4th-derivative bound, dense margin
h=lambda t:np.cos(t/2)/(4*np.sin(t/2)**2)-np.sin(t)
hp=lambda t:-(2-np.sin(t/2)**2)/(8*np.sin(t/2)**3)-np.cos(t)
def terms(n,k):
    # returns coefficient list of (weight, vector of coordinates) meaning weight*h(c.m), m=(0,m1..m_{n-1})
    T=[]
    def add(w,*cs):
        c=np.zeros(n); 
        for i,x in cs:c[i]+=x
        T.append((w,c))
    add(2,(k,1))
    for i in range(1,k):
        j=k-2*i; add(2,(k,.5),(abs(j),.5*np.sign(j)))
    r=n-k-1
    for i in range(1,r+1):                      # exterior list w_i, i odd: E_j, i even: E_2j - E_j
        j=(i+1)//2
        w=[(k+j,1),(k,-1)] if i%2 else [(k+2*j,1),(k+j,-1)]
        add(1,(k,1),*w); add(-1,*w)
    return np.array([a for a,_ in T],float),np.array([c for _,c in T])
data=path.read_text().split(); p=0; worst=9e9; seg=0; low=9e9
for n in range(9,120):
    assert int(data[p])==n; rows=int(data[p+1]); p+=2
    m=[2*np.pi*np.arange(n)/n]
    for _ in range(rows): m.append(np.array([0.]+[int(x)/2**50 for x in data[p:p+n-1]])); p+=n-1
    m=np.array(m); assert (np.diff(m,axis=1)>0).all() and m.max()<2*np.pi
    for v in m[1:]:
        for k in range(1,n):                    # condition (8)
            E=v[k:]-v[k]; r=n-k-1
            s=0
            for j in range(1,(r+1)//2+1):
                s+=E[2*j-1]-E[2*j-2]; low=min(low,s-E[j]); assert s-E[j]>=0,(n,k,j)
    for k in range(1,n):
        w,c=terms(n,k); X=m@c.T
        assert X.min()>0 and X.max()<2*np.pi
        f=h(X)@w
        assert abs(f[0])<1e-9 and (f[1:]>1e-3).all(),(n,k,f.min())
        D=np.diff(X,axis=0); d0=(hp(X[:-1])*D)@w; d1=(hp(X[1:])*D)@w
        s=np.minimum(np.sin(X[:-1]/2),np.sin(X[1:]/2))
        B=(3*np.abs(D)**4/s**6)@np.abs(w)
        mar=np.minimum(3*f[:-1]+d0,3*f[1:]-d1)-B/96; worst=min(worst,mar.min(),f[1:].min()); seg+=len(mar)
        assert (mar>1e-3).all(),(n,k)
        # tail to zero
        v=m[-1]; assert v.max()<1; J0=(X[-1]**-2.)@w; assert J0>4*k+2*n*v[k]+1e-6,(n,k)
        # dense sampling of the whole path as a sanity test of the interpolation bound
        if n<=30:
            for a,b in zip(X[:-1],X[1:]):
                q=(h(a+(b-a)*np.linspace(.01,1,25)[:,None])@w); assert (q>0).all()
assert p==len(data)
print('certificate ok, segments',seg,'worst margin',worst,'least slack in (8)',low)
