"""Theorem 8 made concrete: general w, intake c>0, fixed cap; an LP (no switching functions) finds an optimal rule with many switches."""
import sys
if not __debug__: sys.exit("refuses to run under python -O")
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack
phi=3.; om=20.; a0=(2*np.pi*3+np.pi/2)/om            # last upward zero of the sine, then its peak
s=lambda a:np.exp(-30*a)+.03*np.sin(om*a); ds=lambda a:-30*np.exp(-30*a)+.03*om*np.cos(om*a)
s0=s(a0); w0=np.exp(2*a0); w=lambda a:np.where(a<a0,np.exp(2*a),w0*np.exp(a-a0))
sig=s0/w0; cc=.05*sig*phi                             # c/w after a0; sigma'=phi sigma-cc
A=a0+np.log((1-cc/phi)/(sig-cc/phi))/phi
c=lambda a:np.where(a<a0,(1+phi*(s(a)>0))*s(a)+np.exp(2*a)-ds(a),cc*w(a))
g=np.linspace(0,A,200001); assert c(g).min()>0; print("least intake %.3g, age limit %.4f"%(c(g).min(),A))
n=6000; a=np.linspace(0,A,n+1); d=a[1]; mid=(a[1:]+a[:-1])/2; L,U=np.exp(-d/2),np.exp(d/2); N=n+1; Y=np.zeros(N);E=np.zeros(N); W=w(mid);C=c(mid)*d/2
Y[:-1]+=L*W;Y[1:]-=U*W;E[:-1]+=L*C;E[1:]+=U*C; i=np.arange(n);o=np.ones(n)
M1=coo_matrix((np.r_[o,-o*np.exp(-d)],(np.r_[i,i],np.r_[i+1,i])),(n,N)); M2=coo_matrix((np.r_[-o,o*np.exp(-(1+phi)*d)],(np.r_[i,i],np.r_[i+1,i])),(n,N))
z=linprog(-Y,A_ub=vstack([M1,M2]).tocsr(),b_ub=np.zeros(2*n),A_eq=E[None,:],b_eq=[1],method='highs'); assert z.status==0
S=z.x; F=-np.log(S[1:]/S[:-1])/d-1; on=F>phi/2; ch=np.flatnonzero(np.diff(on.astype(int)))
zs=g[:-1][(s(g[:-1])>0)!=(s(g[1:])>0)]; zs=zs[zs<a0]
print("best yield per food %.5f (theory 1); switches found by the LP at"%-z.fun,np.round(a[ch+1],3)); print("zeros of s:",np.round(zs,3))
assert len(ch)==len(zs)>=6 and np.allclose(a[ch+1],zs,atol=.01) and abs(-z.fun-1)<5e-3
