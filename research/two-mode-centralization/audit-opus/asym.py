"""Theorem 2 check: sqrt2*C(hub tree) against N-1-sqrt(n1/n0) and the bound for H."""
import numpy as np
from math import sqrt,ceil
def hub(n0,n1):
    q=n0-1;g=ceil(sqrt(n1));k=(n1-1-g)//n0;m=n1-1-q*k
    M=np.ones((n0,n0))+np.diag([m]+[k]*q);deg=np.array([m+1]+[k+1]*q)
    w,V=np.linalg.eigh(M);x=np.abs(V[:,-1]);return (n0+n1)*x[0]-x.sum()-deg@x/sqrt(w[-1])   # = sqrt2*C
for n0 in (2,3,5):
    for e in (2,3,4,5,6):
        n1=10**e;N=n0+n1
        print(n0,n1,"upper bound minus hub tree:",round(N-1-sqrt(n1/n0)-hub(n0,n1),4)," hub tree minus H's upper bound:",round(hub(n0,n1)-(N-1-sqrt(n1)),3))
