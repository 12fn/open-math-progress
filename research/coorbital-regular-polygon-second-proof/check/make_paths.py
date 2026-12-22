"""Print candidate paths (needs NumPy). Nothing here is trusted: verify.cpp checks the result."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
from math import pi
import numpy as np
from comparison import F, jac

def small(n):
    m=np.arange(n)*(2*pi/n)
    s=np.sin(m[1:]/2)
    p=0
    # Continue F(m) = p s, fixing m[-1].
    for L in np.r_[m[-1]-np.arange(1,21)*.01,np.linspace(m[-1]-.20,.75,66)[1:]]:
        for _ in range(12):
            A=np.vstack([np.column_stack([jac(m),s]),np.eye(n)[-2]])
            b=np.linalg.solve(A,np.r_[F(m)-p*s,L-m[-1]])
            m[1:]+=b[:-1]
            p+=b[-1]
            if np.linalg.norm(b)<1e-10: break
        yield m.copy()

def large(n):
    a=np.arange(n)*(2*pi/n)
    for t in np.r_[np.arange(1,41)/20,np.geomspace(2,8,17)[1:]]:
        b=.08*min(t/.6,1)
        m=a/(1+t*(1-b))
        for _ in range(15):
            m-=(m+2*t*np.sin(m/2)*(1-b*np.cos(m/2))-a)/(1+t*(np.cos(m/2)-b*np.cos(m)))
        yield m

if __name__=='__main__':
    for n in range(9,120):
        path=list(small(n) if n<14 else large(n))
        print(n,len(path))
        for m in path:
            print(*(round(x*2**50) for x in m[1:]))
