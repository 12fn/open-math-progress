"""Second program for the numbers of several_fares.py: V_n itself, scipy DOP853 in double precision, thresholds by root finding on the dense output.
Near the ray V_n - V_{n-1} - p_j is about 1e-4 or larger for n <= 60, so double precision is enough."""
import sys
if not __debug__: sys.exit("refusing to run under python -O")
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
want=[([1,1,1],[4,2,1],[(.689035,.690854,.691638),(.404632,.405558,.405674)]),([1,1,1],[10,9,1],[(.728194,.709933,.703651),(.374660,.388655,.393990)]),([1,2,.5],[3,2,1],[(.555049,.551508,.550519),(.308252,.308554,.308569)])]   # output of several_fares.py
N=60
for lam,p,W in want:
    def f(t,V):
        D=np.diff(np.concatenate(([0.],V))); return sum(l*np.maximum(q-D,0) for l,q in zip(lam,p))
    s=solve_ivp(f,(0,63),np.zeros(N),method='DOP853',rtol=1e-12,atol=1e-13,max_step=.02,dense_output=True)
    D=lambda n,t:(lambda V:V[n-1]-(V[n-2] if n>1 else 0))(s.sol(t))
    for j in (1,2):
        T=lambda n:brentq(lambda t:D(n,t)-p[j],1e-9,63,xtol=1e-11)
        w=[T(n)-T(n-1) for n in (21,41,60)]; print(lam,p,"fare",j+1,["%.6f"%z for z in w]); assert all(abs(a-b)<3e-6 for a,b in zip(w,W[j-1])),(w,W[j-1])
print("AGREES")
