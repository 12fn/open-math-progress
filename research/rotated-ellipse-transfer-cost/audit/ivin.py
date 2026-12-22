import opt,numpy as np
from scipy.optimize import minimize
for n,d,t0,h0 in((1,5,1.7064,1.00089),(1,2,1.945,1.00251),(181,250,2.2154,1.00473),(119,131,2.6388,1.01265),(2271,2500,2.6388,1.01265)):
    s=minimize(lambda z:float(opt.cost((z[0],-z[0],z[1]),n/d,np.radians(1))),(t0,h0),method='Nelder-Mead',options=dict(xatol=1e-12,fatol=1e-15,initial_simplex=[(t0,h0),(t0+.02,h0),(t0,h0+.002)]))
    print(n,d,repr(float(s.x[0])),repr(float(s.x[1])))
