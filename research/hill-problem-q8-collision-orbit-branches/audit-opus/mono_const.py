import numpy as np
from scipy.integrate import solve_ivp
from ks import rhs, TOL
HSTAR = 0.42534321810435416
GSTAR = 2/HSTAR - HSTAR**2
def _T():
    y0 = np.array([np.sqrt(HSTAR),0,0,0,0,0,0,0.0,0.0])
    f = lambda s,Y: np.concatenate([rhs(s,Y[:8],GSTAR),[np.dot(Y[:4],Y[:4])]])
    ev = lambda s,Y: Y[4]; ev.direction=1
    sol = solve_ivp(f,(0,10),y0,events=ev,**TOL)
    return sol.y_events[0][0][8], sol.t_events[0][0]
TSTAR, SSTAR = _T()
