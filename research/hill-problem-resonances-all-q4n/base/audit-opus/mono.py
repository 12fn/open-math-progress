import numpy as np
from ks import *
from scipy.optimize import brentq
for h in [0.4253432181042, 0.4253432181043, 0.4253432181044]:
    g,se,triv,rest,half=indices(h)
    print(h, g, se, np.round(triv,8), half)
def sig(h):
    g,se,triv,rest,half=indices(h)
    hs=[x for x in half if abs(x-0.7071)<0.01]
    return hs[0]-1/np.sqrt(2)
hs=brentq(sig,0.42533,0.42536,xtol=1e-15)
print("h* =",repr(hs),"Gamma* =",repr(2/hs-hs*hs))
# slope d sigma / d Gamma via finite difference in h
d=1e-6
s1=sig(hs+d); s0=sig(hs-d)
g1=2/(hs+d)-(hs+d)**2; g0=2/(hs-d)-(hs-d)**2
print("dsigma/dGamma ~", (s1-s0)/(g1-g0))
g,se,triv,rest,half=indices(hs)
print("other index", half, "s-halfperiod", se)
