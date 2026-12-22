import numpy as np
from brute import ar1; from hunt import Ls
for k in (3,4,5,6,7,8):
    print(k,{r:(np.flatnonzero(Ls(ar1(k,r))<Ls(ar1(k,r)).min()*(1+1e-10))+1).tolist() for r in(-.05,-.2,-.4,-.6,-.8,-.95)})
