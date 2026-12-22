"""calibration against numbers printed in Shi: kappa=-10 rational, Stokes line 3.67, caustic 5.93"""
from named_lenses import *
L=Lens([quad(1,mpf(1))],-10)
for b in ('3','3.66','3.68','4','5.92','5.94','7'):
    n,E,S=count(L,b); print(b,'effective',n,'real images',sum(abs(im(s))<1e-30 for s in S))
