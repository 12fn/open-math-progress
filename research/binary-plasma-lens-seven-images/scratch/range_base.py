import numpy as np
from numpy.polynomial import Polynomial as P
def roots(A,w,b,c):
 j=1-1/A
 v=P([0,1])
 r=v+2*w
 a=(v-1)*r*r+4*j*(v+w)**2-(b*b+c*c)*v**2
 m=4*j*v*(c*c*v*v+r*r+w*w*r)
 y=r*r+c*c*v**2
 p=m*m-(4*j+v)*m*a*r+4*j*y*a*a
 return p.coef[:8], np.roots(p.coef[:8][::-1])
