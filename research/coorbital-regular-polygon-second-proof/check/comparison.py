"""Floating-point version of the comparison function: F(m)[k-1] = J_k(m)/2. Used only by make_paths.py and random_tests.py."""
import numpy as np
from math import pi
def h(s): return np.cos(s/2)/(4*np.sin(s/2)**2)-np.sin(s)
def F(m):
 n=len(m)
 y=[]
 for k,d in enumerate(m[1:],1):
  l=np.arange(1,k)
  j=np.arange(1,(n-k+1)//2)
  b=m[k+j]; c=m[k+2*j]-b+d
  g=lambda t:h(t)-h(t-d)
  y.append(h(d)+h((d+np.sign(k-2*l)*m[abs(k-2*l)])/2).sum()+.5*(g(b)+g(c)).sum()+(.5*g(m[(n+k)//2]) if (n-k)%2==0 else 0))
 return np.array(y)
def jac(m): return np.array([F(m-v*1j*1e-12).imag/1e-12 for v in np.eye(len(m))[1:]]).T
if __name__=='__main__':
 for n in [9,10,11,12,13,14,15,20,30]:
  a=np.arange(n)*2*pi/n
  J=jac(a)
  print(n,min(np.linalg.eigvals(J).real),np.max(J-np.diag(J.diagonal())),(J@np.sin(a[1:]/2)).round(2)[:10])
