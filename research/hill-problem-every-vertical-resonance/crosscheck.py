"""Floating-point checks only. Direct physical KS lifts vs. quartic expansion."""
from math import sqrt
from cmath import phase
from events import *
def start(e,X):
 B,Y=complex(*X[:2]),complex(*X[2:])
 L=(B.conjugate()*Y).imag
 # scaled KS energy, solve for positive a at P by Newton
 a=1.
 for _ in range(9):
  v=-1j*L/a
  x=2*a*B.real;r=a*a+abs(B)**2
  err=abs(v)**2+abs(Y)**2-1+(1-e*e)*r+e*e*r*(r*r-3*x*x)-4*e*r*L
  da=2*a*(1-e*e+3*e*e*(r*r-x*x)-4*e*L)-2*abs(v)**2/a-6*e*e*r*x*x/a
  a-=err/da
 assert abs(err)<1e-13
 return a,B,-1j*L/a,Y

def passage(e,X,step=1/1000):
 a,b,v,c=start(e,X)
 def rate(a,b,v,c):
  r=abs(a)**2+abs(b)**2;x=2*(a.conjugate()*b).real
  ell=(b.conjugate()*c-a.conjugate()*v).imag
  k=1-e*e+3*e*e*(r*r-x*x)-2*e*ell
  return v,c-2j*e*r*b,-k*a+6*e*e*r*x*b,-k*b+6*e*e*r*x*a-2j*e*r*c
 def move(dt):
  f=rate(a,b,v,c)
  def evaluate(u,h):
   return rate(a+h*u[0],b+h*u[1],v+h*u[2],c+h*u[3])
  g=evaluate(f,dt/2);h=evaluate(g,dt/2);j=evaluate(h,dt)
  return tuple(x+(w+2*y+2*z+t)*(dt/6) for x,w,y,z,t in zip((a,b,v,c),f,g,h,j))
 for _ in range(2400):
  a,b,v,c=move(step)
  if v.real<-.8 and (a*v.conjugate()).real>=0:break
 else:raise ValueError
 for _ in range(4):
  t=-(a*v.conjugate()).real/(abs(v)**2+(a.conjugate()*rate(a,b,v,c)[2]).real)
  a,b,v,c=move(t)
 g=-v.conjugate()/abs(v)
 assert abs((g*a).real)<1e-12 and abs((a.conjugate()*v+b.conjugate()*c).imag)<1e-12
 return ((b*g).real,(b*g).imag,(c*g).real,(c*g).imag)

def testflow(i,x):
 e,F,M,Mp,W=evaluate(i,box(x))
 # different inputs, including the shear used to condition the upper heights
 worst=0.
 for raw in ([1,2,3,-1],[1,-3,0,2],[1,0,0,0],[0,-1,1,1],[0,0,-1,0],[2,1,-2,2]):
  a=[box(Q(t,3)) for t in raw]
  f=mv(F,a)
  u=grad(W,a)
  c=mv(F,[u[2],u[3],-u[0],-u[1]])
  xx=[v.mid() for v in a]
  if i==5:xx[2]-=xx[1];xx[3]-=xx[0]
  def cub(s):
   y=passage(e.mid(),[v*s for v in xx])
   return [(t/s-r.mid())/s**2 for t,r in zip(y,f)]
  b=cub(.005);d=cub(.0025);l=cub(.00125)
  scale=1+max(abs(z.mid()) for z in c)
  dif=max(abs((16*k-5*j+h/4)/11.25-v.mid()) for k,j,h,v in zip(l,d,b,c))
  worst=max(worst,dif/scale)
 print('KS test slab',i,'e',e.mid(),'largest normalized discrepancy',worst,flush=True)
 assert worst<0.00005
if __name__=='__main__':
 import sys
 for i in list(map(int,sys.argv[1:])) or range(6):testflow(i,Q(2,5))
