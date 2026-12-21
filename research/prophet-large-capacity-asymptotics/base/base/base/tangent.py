"""Second, standalone rational enclosure by strong concavity. No root boxes.
Also checks the coarse estimates using one-sided substitutions.
"""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
import sys
import json

def verify(condition, label):
    if not condition:
        raise ArithmeticError(label)

@lru_cache(None)
def exp_bounds(x):
    # Positive sum for exp(x). From term 51 onward ratios are below 1/2.
    verify(0<=x<=3, 'domain')
    x = F(x)
    s = sum(x**i / factorial(i) for i in range(51))
    return 1/(s+2*x**51/factorial(51)), 1/s

def P(x):
    return (x*x+4*x+6)*F(1,2)

def R(x):
    return x*x+3*x+4

a,b = F('1.54'), F('2.4')
p,q = F('1.459'), F('1.46')
def auxiliary():
    L,U = F('2.496'),F('2.497')
    verify(exp_bounds(2)[0]*R(2)>q and exp_bounds(3)[1]*R(3)<p, 'range')
    verify(exp_bounds(L)[0]*R(L)>q>exp_bounds(U)[1]*R(U), 'root')
    z = exp_bounds(a)[0]
    verify(exp_bounds(L)[1]*(q-exp_bounds(U)[0]*P(U)) < F('.045') < z*z, 'gain')
    verify(z*(2*p-exp_bounds(a)[1]*R(a))>F('.045'), 'sign')
    t = exp_bounds(b)[1]
    verify(p*p+6*p*t+t*t<8*(3*p-4), 'tail')
    for x,y,s,r,h in [(a,F('.7'),F('.1207'),F('1.650'),F('1.3038')),
                      (b,F(0),F('.4247'),F('2.297'),F(1))]:
        u,v = exp_bounds(x)
        C = P(x)-x
        lo = 3*p-4-2*p*v+u**2*C
        hi = 3*p-4-2*p*u+v**2*C
        minus_deriv = 2*p-v*(5+x+x*x)
        verify(minus_deriv>0 and minus_deriv**2>2*hi*(4-x+x*x), 'concavity')
        S,H = s+F('.0001'),h+F('.0001')
        verify(0<s*s<lo<=hi<S*S and r*r<C-3 and h*h<=1+y<H*H, 'squares')
        verify(2*u*r-S/2>F('.2'), 'curvature')
        j,k = exp_bounds(y)
        low = u*(1/k+j*(C+2*y+y*y/2))+2*s*h
        minus = C-2+y+y*y/2
        slope_lo = u/k-v*k*minus+s/H
        slope_hi = v/j-u*j*minus+S/h
        verify(low-F(5,2)*max(slope_lo**2,slope_hi**2)>F('1.52'), 'minimum')
    for w,mult in [(a,2),(F(3),1)]:
        u = exp_bounds(w)[0]
        verify(u*(u*(5+4*w+2*w*w)-mult*q)>F('.01'), 'strong concavity')

def eval_bounds(t,k,c):
    # Value lower/upper and derivative lower/upper for exp(-t)*(k*c-D(t)).
    l,h = exp_bounds(t)
    return (k*c*l-P(t)*h*h, k*c*h-P(t)*l*l,
            R(t)*l*l-k*c*h, R(t)*h*h-k*c*l)

def certify(x,l):
    verify(0<=x<=a and 2<=l<=3, 'point')
    high = 1/F('.68523537308737325534163')
    low = 1/F('.68523537308737325534164')
    verify(p<low<high<q, 'ratio')
    _,B,u,v = eval_bounds(l,1,high)
    B += 50*max(u*u,v*v)
    _,A,u,v = eval_bounds(x,2,high)
    verify(4-3*high+A+x*B+50*max((u+B)**2,(v+B)**2)<0, 'upper tangent')
    verify(4-3*low+eval_bounds(x,2,low)[0]+x*eval_bounds(l,1,low)[0]>0, 'lower point')
    print('Second check passed by quadratic upper bounds and a single test point')

if __name__ == '__main__':
    auxiliary()
    with open(sys.argv[1] if len(sys.argv)>1 else 'point.json') as f:
        certify(*map(F,json.load(f)))
