"""Evaluate the formulas exactly as printed in the replacement README.md."""
from mpmath import *
mp.dps=25
Q=mpf('297.39119482385024824');P=mpf('1.02195325595');V=mpf('113.64261121887');B=mpf('2.09');D=mpf('.208')*B;c=sin(pi/8)
S=lambda x:mpf('1.239')-mpf('.716')*x*x
bp=lambda x:mpf('.7')*Q*S(x)-203+B
bm=lambda x:203-B-mpf('.4')*Q*S(x)
a=lambda x:D*(1-x*x)
d=lambda x:cbrt(a(x)/(1/bp(x)+1/bm(x)))
L=quad(lambda x:d(x)**2/a(x),[0,c])
print('L',L,'A+',L**2*d(0)**2/(2*a(0)*bp(0)),'A-',L**2*d(0)**2/(2*a(0)*bm(0)),'R',2*L*d(c)/P,'C',2*L*d(c)/P/(V*cos(pi/8)))
print('b+ range',bp(c),bp(0),'b- range',bm(0),bm(c))
