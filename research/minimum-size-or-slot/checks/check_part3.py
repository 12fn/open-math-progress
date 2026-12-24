"""Uncapped plaice by brute force: hand derivative of iv_checks part 3 against finite differences of a yield computed by quadrature; the last piece [.7999,.8]."""
import sys,os
if not __debug__: sys.exit("refuses to run under python -O")
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq,minimize_scalar
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import iv_checks as V
k,m,xb,r,h=5/6,.266,.01,108.858,.25
def Y(f):
    x=lambda a:f-(f-xb)*np.exp(-k*a); am=np.log((f-xb)/(f-m))/k; g=lambda b:quad(lambda a:np.exp(-a)*x(a)**3,am,b,epsabs=1e-14,epsrel=1e-13)[0]
    c=brentq(lambda b:r*f*g(b)-1,am,50,xtol=1e-14); return (1-h*f/(1-f))/f*np.exp(-c)*x(c)**3/quad(lambda a:np.exp(-a)*x(a)**2,0,c,epsabs=1e-14,epsrel=1e-13)[0],x(c)
cell,_=V.uncapped()
for f in (.5,.55,.6,.65,.7,.75,.79):
    e=1e-5; num=(np.log(Y(f+e)[0])-np.log(Y(f-e)[0]))/(2*e); d=cell(f,f)[0]; print(f,num,V.lo(d)); assert abs(num-V.lo(d))<1e-4*(1+abs(num))
o=minimize_scalar(lambda f:-Y(f)[0],bounds=(.6,.7),method='bounded',options=dict(xatol=1e-10)); print("best f %.7f Y %.7f size %.6f"%(o.x,-o.fun,Y(o.x)[1])); assert .6525759<=o.x<=.6538067 and .449633<=Y(o.x)[1]<=.449724
# last piece: q<=3kf+xb^3/E, E>=int_0^{am}e^{-a}x^2 (c>=am), f in [.7999,.8]
am=np.log((.8-xb)/(.8-m))/k; E=quad(lambda a:np.exp(-a)*(.7999-(.7999-xb)*np.exp(-k*a))**2,0,am)[0]; b=(1-h*.7999/(1-.7999))/.7999*(3*k*.8+xb**3/E); print("yield on [.7999,.8] at most %.3g"%b); assert b<.01
