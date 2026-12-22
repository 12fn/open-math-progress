# S'' at stationary point: author's formula -(1/4D) int y^{-3/2}[k(t+y)-k(t)] dy vs central difference of S'.
# Corrects shape.py's crude tail for this integral: beyond the last node k=0, the trapezoid tail is a geometric series.
from mpmath import *
import shape
mp.dps=45
def H2(n,t,h=mpf('0.15')):
    a,g=shape.funcs(n); X0=t**a; S=shape.moments(n,t)[0]
    lo=log(min(t,t/X0))-150; hi=log((X0+110)**(1/a)); N=int((hi-lo)/h)+1
    k=lambda x:(lambda X:exp(X0-X)*(g(X)/2-S*a*X/x))(x**a)
    k0=k(t); tot=D=mpf(0)
    for i in range(N+1):
        y=exp(lo+i*h); tot+=(k(t+y)-k0)/sqrt(y); x=t+y; X=x**a; D+=y*sqrt(y)*a*X/x*exp(X0-X)
    r=exp(-h/2); tot+=-k0/sqrt(exp(lo+N*h))*r/(1-r)
    return -tot/(4*D)
for n in (mpf('.63'),mpf('.65'),mpf(1),mpf(3)):
    lo,hi=mpf('1e-12'),mpf(10)**7
    for _ in range(130):
        m=sqrt(lo*hi)
        if shape.moments(n,m)[1]>0: lo=m
        else: hi=m
    e=lo*mpf(10)**-10
    num=(shape.moments(n,lo+e)[1]-shape.moments(n,lo-e)[1])/(2*e)
    print('n',n,'R*',nstr(sqrt(lo),10),'formula',nstr(H2(n,lo),15),'difference',nstr(num,15))
