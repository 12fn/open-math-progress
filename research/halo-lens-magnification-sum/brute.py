"""Independent floating-point stress tests only. No interval claims."""
from math import cosh, gamma, pi, expm1, log1p, exp, fsum

def check(p,d,source,step):
    # Direct v quadrature for the projection and for its disk average.
    A=d*gamma(p)/pi**0.5
    grid=[cosh((i+0.5)*step) for i in range(round(48/step))]
    def disk(b):
        # 2 integral_0^1 u (1+b*u)^(-p) du
        if b<0.02:
            s=t=1.
            for i in range(1,12):
                t*= -b*(p+i-1)/i
                s+=2*t/(i+2)
            return s
        L=log1p(b)
        return 2*((L if p==2 else expm1((2-p)*L)/(2-p))
                  -expm1((1-p)*L)/(1-p))/(b*b)
    def K(r):return A*step*fsum(disk(r*t) for t in grid)
    def f(r):return r*(1-K(r))
    def df(r):
        return 1+K(r)-2*A*step*fsum((1+r*t)**(-p) for t in grid)
    def bis(fn,a,b):
        assert fn(a)<0<fn(b)
        for _ in range(52):
            z=(a+b)/2
            if fn(z)<0:a=z
            else:b=z
        return z
    radii=[exp(i/10) for i in range(-200,31)]
    signs=[df(r)>0 for r in radii]
    assert signs==sorted(signs)
    c=bis(df,radii[0],radii[-1])
    Y=-f(c)
    R=bis(f,c,20)
    def total(y):
        u=bis(lambda r:f(r)-y,R,20)
        v=bis(lambda r:f(r)+y,c,R)
        w=bis(lambda r:-f(r)-y,1e-13,c)
        gs=[df(r) for r in (u,v,w)]
        assert gs[0]>0 and gs[1]>0 and gs[2]<0
        for r,g in zip([u,v,w],gs):
            h=1e-5*r
            assert abs((f(r+h)-f(r-h))/(2*h)-g)<1e-7
        return fsum(r/g for r,g in zip((u,-v,-w),gs))/y
    print('p,d,step',p,d,step,'Y %.9f'%Y,'I(witness), I at 1e-5, 0.5, 0.999 Y',
          *['%.10f'%total(y) for y in [source,1e-5*Y,0.5*Y,0.999*Y]])
for case in [(2,5.9,.54),(2.5,4.5,.42),(3,3.1,.35),
             (2,4.55,.585),(2.5,3.55,.455),(3,2.45,.364)]:
    for step in [.25,.125]:check(*case,step)
