"""Paper eq (2), g(tau) of eq (15), Lemmas 4.1/4.2 recomputed from scratch vs. the package's
r-form.  Also tests the paper's sentence "f'(tau) < 0"."""
import math, random
from scipy.optimize import brentq, minimize_scalar
def A1(g,t): E=math.exp(2*t/g);e=math.exp(t/g); return E*((t-1)*g**3-(3*t-2)*g**2+2*t*g)-2*e*g*g*(1-g)**2+2*g**4+(t-3)*g**3-t*g*g
def A2(g,t): return (g-1)*(math.exp(2*t/g)*(g-2)+g)
def A3(g,t): return g**3+(t-2)*g*g-t*g-math.exp(2*t/g)*(g**3-(t+2)*g*g+3*t*g-2*t)
def f(g,c,t): return math.exp(2*t/g)*(g*g-c)*(g-2)+2*math.exp(t/g)*g*(g-t*(g-1))-g*(g*g-c)
def renewal(g,c,t):      # my own renewal-reward computation, from the model
    d=(1-g)/g; p=lambda s,i: g+(i-g)*math.exp(-s/g)
    def seg(i):
        pi=p(t,i); W=t+pi/d
        R=g*t+(i-g)*g*(1-math.exp(-t/g))+pi/d
        # next channel was left bad W ago: E p(W;0), W = t + Exp(d) w.p. pi
        q=g-g*math.exp(-t/g)*((1-pi)+pi*d/(d+1/g))
        return W,R,q
    W0,R0,q0=seg(0);W1,R1,q1=seg(1)
    m=q0/(1-q1)
    return (R0+m*R1-c*(1+m))/(W0+m*W1)
def phi(g,r): return 2*g*g*r*(1-(1-g)*math.log(r))/(2-g+g*r*r)
def root(g,c): return brentq(lambda r:phi(g,r)-(g*g-c),1e-300,1-1e-15,xtol=1e-16)
def rho(g,r): return g+2*g*(1-g)*r/(2-g+g*r*r)
if __name__=="__main__":
    random.seed(1); e1=e2=e3=e4=0; viol=0
    for _ in range(3000):
        g=random.uniform(.03,.97); c=g*g*random.choice([random.random(),1e-3,.999]); r=root(g,c); t=-g*math.log(r)
        if t/g>12: continue
        a=(A1(g,t)-c*A2(g,t))/A3(g,t); b=renewal(g,c,t)
        e1=max(e1,abs(a-b)); e2=max(e2,abs(b-rho(g,r)))
        e3=max(e3,abs(f(g,c,t))*r*r)
        s=minimize_scalar(lambda x:-renewal(g,c,x),bounds=(1e-6,12*g+1),method='bounded',options=dict(xatol=1e-10))
        e4=max(e4,-s.fun-rho(g,r))
        h=1e-6; viol+= (f(g,c,h)-f(g,c,0))/h>0
    print("max |paper(15) - my renewal|",e1); print("max |renewal - rho(r)|",e2)
    print("max |r^2 * eq(2)|",e3); print("best timer minus rho",e4)
    print("cases with f'(0)>0 (paper says f'<0):",viol,"of 3000; exact f'(0)=2c(2-gamma)/gamma")
    g=.4;c=.08; print([round(f(g,c,x),5) for x in (0,.02,.05,.1,.2,.3,.5)])
