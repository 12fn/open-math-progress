"""The seven ratios of Table 1 of the source, recomputed. "as stated": no births below maturity. "half": immature fish have half the adult
fecundity. "printed": the smooth formula printed in the source for its numerics. "trunc": births = n(0)-n(A), the balance of the source.
Why does the paper's Table 1 differ by about 1.4% from the model as stated? Best single size, plaice, plain grids (float)."""
import sys
if not __debug__: sys.exit("refuses to run under python -O")
import numpy as np
from scipy.optimize import minimize_scalar
k,m,xb,h,A=5/6,.266,.01,.25,3.6; r0=124.2; paper=[.662,1,1.219,1.315,1.333,1.338,1.339]; Fs=[.5,1,2,5,10,20,30]
a=np.linspace(0,A,14401); da=a[1]
def simp(y): return da/3*(y[0]+y[-1]+4*y[1:-1:2].sum()+2*y[2:-1:2].sum())
def Y(f,F,variant,ret=False):
    x=f-(f-xb)*np.exp(-k*a); b=x**3*((x>=m)+(.5*(x<m) if 'half' in variant else 0)) if variant[:7]!='printed' else x**3*.5*(1+1/(1+np.exp(np.clip(-1000*(x-m),-700,700))))   # l_max = 100 cm, steepness 10 per cm
    am=np.log((f-xb)/(f-m))/k
    def S(c): return np.exp(-a-F*np.maximum(a-c,0))
    def g(c):
        s=S(c); e=simp(s*b*r0*f)-1
        return e+(s[-1] if 'trunc' in variant else 0)
    if g(0)>0 or g(A)<0: return 0
    l,u=0,A
    for _ in range(45):
        c=(l+u)/2
        if g(c)<0:l=c
        else:u=c
    s=S(c); w=np.clip((a-c)/da+.5,0,1)
    y=(1-h*f/(1-f))/f*F*simp(s*x**3*w)/simp(s*x*x)
    return (y,f-(f-xb)*np.exp(-k*c)) if ret else y
limit={'':(.015,.021),'trunc':(.015,.021),'half':(0,.0025),'half trunc':(0,.0025),'printed':(0,.0025),'printed trunc':(0,.0025)}
for v in limit:
    t=[]
    for F in Fs:
        g=np.linspace(.4,.799,60); vals=[Y(f,F,v) for f in g]; i=int(np.argmax(vals))
        o=minimize_scalar(lambda f:-Y(f,F,v),bounds=(g[max(i-1,0)],g[min(i+1,59)]),method='bounded',options=dict(xatol=1e-6)); t.append(-o.fun)
    t=np.array(t)/t[1]; print("%-13s"%(v or 'as stated'),np.round(t,3),"max diff from paper %.3f"%np.max(abs(t-paper)))
    d=np.max(abs(t-paper)); assert limit[v][0]<=d<=limit[v][1],(v,d)
