"""Numeric tests, by quadrature from the definitions, of Lemma 3/4 multipliers, Theorem 3 (random rules), Theorem 4 (monotone f D(f)), Theorem 5 and the K=M closed form.
usage: check_thm.py [cases for Theorem 4, cases for Theorems 3 and 5]"""
import sys
if not __debug__: sys.exit("refuses to run under python -O")
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
import importlib.util,os
sp=importlib.util.spec_from_file_location('l',os.path.join(os.path.dirname(os.path.abspath(__file__)),'check_lp.py')); L=importlib.util.module_from_spec(sp); sp.loader.exec_module(L)
rng=np.random.default_rng(3); N4,N35=map(int,sys.argv[1:3]) if len(sys.argv)==3 else (150,400)
def D(k,m,xb,r,f):
    x=lambda a:f-(f-xb)*np.exp(-k*a); am=np.log((f-xb)/(f-m))/k; g=lambda b:quad(lambda a:np.exp(-a)*x(a)**3,am,b,epsabs=1e-13,epsrel=1e-12)[0]
    if r*f*g(am+45)<=1.0001: return None
    ai=brentq(lambda b:r*f*g(b)-1,am,am+45,xtol=1e-12); return quad(lambda a:(x(a)-m)*x(a)**2*np.exp(-a),0,ai,points=[min(am,ai)],epsabs=1e-13,epsrel=1e-12)[0]
c={-1:0,0:0,1:0}
for t in range(N4): # Theorem 4
    s=t%3-1; k=[rng.uniform(.25,.95),1.,rng.uniform(1.05,4)][t%3]; m=rng.uniform(.1,.8); r=np.exp(rng.uniform(1,9)); fs=np.sort(rng.uniform(m+.01,1,2)); v=[D(k,m,0.,r,f) for f in fs]
    if None in v or fs[1]-fs[0]<.02: continue
    d=fs[1]*v[1]-fs[0]*v[0]; c[s]+=1
    assert (d<1e-10 if s<0 else d>-1e-10 if s>0 else abs(d)<1e-9),(k,m,r,fs,v)
    if s==0: assert (v[0]>=0)==(r*m**4<=324/175) or abs(v[0])<1e-9
print("Theorem 4 cases K<M, K=M, K>M:",c); assert min(c.values())>0
n1=0;n2=0;n3=0;tr=0
while tr<N35: # Theorems 3 and 5 against the exact condition (Theorem 2)
    k=np.exp(rng.uniform(-1.2,1.1)); phi=np.exp(rng.uniform(-.5,3)); m=rng.uniform(.1,.85); xb=rng.choice([0,.01,.05]); f=rng.uniform(m+.02,.99) if m<.95 else 0; r=np.exp(rng.uniform(1.5,9))
    a=np.linspace(0,30,60001); x=f-(f-xb)*np.exp(-k*a); am=np.log((f-xb)/(f-m))/k; g=x**3*(x>=m); T=lambda y:np.trapezoid(y,a)
    if not(r*f*T(np.exp(-(1+phi)*a)*g)<.98 and r*f*T(np.exp(-a)*g)>1.02): continue
    tr+=1; d=D(k,m,xb,r,f); q,mg,lc=L.single(k,phi,m,xb,r*f,f); suff=d is not None and d>=xb**3/(1+3*k)+1e-7
    if suff: n1+=1; assert mg<1e-6,(k,phi,m,xb,r,f,d,mg)
    jf=lambda p:quad(lambda t:np.exp(-t)*(f-(f-xb)*np.exp(-k*t))**p,0,am,epsabs=1e-13)[0]; B=1/(r*f); xx=(jf(3)+B)/(jf(2)+B/f)
    if r*f**4*np.exp(-am)<=1+phi and xx<m:
        ax=np.log((f-xb)/(f-max(xx,xb)))/k; lhs=quad(lambda t:(f-(f-xb)*np.exp(-k*t)-xx)*(f-(f-xb)*np.exp(-k*t))**2*np.exp(-t),ax,am,epsabs=1e-13)[0]
        if lhs>xx*B*(1/m-1/f)+1e-7: n2+=1; assert mg>-1e-6,(k,phi,m,xb,r,f,mg)
    n3+=mg>0
print("random cases",tr,": single fails (exact)",n3,"; Theorem 3 applies",n1,"; Theorem 5 applies",n2); assert n1>0 and n2>0 and n3>0
