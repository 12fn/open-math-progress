"""Search (floating point): r=0, N=2, m=1, unequal beta, windows of positive length: can a split win although (C) holds strictly?"""
import re,pathlib,numpy as np
from scipy.optimize import differential_evolution
src=(pathlib.Path(__file__).parent/'ref_tests.py').read_text()
ns={};exec(src.split('# 1. closed form')[0],ns);exec('import numpy as np\n'+src[src.index('def gap('):src.index('worst=1;c=0')],ns)
exec(src[src.index('def win('):src.index('for equal in')],ns);defect,rel=ns['defect'],ns['rel']
def un(z):
    al=np.exp(z[:2]);be=np.exp(z[2:4]);g=np.exp(z[4:6]);l=z[6];n0=np.array([1/(1+np.exp(z[7])),1/(1+np.exp(-z[7]))]);p=np.array([1/(1+np.exp(z[8])),1/(1+np.exp(-z[8]))]);return al,be,g,l,n0,p
def obj(z):
    al,be,g,l,n0,p=un(z)
    if max(al+be)>14: return 1.
    m=defect(al,be,1.,41).min();r,_=rel(al,be,1.,g,l,n0,p,60)   # cap 1 by scaling
    if not np.isfinite(r): return 1.
    return r+ (10*(1e-3-m) if m<1e-3 else 0)
def mid(z):                      # signed: value of the best split strictly inside
    al,be,g,l,n0,p=un(z)
    if max(al+be)>14: return 5.
    m=defect(al,be,1.,41).min()
    if m<1e-3: return 2+10*(1e-3-m)
    x=[];ns_=rel(al,be,1.,g,l,n0,p,60)
    from math import inf
    D=np.linspace(0,1,17);v=ns['win'](D,l,al,be,g,n0,60);M=ns['gap'](np.array(g),1-l);v=[M[0,0]*v[0]+M[0,1]*v[1],M[1,0]*v[0]+M[1,1]*v[1]]
    v=ns['win'](1-D,l,al,be,g,v,60);e=np.log(p[0]*v[0]+p[1]*v[1]);q=((e-min(e[0],e[-1]))[1:-1]/(D*(1-D))[1:-1]).min()
    return q if np.isfinite(q) else 5.
# rates are capped at 30: with 60 RK4 steps the sum of the rates times the step must stay below 2.78
B=[(-5,2.5)]*2+[(-6,2.5)]*2+[(-4,3.4)]*2+[(.02,.99)]+[(-9,9)]*2
for s in range(4):
    r=differential_evolution(mid,B,seed=s,maxiter=90,popsize=10,tol=1e-10,polish=False)
    print(s,'smallest scaled margin',r.fun,'at',un(r.x),'(C) margin',defect(*un(r.x)[:2],1.,201).min(),flush=True)
