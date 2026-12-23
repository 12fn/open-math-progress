# own interval check of the four inequalities + where is the true constrained optimum of W
import json
from mpmath import iv,mp,mpf
from math import comb,exp
import numpy as np
from scipy.optimize import minimize
iv.dps=40
c=json.load(open('../checks-discounts/certificates/fixed_PD_large.json'))
def q(s): 
    a=(str(s).split('/')+['1'])[:2]; return iv.mpf(int(a[0]))/iv.mpf(int(a[1]))
def mk(d,nu,E,one,S):
    p=1-d;th=nu*nu
    g=[None]+[sum((comb(s,j)*d**j*p**(s-j) for j in range(3,s+1)),0*one)/s for s in range(1,S+1)]
    def W(al):
        L=0*one;x=one
        for u in range(2,S+1):
            L=L+al.get(u,0)*(u-1)/2*one; x=x-d*p**(u-2)*E(-th*L)
        x=x-p**(S-1)*E(-th*L)   # all u>S, sizes <=S
        return sum((a*g[s] for s,a in al.items()),0*one)+d*d/th*x
    def dW(al):
        L=0*one;e=[0,0]
        for u in range(2,S+1):
            L=L+al.get(u,0)*(u-1)/2*one; e.append(d*p**(u-2)*E(-th*L))
        t=p**(S-1)*E(-th*L);T=[0]*(S+1)
        for u in range(S,1,-1): t=t+e[u];T[u]=t
        return [None,0*one]+[g[s]+d*d*(s-1)/2*T[s] for s in range(2,S+1)]
    return W,dW
def errs(d,nu,ref,M):
    p=1-d;th=nu*nu;r=1/iv.sqrt(iv.mpf(M));f=nu*r
    eU=d/nu*r+d*d/th*p*f/(d-f)+d*d*th/M*(3/(2*d**3)-1/d**2)
    L4=sum(a*(s-1)/2 for s,a in ref.items())
    eL=2*d*d*f*L4+nu**3*r*(ref.get(3,iv.mpf(0))/3+ref.get(4,iv.mpf(0)))*(iv.mpf(1)/2+iv.mpf(9)/M)+iv.mpf(3)/M
    return eU,eL
S=80;d=q(c['PD'])
for M in (c['M0'],):
  for cl in c['claims']:
    pt=c['points'][cl['point']];nu=q(pt['nu']);W,dW=mk(d,nu,iv.exp,iv.mpf(1),S)
    ref={int(k):q(x) for k,x in pt['ref'].items()};a={int(k):q(x) for k,x in cl['at'].items()}
    assert abs(float(mp.mpf(sum(a.values()).mid))-1)<1e-30 and abs(float(mp.mpf(sum(ref.values()).mid))-1)<1e-30
    eU,eL=errs(d,nu,ref,M);G=dW(a);lam=q(cl['lam']);t=q(c['t1'] if cl['T']=='T1' else c['t3']);k0=1 if cl['T']=='T1' else 3
    sg=-1 if cl['wrong']=='<=' else 1
    br=[G[s]+sg*lam*iv.mpf(max(s-k0,0))/s for s in range(1,S+1)]+[lam+iv.mpf(1)/S]
    up=W(a)-sum(x*G[s] for s,x in a.items())+max(b.b for b in br)-sg*lam*t
    low=W(ref)-eU-eL
    # floating constrained optimum
    fn=float(mp.mpf(nu.mid));Wf,dWf=mk(.72,fn,exp,1.0,30)
    tau=np.array([max(s-k0,0)/s for s in range(1,31)]);tf=float(mp.mpf(t.mid))
    best=0
    for st in range(4):
        x0=np.random.default_rng(st).dirichlet(np.ones(30))
        r=minimize(lambda x:-Wf(dict(enumerate(x,1)))*100,x0,jac=lambda x:-100*np.array(dWf(dict(enumerate(x,1)))[1:]),bounds=[(0,1)]*30,constraints=[dict(type='eq',fun=lambda x:x.sum()-1),dict(type='ineq',fun=lambda x:sg*(x@tau-tf))],method='SLSQP',options=dict(maxiter=500,ftol=1e-13))
        best=max(best,-r.fun/100)
    print(cl['point'],cl['T'],cl['wrong'],'up',mp.nstr(mp.mpf(up.b),12),'low',mp.nstr(mp.mpf(low.a),12),'ok' if up.b<low.a else 'FAIL','margin %.3e'%float(low.a-up.b),'eU %.3e eL %.3e'%(float(mp.mpf(eU.mid)),float(mp.mpf(eL.mid))),'| constrained max of W',round(best,9))
