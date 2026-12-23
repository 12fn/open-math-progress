"""Floating-point (DOP853) look at the equal-ratio examples. Not a proof; the proof is the interval programs."""
import sys, numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize, minimize_scalar
EX={'E1':dict(r=(.346,.032),g=(.00001,.00003),al=(3.9,.036),T=51,p=(1,1)),
    'E2':dict(r=(.14,.345),g=(.00005,.011),al=(.27,.99),T=31,p=(0,1)),
    'E3':dict(r=(1,.08),g=(.00001,.00003),al=(3.9,.066),T=20,p=(1,1))}
L=.02
def e(D1,D2,q,both=False):
    r,g,al=q['r'],q['g'],q['al']; be=(al[0]/3,al[1]/3)
    x=np.log([g[1]/(g[0]+g[1]),g[0]/(g[0]+g[1])])
    def rhs(t,x,a):
        n=np.exp(x); S=1-n.sum()
        return [r[0]*S-g[0]-al[0]*a-2*be[0]*a*a*t+g[1]*n[1]/n[0], r[1]*S-g[1]-al[1]*a-2*be[1]*a*a*t+g[0]*n[0]/n[1]]
    for a,len_ in((D1/L,L),(0,1-L),(D2/L,L),(0,q['T']-1-L)):
        x=solve_ivp(rhs,(0,len_),x,args=(a,),method='DOP853',rtol=1e-11,atol=1e-12).y[:,-1]
    n=np.exp(x); return n if both else float(np.dot(q['p'],n))
if __name__=='__main__':
    for k in sys.argv[1:] or EX:
        q=EX[k]; f=lambda z:e(z[0],z[1],q) if min(z)>=0 else 9.
        G=[(e(i/8,j/8,q),i/8,j/8) for i in range(1,24) for j in range(1,24-i)]
        s=min(G); m=minimize(f,s[1:],method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-14,initial_simplex=[s[1:],(s[1]+.03,s[2]),(s[1],s[2]+.03)]))
        ed=[]
        for nm,h in(('D1=0',lambda u:e(0,u,q)),('D2=0',lambda u:e(u,0,q)),('sum=3',lambda u:e(u,3-u,q))):
            v=[(h(u),u) for u in np.linspace(0,3,49)]; b=min(v)
            o=minimize_scalar(h,bounds=(max(0,b[1]-.0625),min(3,b[1]+.0625)),method='bounded',options=dict(xatol=1e-8)); ed.append((nm,min(o.fun,b[0]),o.x))
        print(k,q,'\n  interior min',m.x,m.fun,'\n  edges',ed,'\n  zero',f((0,0)),'gap',min(x[1] for x in ed)/m.fun-1)
