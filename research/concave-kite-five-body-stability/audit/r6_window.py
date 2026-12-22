import numpy as np, sys
from numpy import sqrt
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
def masses(a,b):
    c=a+b;h=(1+c*c)**1.5;g=(1+a*a)**1.5
    v=a*b*b*h*(g-8)/(4*g*(b**3-h));m=b*b*c*g*(h-8)/(4*h*(g-b**3));w=.25+v/h+m/g;d=(b*v-2*a)/(2+v+m);return v,m,w,d
def prim(a,b): return np.array([[-1,-a],[0,b],[1,-a],[0,0.]])
def field(q,a,b,N):
    v,m,w,d=masses(a,b)
    if not N:w,d=1,0
    e=q[:,None]-prim(a,b)[None];R=np.hypot(e[...,0],e[...,1]);k=np.array([1,v,1,m])/w/R**3
    G=q-[0,d]-(k[...,None]*e).sum(1);X=1+(k*(3*e[...,0]**2/R**2-1)).sum(1);Y=1+(k*(3*e[...,1]**2/R**2-1)).sum(1);U=3*(k*e[...,0]*e[...,1]/R**2).sum(1);return G,X,Y,U
def roots(a,b,N,L):
    g=np.linspace(-L,L,121)+1e-3;q=np.array([(x,y) for x in g[g>-.05] for y in g])
    for _ in range(60):
        G,X,Y,U=field(q,a,b,N);D=X*Y-U*U;dx=(Y*G[:,0]-U*G[:,1])/D;dy=(X*G[:,1]-U*G[:,0])/D
        s=np.minimum(1,.2/np.maximum(np.hypot(dx,dy),1e-300));q=q-np.c_[dx*s,dy*s]
    G,X,Y,U=field(q,a,b,N);ok=np.isfinite(G).all(1)&(np.hypot(G[:,0],G[:,1])<1e-9);r=[]
    for p,x,y,u in zip(q[ok],X[ok],Y[ok],U[ok]):
        if not any(np.hypot(*(p-z[0]))<1e-6 for z in r) and p[0]>-1e-7:
            B=4-x-y;C=x*y-u*u;r.append((p,B>0 and C>0 and B*B>4*C))
    return r
r0=1.01**.5
for N in(0,1):
    for bb in list(r0+np.array([.0005,.001,.0016145706,.003,.005,.01,.015,.0197,.0235,.03,.05,.1,.3,.6,.9])*(3**.5-.1-r0)):
        z=roots(.1,bb,N,8 if not N else 2.5);print('NP'[1-N],'beta=%.5f'%bb,'roots x>=0:',len(z),'stable:',[(round(p[0],3),round(p[1],3)) for p,s in z if s])
