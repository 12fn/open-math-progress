"""Numerical: map l1 sign on Table 1 Hopf surface for q in [40,3000]"""
import warnings; warnings.filterwarnings('ignore')
from n1_scan import *
def rel(kr,x):
    L,om,w=l1(kr,x); A=jac(kr,x); w,V=np.linalg.eig(A); i=np.argmin(abs(w.real)+1e9*(w.imag<=0)); v=V[:,i]
    return L*(x[4]/abs(v[3]))**2,om
print('rows q; cols k ; entries (f, rel l1 of x5)')
for q in (30,50,58,60,70,80,100,150,200,300,500,1000,3000):
    row=[]
    for k in (.3,1,3,10,30,100,300,1000,3000,1e4,1e6):
        lf=np.linspace(-3,1,80); v=[crit(T1,steady(T1,q,k,10**a)) for a in lf]; e=[]
        for a,b,c,d in zip(lf,lf[1:],v,v[1:]):
            if c*d<0:
                r=brentq(lambda a:crit(T1,steady(T1,q,k,10**a)),a,b,xtol=1e-14); x=steady(T1,q,k,10**r)
                e.append('%.4f:%+.1e'%(10**r,rel(T1,x)[0]))
        row.append(' '.join(e) or '-')
    print(q,' | '.join(row))
