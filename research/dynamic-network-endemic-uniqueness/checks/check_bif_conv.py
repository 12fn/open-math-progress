# Convergence of the followed slope to the formula of bifg.py at one set where a fixed step of 0.02 is too coarse for check_bif.py.
# Asserted: under halving of the step the ratios of the raw errors fall to 2 (first order), those of the extrapolated errors to 4 (second order).
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
import check_bif as C,bifg
from math import isfinite
from mpmath import mpf
from scipy.optimize import root
r,s,g,n=1.4495073414821982,1.641774978348936,5.797513850737173,3
bc=bifg.crit(mpf(r),mpf(s),mpf(g),n);_,h,_,(Y0,k0)=bifg.coef(mpf(r),mpf(s),bc,mpf(g),n);d=bc*mpf('1e-6')
dR=(bifg.coef(mpf(r),mpf(s),bc+d,mpf(g),n)[0]-bifg.coef(mpf(r),mpf(s),bc-d,mpf(g),n)[0])/(2*d);P=float(-h/dR/k0);bc=float(bc);F=(s+1)/(s+1+r);c=float(Y0/k0)
assert isfinite(P) and P>0
prev=None;raw=[];ext=[]
for e in[.02,.01,.005,.0025,.00125,.000625]:
    def res(u):
        y,f,b=u[0],u[1],bc*(1+e*u[2]);a=C.G(y*e*F,f*e*F,e/b,r,s,b,g,n);return [a[0]/(F*e)-y,a[1]/(F*e)-f,b*a[2]/e-1]
    q=root(res,[c,c*g,0.],tol=1e-11);assert max(abs(v) for v in res(q.x))<1e-7,(e,q.message);v=bc*q.x[2];raw.append(v/P-1);assert isfinite(raw[-1])
    if prev is not None: ext.append((2*v-prev)/P-1)
    print('e=%.6g  raw slope/formula-1 = %.3e   extrapolated-1 = %s'%(e,raw[-1],'' if prev is None else '%.3e'%ext[-1]));prev=v
R1=[raw[i]/raw[i+1] for i in range(5)];R2=[ext[i]/ext[i+1] for i in range(4)]
print('ratios, raw',['%.2f'%x for x in R1],' extrapolated',['%.2f'%x for x in R2])
assert len(raw)==6 and len(ext)==5 and R1==sorted(R1,reverse=True) and abs(R1[-1]-2)<.1 and R2==sorted(R2,reverse=True) and abs(R2[-1]-4)<.5 and abs(ext[-1])<1e-3
print('ALL OK')
