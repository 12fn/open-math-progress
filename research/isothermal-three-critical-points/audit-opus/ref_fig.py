# Referee program. Independent: derives the critical condition symbolically, finds folds from L(r;s),
# and overlays the vector curves of the paper's EPS figures (arXiv source of 2111.13592v2).
# usage: ref_fig.py DIR_WITH_EPS
import sys,re,numpy as np, sympy as sp
from scipy.optimize import brentq,minimize_scalar
r,s,L,k,u=sp.symbols('r s L k u',positive=True)
Dn=r**3-L*(r-2)
lnut2=sp.log(r**2*(r-2)/(Dn*(1-u**2)))
lnrho=-sp.log(u*sp.sqrt(1-2/r)/sp.sqrt(1-u**2)*r**k)
F=lnut2+2*s*lnrho
crit_u=sp.solve(sp.together(sp.diff(F,u)),u); print('u_c:',crit_u)
quart=sp.factor(sp.simplify(sp.diff(F,r)*r*(r-2)*Dn))
print('N =',sp.collect(sp.expand(quart/2),r))
paper={1:2*s*r**4-2*(1+s)*r**3-2*L*(s-1)*r**2+2*L*(3*s-4)*r-4*L*(s-2),
       2:4*s*r**4-2*(3*s+1)*r**3-2*L*(2*s-1)*r**2+2*L*(7*s-4)*r-4*L*(3*s-2)}
for K in (1,2): print('k',K,'ratio paper/N',sp.simplify(paper[K]/quart.subs(k,K)))
# L as function of r
Lr=sp.solve(quart,L)[0]; print('L(r)=',sp.factor(Lr))
Lf={K:sp.lambdify((r,s),Lr.subs(k,K),'numpy') for K in (1,2)}
def roots(K,S,Lam2):
    c=[K*S,-1-(2*K-1)*S,Lam2*(1-K*S),Lam2*((4*K-1)*S-4),Lam2*(4-(4*K-2)*S)]
    z=np.roots(c); return sorted(x.real for x in z if abs(x.imag)<1e-9*max(1,abs(x)) and x.real>2)
dq={K:sp.Poly(sp.numer(sp.together(sp.diff(Lr.subs(k,K),r))),r) for K in (1,2)}
def folds(K,S):
    c=[float(x.subs(s,S)) for x in dq[K].all_coeffs()]
    z=np.roots(c); z=sorted(x.real for x in z if abs(x.imag)<1e-7*abs(x) and x.real>2+1e-6)
    return [(x,Lf[K](x,S)) for x in z]
if __name__=='__main__':
    print(folds(1,.02),folds(2,.01))
    cal={1:('chiso.eps',63.352,344.148,(9.852,1.8e11),(52.5,1.4e11)),2:('quiso.eps',53.148,344.148,(25.852,9e10),(125.801,4e10))}
    def curves(f):
        t=open(f).read()
        out=[]
        for m in re.finditer(r'(?:-?[\d.]+\s+-?[\d.]+\s+[ml]\s+){20,}S',t):
            out.append(np.array([[float(a),float(b)] for a,b in re.findall(r'(-?[\d.]+)\s+(-?[\d.]+)\s+[ml]',m.group())]))
        return out
    import scipy.constants as C
    CT=C.m_p*C.c**2/C.k; print('m_p c^2/k =',CT,' m_H:',1.6735e-27*C.c**2/C.k)
    P={1:(1.4e11,3.48,3.63),2:(7e10,3.50,3.67)}
    for K in (1,2):
        f,x0,x1,(ya,Ta),(yb,Tb)=cal[K]
        cs=curves(sys.argv[1]+'/'+f)
        pts=[np.c_[3.35+.45*(c[:,0]-x0)/(x1-x0), Ta+(Tb-Ta)*(c[:,1]-ya)/(yb-ya)] for c in cs]
        print('--- k',K,len(pts),'curves; drawn tip lambda,T=',pts[0][-1],pts[1][-1])
        for name,p in zip(('OB','OA'),pts):
            print(name)
            for lam,T in p[:: max(1,len(p)//12)]:
                # s on the fold with this lambda
                idx=1 if name=='OB' else 0
                # fold levels: the larger r fold is the smaller/larger L?  compute both
                g=lambda S,w: sorted(q[1] for q in folds(K,S)[-2:])[w]-lam**2 if len(folds(K,S))>=2 else np.nan
                Ss=np.linspace(.0003,.0343 if K==1 else .01754,400)
                v=np.array([g(S,idx) for S in Ss]); j=np.where(np.sign(v[:-1])*np.sign(v[1:])<0)[0]
                if len(j): 
                    S=brentq(lambda S:g(S,idx),Ss[j[0]],Ss[j[0]+1]); print(f'  lam {lam:.4f} T {T:.4e}  s {S:.6f}  C_T=T/s {T/S:.4e}  mu {T/S/CT:.4f}')
                else: print(f'  lam {lam:.4f} T {T:.4e} no fold')
        T,a,b=P[K]
        for ct in (CT/2,7e12,CT):
            print('  example T',T,'C_T %.4g'%ct,'s=%.6f'%(T/ct),'fold lambdas',[round(float(q[1])**.5,4) for q in folds(K,T/ct) if q[1]>0],'paper',a,b)

        ct=CT/2; print('horizontal offset paper-minus-exact at mu=1/2 (lambda):')
        for name,p,w in zip(('OB','OA'),pts,(1,0)):
            d=[]
            for lam,T in p:
                q=[z[1]**.5 for z in folds(K,T/ct) if z[1]>0]
                if len(q)==2: d.append((lam-q[0 if w==0 else 1],T))
            d=np.array(d); print('  ',name,'min %.4f median %.4f max %.4f'%(d[:,0].min(),np.median(d[:,0]),d[:,0].max()), 'first/last',d[0],d[-1])
        sT,lT={1:(0.0343377733501172,3.351194693713),2:(0.0175485885676704,3.374746983339)}[K]
        print('  tip at mu=1/2: T=%.4e, lambda=%.4f'%(sT*ct,lT))
