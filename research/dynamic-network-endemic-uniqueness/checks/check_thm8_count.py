# End-to-end test of Theorem 8 (proof.md section 12; variant of check_range2.py): random parameters with r <= s, n >= 3, mu = 1, gamma = 0. Works from the site equations and the definitions
# of G1, G3; for each parameter set it scans slopes C = k/Y, solves f1 = 1 on each ray, follows f2 along the curve, counts f2 = 1, and at each solution
# tests identity (9.2) and T > 0 with finite differences in (Y,k) (no use of the derivative equations of the proof). Asserts; refuses -O.
import sys,numpy as np
from scipy.integrate import solve_ivp,simpson
from scipy.optimize import brentq
if not __debug__: sys.exit('run without -O')
def site(r,s,b,m,Y,k,tt=None):
    Q=r*Y/(1+Y);R=r/(1+Y);V=np.array([[-r,s,s,0],[R,-(s+k),0,0],[Q,k,-(s+b),0],[1,0,0,-(s+k)]])
    if tt is None: tt=np.r_[0,np.geomspace(1e-4/(r+s+b+k),40,1400)]
    w,P=np.linalg.eig(V);c=np.linalg.solve(P,[1,0,0,0])
    if np.linalg.cond(P)<1e6: x=((P*c)@np.exp(np.outer(w,tt))).real
    else: x=solve_ivp(lambda a,y:V@y,(0,40),[1,0,0,0],method='LSODA',rtol=1e-11,atol=1e-16,t_eval=tt).y
    return tt,x
def I(a,f):                                   # integral in log a (smooth there), plus the first cell
    la=np.log(a[1:]);return simpson(f[1:]*a[1:],x=la)+f[1]*a[1]/2+f[0]*a[1]/2
def rows(r,s,b,m,Y,k,tt=None):
    a,x=site(r,s,b,m,Y,k,tt);p=np.maximum(x[0]+x[1]+x[2],1e-300);F=(s+1)/(s+1+r);n=m+1;E=np.exp(-a)
    G1=b/(1+r+s)*I(a,E*x[2]*(s*n*p**m+m*x[0]*p**(m-1)));N=E*x[3]*p**m
    return G1/(F*Y/(1+Y)),m*I(a,N*b*x[2]/p)/I(a,N)/k,(a,x,p,N)
g=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1);num=int(sys.argv[2]) if len(sys.argv)>2 else 60
from collections import Counter
skip=Counter();rays=Counter();NR=67;iderr01=0.
def ident(r,s,b,m,Y,k):                       # G1 and f1 against identity (0.1), which for gamma = 0 reads G1 = F-<x0 p^m>; this uses neither the weight in G1 nor beta
    global iderr01
    f1,f2,(a,x,p,N)=rows(r,s,b,m,Y,k);Fv=1-r/(s+1+r);alt=(Fv-I(a,np.exp(-a)*x[0]*p**m))/(Fv*Y/(1+Y));e_=abs(f1-alt)*Y/(1+Y);iderr01=max(iderr01,e_);assert e_<1e-6,('identity (0.1)',(r,s,b,m,Y,k),f1,alt)
seen={0:0,1:0};minT=9.;iderr=0.;perN={};worstcross=-9.
def R0(r,s,b,m):
    e=1e-7;A=np.zeros((2,2));F=(s+1)/(s+1+r)      # linearisation of (Y,k) -> (f1 Y, f2 k) at 0, by small arguments
    for j,(Y,k) in enumerate(((e,1e-12),(1e-12,e))):
        f1,f2,_=rows(r,s,b,m,Y,k);A[0,j]=f1*Y/e;A[1,j]=f2*k/e
    return max(np.linalg.eigvals(A).real)
done=0
while done<num:
    s=1+10**g.uniform(-2,2.5);r=s*g.choice([1,g.random(),10**g.uniform(-1,0)]);b=10**g.uniform(-.5,3);m=g.choice([2,2.5,3,4,6,9,20])
    R=R0(r,s,b,m)
    if not(1.003<R<200) and g.random()<.9: skip['R0 outside (1.003,200), dropped with probability 0.9']+=1;continue
    if abs(R-1)<.003: skip['|R0-1| < 0.003']+=1;continue
    def onray(C):
        f=lambda lt:rows(r,s,b,m,np.exp(lt),C*np.exp(lt))[0]-1
        if f(-16)<=0: return None
        hi=-3.
        while f(hi)>0:
            hi+=2
            if hi>25: return None
        return np.exp(brentq(f,-16,hi,xtol=1e-12))
    f0=lambda C:rows(r,s,b,m,1e-7,C*1e-7)[0]-1      # start C0 of the curve f1 = 1: f1(0+;C0) = 1, or C0 = 0; the grid is geometric in C-C0
    C0=0. if f0(1e-9)>0 else brentq(f0,1e-9,1e9,xtol=1e-13,rtol=1e-13)
    Cs=C0+max(C0,1e-2)*np.geomspace(1e-5,1e6,NR);val=[];assert len(Cs)==67 and np.diff(np.log(Cs-C0)).max()<.4,'grid of slopes'
    for C in Cs:
        Y=onray(C)
        if Y is None or C*Y>1e6: rays['dropped: no root in the window' if Y is None else 'dropped: k > 1e6']+=1;val.append(np.nan);continue
        rays['used']+=1
        val.append(np.log(rows(r,s,b,m,Y,C*Y)[1]));assert np.isfinite(val[-1]),('f2 not finite on a used ray',r,s,b,m,C)   # nan is only the mark of a dropped ray
    assert len(val)==NR,'a ray is missing';w_=np.nonzero(np.isfinite(val))[0];assert len(w_)>=NR//2 and (np.diff(w_)==1).all(),('dropped rays inside the curve, or fewer than half left',(r,s,b,m,R),len(w_))
    for i_ in w_[[1,len(w_)//2,-1]]: Y=onray(Cs[i_]);ident(r,s,b,m,Y,Cs[i_]*Y)      # compared at three points of the curve ...
    ident(r,s,b,m,1.,1.)                                                            # ... and at one point off it
    val=np.array(val);ok=np.isfinite(val);vv=val[ok];cc=Cs[ok];cr=[q for q in range(len(vv)-1) if vv[q]*vv[q+1]<0]
    P=(r,s,b,m,R);assert len(cr)<=1,('more than one crossing',P,cr)
    if R<1: assert len(cr)==0,('solution below threshold',P)
    else:
        assert len(cr)==1,('no solution found above threshold',P,vv[:3],vv[-3:])
        assert vv[cr[0]]>0>vv[cr[0]+1],('wrong direction',P)
        C=C0+np.exp(brentq(lambda lc:np.log(rows(r,s,b,m,(Y:=onray(C0+np.exp(lc))),(C0+np.exp(lc))*Y)[1]),*np.log(cc[cr[0]:cr[0]+2]-C0),xtol=1e-11));Y=onray(C);k=C*Y
        f1,f2,(a,x,p,N)=rows(r,s,b,m,Y,k);assert abs(f1-1)<1e-8 and abs(f2-1)<1e-7,(P,f1,f2)
        ident(r,s,b,m,Y,k);assert abs(I(a,np.exp(-a)*x[0]*p**m)*(s+1+r)*(1+Y)/(s+1)-1)<1e-6,('<x0 p^m> = F-',P)
        h=b*x[2]/p;q=x[0]/np.where(x[3]>0,x[3],1);hb=k/m;NN=I(a,N);Lam=s+1+2*k
        assert abs(I(a,np.exp(-a)*x[0]*p**m)/NN/Lam-1)<1e-5,P
        for al in(1,0):
            e=1e-4;lo=rows(r,s,b,m,Y*(1-al*e),k*(1-e),a);up=rows(r,s,b,m,Y*(1+al*e),k*(1+e),a)
            d=lambda u,v:(u-v)/(2*e)
            hd=d(b*up[2][1][2]/up[2][2],b*lo[2][1][2]/lo[2][2]);G=-d(np.log(up[2][2]),np.log(lo[2][2]))
            le_=np.where(a>0,-d(np.log(np.maximum(up[2][1][3],1e-300)),np.log(np.maximum(lo[2][1][3],1e-300))),0)
            T=I(a,N*(h-hd))/NN+I(a,N*(h-hb)*(le_+m*G))/NN
            Tf=-hb*(up[1]*1-lo[1])/(2*e)                       # T = -hbar * (dot f2)
            assert abs(T-Tf)<=2e-3*abs(Tf)+1e-9*hb,('T against dot f2',P,al,T,Tf)
            assert T>0,(P,al,T);minT=min(minT,T/hb)
            ln=np.log(a[1:]);cum=lambda f:np.r_[0,np.cumsum((f[1:]+f[:-1])/2*np.diff(a))]
            tot=lambda f:(lambda c:c[-1]-c)(cum(f));S=tot(N*(h-hb));U=tot(np.r_[0,(N*(Lam-q))[1:]])
            lp=np.r_[0,np.diff(le_)/np.diff(a)]                # lam' on cells
            Sm=np.r_[0,(S[1:]+S[:-1])/2];id_=np.sum(Sm[1:]*np.diff(le_))+I(a,S*m*h)+I(a,np.maximum(N-m*S,0)*(h-hd))
            iderr=max(iderr,abs(id_/NN/T-1));assert abs(id_/NN/T-1)<1e-2,('identity (9.2)',P,al,id_/NN,T)
            assert np.max(abs(U[5:]-(N-m*S)[5:]))<2e-2*N.max(),('N = mS+U',P)
    seen[int(R>1)]+=1;perN.setdefault(float(m+1),[]).append((round(r,3),round(s,2),round(b,2),round(R,2)));done+=1
print('parameter sets below / above threshold',seen,'; min T/hbar',minT,'; worst relative error of (9.2)',iderr)
for n in sorted(perN): print('n = %g: %d sets, largest R0:'%(n,len(perN[n])),max(perN[n],key=lambda u:u[3]),'(r,s,b,R0)')
print('rays',dict(rays),'; parameter draws not used',dict(skip),'; largest difference in (0.1): %.2g'%iderr01)
assert rays['used']+sum(v for q,v in rays.items() if q!='used')==NR*done and rays['used']>=.9*NR*done and seen[1]>0,'too many dropped rays'
print('ALL PASS')
