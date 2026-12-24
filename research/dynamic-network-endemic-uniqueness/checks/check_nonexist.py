# INDEPENDENT CHECKER, gamma = 0, R0 <= 1. Uses no closed form of an integral: every integral is an exact moment
# int e^{-a} prod h_i da of the LINEAR ODE system h' = H h (lower triangular), by the recursion (1+sum rates) M = h(0) + sources.
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
import random
from exactdata import load,poly,mult
from fractions import Fraction as Fr
L=[{**{q:poly(o[q]) for q in('C','T','N1')},'lam':mult(o['lam'],True)} for o in map(load,('lamk0.json','lamk1.json'))]
full=load('critk.json')
Tk=poly(full['T']);C=poly(full['C']);assert all(e[3]==0 for e in C);C={(e[0],e[1],e[2],e[4]):v for e,v in C.items()}
# 1. certificate: exact coefficient identity
def addmul(S,l,a,P,sg):
    for e,v in P.items(): t=tuple(x+y for x,y in zip(e,a));S[t]=S.get(t,0)+sg*l*v
Tj=[{(e[0],e[1],e[2],e[4]):v for e,v in Tk.items() if e[3]==j} for j in range(6)]
assert sum(map(len,Tj))==len(Tk)
for j in range(2,6): assert min(Tj[j].values())>0
for j in(0,1):
    d=L[j];assert d['C']==C and d['T']==Tj[j];S={t:Fr(v) for t,v in Tj[j].items()}
    for (nm,a),l in d['lam'].items():
        assert isinstance(l,Fr) and nm in('N','C')
        if nm=='N': assert l>=0;addmul(S,l,a,d['N1'],-1)
        else: addmul(S,l,a,C,1)
    assert min(S.values())>=0;print('T_%d certificate ok: %d positive, %d zero, multipliers %d'%(j,sum(v>0 for v in S.values()),sum(v==0 for v in S.values()),len(d['lam'])))
N1=L[0]['N1'];assert N1==L[1]['N1']
# 2. the polynomials really are the model quantities (exact evaluation at random rationals)
class Mom:
    def __init__(q,rate,src,h0): q.r,q.s,q.h,q.m=rate,src,h0,{}
    def __call__(q,*ix):
        ix=tuple(sorted(ix))
        if ix not in q.m:
            v=Fr(1)
            for i in ix: v*=q.h[i]
            for t,i in enumerate(ix):
                for j,c in q.s[i]: v+=c*q(*(ix[:t]+(j,)+ix[t+1:]))
            q.m[ix]=v/(1+sum(q.r[i] for i in ix))
        return q.m[ix]
def At(r,s,b,k,m):   # A~(k); states 0:1, 1:x0, 2:eta, 3:K x0, 4:K eta ; n=m+1
    M=Mom([0,r+s,s+k,s+b,s+b],[[],[(0,s)],[(1,1)],[(1,1)],[(2,1)]],[1,1,0,0,0]);F=Fr(s+1)/(s+1+r);R=r/F;w=R*b/(1+r+s)
    om=lambda i:w*(s*(m+1)*M(0,i)+m*M(1,i));L_=s+1+2*k
    return om(3),om(4),m*b*R*L_*M(2,3),m*b*R*L_*M(2,4)
ev=lambda P,x:sum(v*x[0]**e[0]*x[1]**e[1]*x[2]**e[2]*x[3]**e[3] for e,v in P.items())
random.seed(20261223);rq=lambda:Fr(random.randint(1,2**61),random.randint(1,2**61))
for t in range(6):
    r,z,b,k,c=[rq() for _ in range(5)];s=1+z
    o=At(r,s,b,Fr(0),Fr(1));b21,b22=o[2],o[3];m=c/(b21+c*b22)
    A0,Ak=At(r,s,b,Fr(0),m),At(r,s,b,k,m);x=(r,z,b,c)
    assert A0[2]+A0[3]*c==c                                     # second row of the Perron equation
    dC=(z+2)*(b+z+2)**2*(r+z+2)*(b+r+2*z+3)*(2*r+2*z+3)
    # 1-a11-c a12 = -(b r C)/(dC M), M=b21+c b22
    assert (1-A0[0]-c*A0[1])*(b21+c*b22)==-b*r*ev(C,x)/dC
    TT=sum(k**j*ev(Tj[j],x) for j in range(6))
    dT=(b+k+2*z+3)*(2*k+2*z+3)*(k+z+2)**2*(z+2)**2*(b+z+2)**3*(r+z+2)*(b+r+2*z+3)**2*(k+r+2*z+3)**2*(2*r+2*z+3)**2
    # c a12(0)(1-a22(k)) - a12(k) a21(k) = (c/M^2) k b^2 r^2 T / dT
    assert c*A0[1]*(1-Ak[3])-Ak[1]*Ak[2]==c/(b21+c*b22)**2*k*b*b*r*r*TT/dT
    assert c-b21-c*b22==ev(N1,x)/((b+z+2)*(b+r+2*z+3)*(2*r+2*z+3))   # so m>=1 iff N1>=0
    assert Ak[0]==A0[0]
if __name__=='__main__': print('identities ok at 6 random exact points');print('ALL OK')
