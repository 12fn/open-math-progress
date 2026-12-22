"""Exact-rational fuzz of the enclosure arithmetic in check.py, plus check of system()/hessian() against raw forces."""
import sys,random,pathlib,json; sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent.parent)); sys.dont_write_bytecode=True
import check as c
from fractions import Fraction as F
import mpmath as mp; mp.mp.dps=50
S=c.S; R=random.Random(5)
def rt(n,big=False):
    a=[R.randrange(-S//3**(i+1),S//3**(i+1)) for i in range(n)]
    if big: a[0]=R.choice([-1,1])*R.randrange(S,3*S)
    return c.T(a,R.randrange(0,S//50))
def member(t): # a random true function: polynomial + constant error of modulus<=r
    e=F(R.randrange(-t.r,t.r+1)); return [F(x) for x in t.a],e
def ev(m,x): return (sum(a*x**i for i,a in enumerate(m[0]))+m[1])/S
def inside(t,x,v): return abs(sum(F(a)*x**i for i,a in enumerate(t.a))/S-v)*S<=t.r
bad=0; n=0
for K in (8,3):
    c.K=K
    for _ in range(4000):
        p,q=rt(R.randint(1,9)),rt(R.randint(1,9),True); mp_,mq=member(p),member(q); x=F(R.randrange(-1000,1001),1000)
        u,v=ev(mp_,x),ev(mq,x)
        for t,w in ((p+q,u+v),(p-q,u-v),(p*q,u*v),(p*7,7*u),(3-p,3-u)): bad+=not inside(t,x,w); n+=1
        if 2*abs(q.a[0])>q.norm(): bad+=not inside(q.inv(),x,1/v); n+=1
        inner=c.T([S//3,S//4,-S//5],S//100); mi=member(inner); y=ev(mi,x); bad+=not inside(p.compose(inner),x,ev(mp_,y)); n+=1
        bad+= not (p.low()<=u*S and q.low()<=v*S); n+=1
print('enclosure tests',n,'failures',bad); c.K=8
# derivative: error term e*xi^k is holomorphic with modulus<=r on the disk
bad=n=0
for _ in range(3000):
    p=rt(9); k=R.randint(1,12); e=F(R.randrange(-p.r,p.r+1)); x=F(R.randrange(-1000,1001),2000)
    d1=sum(i*F(a)*x**(i-1) for i,a in enumerate(p.a) if i)+e*k*x**(k-1); d2=sum(i*(i-1)*F(a)*x**(i-2) for i,a in enumerate(p.a) if i>1)+(e*k*(k-1)*x**(k-2) if k>1 else 0)
    bad+=not inside(p.diff(),2*x,50*d1/S); bad+=not inside(p.diff(2),2*x,2500*d2/S); n+=2
print('derivative tests',n,'failures',bad)
# system(): rows of (3) from raw planar gradients of H-wZ by mpmath differentiation of the energy itself
def raw(u,d):
    s,a,y,h,b,cc,e,w,m=u
    return [(s-d,0),(-s-d,0),(a+d*b,y+d*cc),(a+d*b,-y-d*cc),(-a+d*b,y-d*cc),(-a+d*b,-y+d*cc),(d*e,h),(d*e,-h)]
def En(P,w):
    q=[1/(1+x*x+y*y) for x,y in P]; v=[(2*a*x,2*a*y,2*a-1) for a,(x,y) in zip(q,P)]
    return -sum(mp.log(1-sum(s*t for s,t in zip(v[i],v[j]))) for i in range(8) for j in range(i))/2-w*sum(z[2] for z in v)
def grad(P,w):
    h=mp.mpf(10)**-12; g=[]
    for i in range(8):
        for k in range(2):
            f=lambda e:En([tuple(z+(e if (i,k)==(ii,kk) else 0) for kk,z in enumerate(p)) for ii,p in enumerate(P)],w)
            g.append((f(h)-f(-h))/(2*h))
    return g
u=[mp.mpf(z) for z in ('0.47','0.61','0.77','0.29','0.7','-1.1','-0.5','1.93','3.1')]; t=mp.mpf('0.7'); d=mp.sqrt(t/100)
X=[c.T([int(z*S)]) for z in u]; rows,_,_=c.system(X,c.T([int(t*S)]),False,False); L_=[mp.mpf(r.a[0])/S for r in rows]
g,g2=grad(raw(u,d),u[7]),grad(raw(u,-d),u[7]); ev_=lambda i:(g[i]+g2[i])/2; od=lambda i:(g[i]-g2[i])/2/d
P=raw(u,d); Z=sum(2/(1+x*x+y*y)-1 for x,y in P)
want=[ev_(0),ev_(4),ev_(5),ev_(13),od(4),od(5),od(12),od(0),Z-u[8]]
print('system() versus differentiated energy, max discrepancy',mp.nstr(max(abs(a-b) for a,b in zip(L_,want)),3))
# Hessian: capture H through a hooked copy of the schur loop
src=open(c.__file__).read(); src=src.replace("    # y0=y1, delta d=0. Vary s to make delta Z=0.","    global HH; HH=H; return\n    # ",1); ns={'__name__':'q'}; exec(src,ns)
T=ns['T']; ns['hessian']([T([int(z*S)]) for z in u],T([int(d*S)])); H=ns['HH']; h=mp.mpf(10)**-12; er=0
for i in range(8):
    for k in range(2):
        gp=grad([tuple(z+(h if (i,k)==(a,b) else 0) for b,z in enumerate(p)) for a,p in enumerate(P)],u[7]); gm=grad([tuple(z-(h if (i,k)==(a,b) else 0) for b,z in enumerate(p)) for a,p in enumerate(P)],u[7])
        for j in range(16): er=max(er,abs((gp[j]-gm[j])/(2*h)-mp.mpf(H[2*i+k][j].a[0])/S))
print('hessian() versus second differences, max discrepancy',mp.nstr(er,3))
