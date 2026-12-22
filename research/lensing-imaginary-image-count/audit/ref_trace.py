"""Independent referee code. Lens = list of (p, [c1..cm]) lower+upper principal parts, kappa, A,D.
F = A z^2/2 + D z - kappa*psi ; phase = beta^2/2 - beta z + F ; h=Re(i*phase).
Traces the two steepest-ascent arms from EVERY nonreal saddle straight in the z-plane
(no use of the pole-scaling analysis: saddles come from the full polynomial)."""
import sys,random
from mpmath import mp,mpf,mpc,polyroots,sqrt,re,im,fabs,cos,sin,pi
mp.dps=50
def pmul(a,b):
    r=[mpc(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b):
    n=max(len(a),len(b)); a=[mpc(0)]*(n-len(a))+a; b=[mpc(0)]*(n-len(b))+b
    return [x+y for x,y in zip(a,b)]
class Lens:
    def __init__(s,lower,kappa=1,A=1,D=0,name=''):
        s.lower=[(mpc(p),[mpc(c) for c in cs]) for p,cs in lower]
        s.k=mpf(kappa);s.A=mpf(A);s.D=mpf(D);s.name=name
        s.P=s.lower+[(p.conjugate(),[c.conjugate() for c in cs]) for p,cs in s.lower]
    def psi(s,z): return sum(c/(z-p)**(j+1) for p,cs in s.P for j,c in enumerate(cs))
    def d(s,z,n):   # n-th derivative of psi, n=1,2
        t=mpc(0)
        for p,cs in s.P:
            for j,c in enumerate(cs):
                m=j+1
                t+= -m*c/(z-p)**(m+1) if n==1 else m*(m+1)*c/(z-p)**(m+2)
        return t
    def g(s,z,b): return z-(s.A*z*z/2+s.D*z-s.k*s.psi(z))/b
    def g1(s,z,b): return 1-(s.A*z+s.D-s.k*s.d(z,1))/b
    def g2(s,z,b): return -(s.A-s.k*s.d(z,2))/b
    def saddles(s,b):
        # (A z + D - beta) Q - kappa * psi' Q = 0 , Q=prod (z-p)^(m+1)
        def Q(skip=None,down=0):
            r=[mpc(1)]
            for i,(p,cs) in enumerate(s.P):
                e=len(cs)+1-(down if i==skip else 0)
                for _ in range(e): r=pmul(r,[mpc(1),-p])
            return r
        pol=pmul([mpc(s.A),mpc(s.D-b)],Q())
        for i,(p,cs) in enumerate(s.P):
            for j,c in enumerate(cs):
                m=j+1
                pol=padd(pol,[s.k*m*c*x for x in Q(i,m+1)])
        old=mp.dps; mp.dps=old+60
        rt=polyroots(pol,maxsteps=2000,extraprec=400)
        out=[]
        for z in rt:
            for _ in range(6): z=z-s.g1(z,b)/s.g2(z,b)
            out.append(z)
        mp.dps=old
        out=[+z for z in out]
        assert min(abs(out[i]-out[j]) for i in range(len(out)) for j in range(i))>mpf(10)**-25
        return out
def trace(L,b,S,i):
    s0=S[i]; v=L.g(s0,b); tot=-im(v); w0=re(v); res=[]
    def newton(z,w):
        for _ in range(60):
            d=(L.g(z,b)-w)/L.g1(z,b); z-=d
            if abs(d)<mpf(10)**(-38)*(1+abs(z)): return z
        raise RuntimeError('newton')
    oth=lambda z,ex: sum(1/abs(z-x) for j,x in enumerate(S) if j!=ex)+sum((len(c)+1)/abs(z-p) for p,c in L.P)
    G2=L.g2(s0,b); dl=mpf('1e-3')/oth(s0,i); dr=sqrt(2j/G2); dr/=abs(dr)
    for sg in (1,-1):
        tau=dl*dl*abs(G2)/2
        if tau>=tot: raise RuntimeError('start')
        z=newton(s0+sg*dl*dr,mpc(w0,im(v)+tau)); n=0
        assert re((z-s0)/(sg*dr))>0.9*dl
        while tau<tot:
            d1=L.g1(z,b); hz=mpf('0.25')/oth(z,-1)
            dt=min(hz*abs(d1),tot-tau); 
            w=mpc(w0,im(v)+tau+dt) if dt<tot-tau else mpc(w0,0)
            z2=newton(z+1j*dt/d1,w)
            assert abs(z2-z)<=1.6*hz,'big step'
            tau=tau+dt if dt<tot-tau else tot
            z=z2;n+=1
            if n>200000: raise RuntimeError('steps')
        res.append((z,abs(im(z))<mpf(10)**-25,n))
    return res
def count(L,b,verbose=False):
    b=mpf(b);S=L.saddles(b);N=0;eff=[]
    for i,s in enumerate(S):
        if abs(im(s))<mpf(10)**-30: continue
        if im(L.g(s,b))>=0: continue
        r=trace(L,b,S,i); k=sum(x[1] for x in r); assert k in(0,1)
        N+=k
        if k: eff.append(s)
        if verbose: print('   s=',mp.nstr(s,12),'v=',mp.nstr(L.g(s,b),12),'arms->',[mp.nstr(x[0],8) for x in r],'steps',[x[2] for x in r])
    return N,eff,S
def rule(L,b):
    """paper's rule on the actual critical values at this finite beta. Returns set, min relative tie gap"""
    b=mpf(b);S=L.saddles(b); cl=[[] for _ in L.lower]
    for s in S:
        if im(s)<0 and abs(im(s))>1e-30:
            k=min(range(len(L.lower)),key=lambda k:abs(s-L.lower[k][0])); cl[k].append(s)
    ok=all(len(c)==len(L.lower[k][1])+1 for k,c in enumerate(cl))
    V=[[(re(L.g(s,b)),im(L.g(s,b)),s) for s in c] for c in cl]
    keep=[]
    for k,vs in enumerate(V):
        for x,y,s in vs:
            top=True
            for a in vs:
                for c in vs:
                    if a[0]<x<c[0] and a[1]+(c[1]-a[1])*(x-a[0])/(c[0]-a[0])>y: top=False
            if not top: continue
            hid=any(im(L.lower[q][0])>im(L.lower[k][0]) and min(u[0] for u in V[q])<=x<=max(u[0] for u in V[q]) for q in range(len(V)))
            if not hid: keep.append(s)
    return len(keep),keep,ok
def same(a,b): return len(a)==len(b) and all(min(abs(x-y) for y in b)<1e-30 for x in a) if a else not b
