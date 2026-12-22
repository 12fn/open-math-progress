"""Referee code. Full Cartesian star frameworks, no reduction. Compares with the sextic P(K)."""
import numpy as np, math, sys
from scipy.optimize import brentq, linprog
from math import gcd
def J0(n,v): 
    f=math.pi*v/n; return math.sin(f)**2, math.sin(math.pi*(n//2)/n)**2
def twist(n,v,g,H):
    """all twists e where the three member vectors at upper joint 0 are coplanar (found by scanning), g>=-H/2"""
    f=math.pi*v/n
    def det(e): # horizontal dependence with vertical balance; triple product
        u=np.array([1,0,0]); a=np.array([math.cos(e-f)-1,math.sin(e-f),-H]); b=np.array([math.cos(e+f)-1,math.sin(e+f),-H]); c=np.array([-1,0,g])
        return np.linalg.det(np.array([a,b,c]))
    x=np.linspace(-math.pi,math.pi,2001)+1e-4; y=[det(t) for t in x]
    return [brentq(det,x[i],x[i+1],xtol=1e-15,rtol=1e-14) for i in range(2000) if y[i]*y[i+1]<0]
def build(n,v,gp,gm,H,e,centre=True):
    f=math.pi*v/n; t=2*math.pi*np.arange(n)/n; ph=e-f
    P=np.zeros((2*n+2,3)); P[:n,0]=np.cos(t);P[:n,1]=np.sin(t);P[:n,2]=H
    P[n:2*n,0]=np.cos(t+ph);P[n:2*n,1]=np.sin(t+ph); P[2*n,2]=H+gp; P[2*n+1,2]=-gm
    E=[(i,2*n) for i in range(n)]+[(n+i,2*n+1) for i in range(n)]+[(i,n+i) for i in range(n)]+[(i,n+(i+v)%n) for i in range(n)]
    ty=['c']*(2*n)+['s']*n+['c']*n
    if centre: E.append((2*n,2*n+1)); ty.append('m')
    R=np.zeros((len(E),3*len(P)))
    for k,(i,j) in enumerate(E):
        d=P[i]-P[j]; R[k,3*i:3*i+3]=d; R[k,3*j:3*j+3]=-d
    return P,E,ty,R
def test(n,v,g,H,centre=True):
    """returns (min eigenvalue of stress form on nonrigid flexes, info) or None if no proper stress"""
    out=[]
    for e in twist(n,v,g,H):
        P,E,ty,R=build(n,v,g,g,H,e,centre); N=len(P)
        U,S,Vt=np.linalg.svd(R); tol=1e-9*S[0]; r=(S>tol).sum()
        if len(E)-r!=1: out.append((None,'stress dim %d'%(len(E)-r))); continue
        w=U[:,-1] if len(E)<=3*N else None; w=w/w[0]
        ok=all((x>1e-12 if y=='c' else x<-1e-12 if y=='s' else True) for x,y in zip(w,ty))
        if not ok: continue
        F=Vt[r:].T
        T=np.zeros((3*N,6))
        for i in range(N):
            for a in range(3):
                T[3*i+a,a]=1; ax=np.zeros(3);ax[a]=1;T[3*i:3*i+3,3+a]=np.cross(ax,P[i])
        Q0,_=np.linalg.qr(T); F=F-Q0@(Q0.T@F); u,s,_=np.linalg.svd(F,full_matrices=False); F=u[:,s>1e-6]
        assert F.shape[1]==3*N-r-6
        Om=np.zeros((N,N))
        for x,(i,j) in zip(w,E): Om[i,i]+=x;Om[j,j]+=x;Om[i,j]-=x;Om[j,i]-=x
        Q=F.T@np.kron(Om,np.eye(3))@F
        out.append((np.linalg.eigvalsh((Q+Q.T)/2)[0],w[-1] if centre else 0,F.shape[1]))
    return out
def Pk(a,b,g,K):
    d=1-a;U=d/g**2;s=np.sign(g)
    return a*(U*(K-s)+2*K*d)*(U*(K+s)+2*K*(K*K-d))-b*(K*K-1)*((U-s*d*K)**2-a*K*K*(K*K-d))
def coef(a,b,s,U):
    d=1-a
    return [a*b,0,4*a*d-b+2*a*U,2*s*(b*d-a)*U,d*(b-4*a*d)-(b-a)*U*U,2*s*d*(2*a-b)*U,(b-a)*U*U]
if __name__=='__main__':
    rng=np.random.default_rng(5); bad=0;tot=[0,0];ntw=set();nomatch=0; small=0
    pairs=[(n,v) for n in range(3,21) for v in range(1,n//2+1) if gcd(n,v)==1]
    for it in range(1500):
        n,v=pairs[rng.integers(len(pairs))]; a,b=J0(n,v)
        g=float(rng.choice([-1,1])*10**rng.uniform(-1.5,.7)); lo=max(0,-2*g); H=lo+10**rng.uniform(-2,1.3)
        p=Pk(a,b,g,H/abs(g)+np.sign(g)); o=test(n,v,g,H); 
        if len(o)!=1 or o[0][0] is None: nomatch+=1; print('odd',n,v,g,H,o); continue
        lam,wc,_=o[0]
        if np.sign(wc)!=-np.sign(g) or abs(wc+n*g/(H+2*g))>1e-6*abs(wc): print('centre force',n,v,g,H,wc)
        if abs(lam)<1e-9: small+=1;continue
        tot[int(p>0)]+=1
        if (lam>0)!=(p>0): bad+=1; print('MISMATCH',n,v,g,H,lam,p)
    print('random equal offsets: unstable,stable',tot,'mismatch',bad,'no unique proper stress',nomatch,'too close',small)
    # endpoints
    bad=cnt=0; gaps={}
    cases=[(n,v,float(s*g)) for (n,v) in pairs for s in (-1,1) for g in (.03,.1,.21,.4,2**-.5,1.5)]+[(64,1,2**-.5),(51,1,2**-.5),(52,1,2**-.5)]
    for n,v,g in cases:
        a,b=J0(n,v); r=np.roots(coef(a,b,np.sign(g),(1-a)/g**2)); r=sorted(x.real for x in r if abs(x.imag)<1e-9 and x.real>1)
        gaps[(int(np.sign(g)),len(r))]=gaps.get((int(np.sign(g)),len(r)),0)+1
        for x in r:
            for dl in (-1e-4,1e-4):
                K=1+(x-1)*(1+dl); H=(K-np.sign(g))*abs(g); lam=test(n,v,g,H)[0][0]; cnt+=1
                if (lam>0)!=(Pk(a,b,g,K)>0): bad+=1; print('END MISMATCH',n,v,g,H,lam)
    print('endpoint tests',cnt,'mismatch',bad,'(sign g, #roots):cases',gaps)
    # isolated height
    r0=(7**.5-2)/3; g0=r0*(1+r0)**.5
    for s in (-1,1):
        U=.5/g0**2;H=(math.sqrt(U*r0)-s)*g0
        print('isolated n=4 g=%+.6f H*=%.6f'%(s*g0,H),[ '%.3e'%test(4,1,s*g0,H+d)[0][0] for d in (-1e-2,-1e-3,0,1e-3,1e-2)], 'g just below', '%.3e'%test(4,1,s*g0*.999,(math.sqrt(.5/(g0*.999)**2*r0)-s)*g0*.999)[0][0])
    # g=0 with and without centre bar
    for n,v in [(4,1),(5,1),(7,1),(7,2),(8,3),(10,3),(5,2),(3,1)]:
        a,b=J0(n,v);d=1-a;hs=math.sqrt(d)*math.sqrt((math.sqrt(1+b*(b/a-1))-1)/b)
        L=[]
        for H in ([hs*(1-1e-4),hs*(1+1e-4)] if hs>1e-6 else [.01,.5]):
            L+= ['%.2e'%test(n,v,0.,H,c)[0][0] for c in (True,False)]
        print('g=0',n,v,'H*=%.5f'%hs,L)
    # unequal offsets: LP for ANY proper stress (not assumed symmetric), scanning twist
    worst=9
    for n,v,gp,gm,H in [(4,1,.2,.5,1),(5,1,-.1,.1,1),(5,2,.3,0,.7),(6,1,-.2,-.3,1.2),(7,2,.4,.41,1)]+[(4,1,.3,.3,1)]:
        best=9
        ts=list(np.linspace(-math.pi,math.pi,181))+twist(n,v,gp,H)+twist(n,v,gm,H)
        for e in ts:
            P,E,ty,R=build(n,v,gp,gm,H,e); m=len(E)
            bd=[(0,None) if t=='c' else (None,0) if t=='s' else (None,None) for t in ty]
            # minimise max |R^T w| with sum of |w| over noncentre members =1
            sg=np.array([1 if t=='c' else -1 if t=='s' else 0 for t in ty]); A=R.T
            Aub=np.block([[A,-np.ones((A.shape[0],1))],[-A,-np.ones((A.shape[0],1))]])
            s=linprog([0]*m+[1],Aub,np.zeros(len(Aub)),[list(sg)+[0]],[1],bounds=bd+[(0,None)]); best=min(best,s.fun)
        print('offsets',n,v,gp,gm,H,'least equilibrium residual %.3e'%best)
