"""Referee code. Finite flexes of the ordinary star (no centre member) at 60 digits.
Part 1: own closure equation -> coordinates; every member length re-measured from Cartesian coordinates.
Part 2: Gauss-Newton on the raw Cartesian length equations (no reduction) started from a second order guess.
Part 3: fourth-order coefficient compared with finite t, and its sign for all pairs."""
from mpmath import mp, mpf, sqrt, sin, cos, pi, acos, asin, floor, matrix, findroot, log10
from math import gcd
mp.dps=60
def data(n,v):
    s=sin(pi*v/n);c=cos(pi*v/n);a=s*s;b=sin(pi*(n//2)/n)**2
    return s,c,a,b,c*sqrt((sqrt(1+b*(b/a-1))-1)/b)
def wave(n,v,H,phase=pi/4):
    s,c,a,b,_=data(n,v); x=s*H*H/(c*c); m=[k for k in range(1,n) if (k*v-n//2)%n==0][0]
    M=sqrt(b+(1-b)*x*x); th=2*pi*((m*v)%n)/n
    dl=mp.arg(((1+x)*mp.expj(-th)-(1-x))/(2*M))
    if n%2==0: 
        X=[mpf((-1)**i) for i in range(n)]; Y=[-q for q in X]
    else:
        X=[sqrt(2)*cos(2*pi*m*i/n+phase) for i in range(n)];Y=[sqrt(2)*cos(2*pi*m*i/n+phase+dl) for i in range(n)]
    return X,Y,x,M
def edges(n,v): return [(i,2*n) for i in range(n)]+[(n+i,2*n+1) for i in range(n)]+[(i,n+i) for i in range(n)]+[(i,n+(i+v)%n) for i in range(n)]
def ang(C): return -acos(C)
def turns(n,v,H,X,Y,t,h):
    s=sin(pi*v/n); up=[H+t*q for q in X]; lo=[t*q for q in Y]; R=[sqrt(1-(u-H-h)**2) for u in up]; Q=[sqrt(1-(w+h)**2) for w in lo]
    st=[];cr=[]
    for i in range(n):
        for C,j,L in ((-s,i,st),(s,(i+v)%n,cr)):
            C2=(R[i]**2+Q[j]**2+(up[i]-lo[j])**2-(2-2*C+H*H))/(2*R[i]*Q[j]); L.append(ang(C2)-ang(C))
    return st,cr,up,lo,R,Q
def closure(n,v,H,X,Y,t,h):
    st,cr,*_=turns(n,v,H,X,Y,t,h); return sum(st)-sum(cr)
def coords(n,v,H,X,Y,t,h):
    st,cr,up,lo,R,Q=turns(n,v,H,X,Y,t,h); A=[None]*n;B=[None]*n;A[0]=mpf(0);i=0
    for _ in range(n):
        j=(i+v)%n; B[j]=A[i]+cr[i]; A[j]=B[j]-st[j] if A[j] is None else A[j]; i=j
    P=[[R[i]*cos(2*pi*i/n+A[i]),R[i]*sin(2*pi*i/n+A[i]),up[i]] for i in range(n)]
    P+=[[Q[i]*cos(2*pi*i/n-pi/2-pi*v/n+B[i]),Q[i]*sin(2*pi*i/n-pi/2-pi*v/n+B[i]),lo[i]] for i in range(n)]
    return P+[[mpf(0),mpf(0),H+h],[mpf(0),mpf(0),-h]]
def dist(P,i,j): return sqrt(sum((a-b)**2 for a,b in zip(P[i],P[j])))
def report(n,v,P,P0):
    E=edges(n,v); e=max(abs(dist(P,i,j)-dist(P0,i,j)) for i,j in E); S=set(E)
    m=max(abs(dist(P,i,j)-dist(P0,i,j)) for i in range(2*n+2) for j in range(i+1,2*n+2) if (i,j) not in S)
    return e,m
if __name__=='__main__':
    print('PART 1'); f=lambda z: mp.nstr(z,4)
    for n,v in [(4,1),(5,1),(6,1),(7,1),(7,2),(8,3),(9,2),(10,3),(11,4),(12,5),(21,4),(64,1)]:
        s,c,a,b,Hs=data(n,v)
        for q in (mpf(1),mpf('.999'),mpf('.5'),mpf('.05')):
            H=Hs*q; X,Y,x,M=wave(n,v,H); P0=coords(n,v,H,[mpf(0)]*n,[mpf(0)]*n,mpf(0),mpf(0)); out=[]
            for t in (mpf('.01'),mpf('.001')):
                if n==64: t/=100
                # own scan for a root h
                F=lambda h: closure(n,v,H,X,Y,t,h)
                if q==1:
                    us=1-(x-(1+x)*b)/M;uc=1-(x+(1-x)*b)/M; D=us/(1-s)-uc/(1+s); mid=-H*D/(2*s)*t*t; w=abs(mid)
                else: mid=mpf(0); w=t*sqrt((M-s-x)/s)
                F0=F(mid); hi=mid+w
                k=0
                while F(hi)*F0>0 and k<40: hi=mid+(hi-mid)*mpf('1.3'); k+=1
                if F(hi)*F0>0: out.append('NOROOT'); continue
                h=findroot(F,(mid,hi),solver='anderson',tol=1e-110,maxsteps=400); P=coords(n,v,H,X,Y,t,h); e,m=report(n,v,P,P0)
                out.append('t=%s h=%s maxlenerr=%s maxnonmember=%s'%(f(t),f(h),f(e),f(m)))
            print(n,v,'H/H*=',f(q),'|',' | '.join(out),flush=True)
    print('PART 2')
    mp.dps=40
    def lengths(P,E): return [sum((P[3*i+k]-P[3*j+k])**2 for k in range(3)) for i,j in E]
    for n,v,q in [(4,1,1),(5,1,1),(6,1,1),(7,2,1),(5,1,mpf('.6')),(4,1,mpf('.6'))]:
        s,c,a,b,Hs=data(n,v); H=Hs*q; E=edges(n,v); P0=[z for p in coords(n,v,H,[mpf(0)]*n,[mpf(0)]*n,mpf(0),mpf(0)) for z in p]; L0=lengths(P0,E); N=len(P0)
        X,Y,x,M=wave(n,v,H)
        def corr(P,res):
            J=matrix(len(E),N)
            for k,(i,j) in enumerate(E):
                for z in range(3): J[k,3*i+z]=2*(P[3*i+z]-P[3*j+z]);J[k,3*j+z]=-J[k,3*i+z]
            return J
        t=mpf('1e-3')
        # guess uses only the reduced h to locate the branch, then is spoiled by a generic 1e-7 perturbation
        F=lambda h: closure(n,v,H,X,Y,t,h)
        if q==1: 
            us=1-(x-(1+x)*b)/M;uc=1-(x+(1-x)*b)/M; mid=-H*(us/(1-s)-uc/(1+s))/(2*s)*t*t; w=abs(mid)
        else: mid=mpf(0);w=t*sqrt((M-s-x)/s)
        hi=mid+w
        while F(hi)*F(mid)>0: hi=mid+(hi-mid)*mpf('1.3')
        h=findroot(F,(mid,hi),solver='anderson',tol=1e-70,maxsteps=400)
        P=[z for p in coords(n,v,H,X,Y,t,h) for z in p]; mp_r=1
        import random; random.seed(3); P=[z+mpf(random.uniform(-1,1))*mpf('1e-7') for z in P]
        hist=[]
        for it in range(60):
            r=matrix([a_-b_ for a_,b_ in zip(L0,lengths(P,E))]); hist.append(max(abs(z) for z in r))
            if hist[-1]<mpf('1e-33'): break
            J=corr(P,r); # damped min-norm step; J J^T is near singular along the stress
            G=J*J.T
            for k in range(len(E)): G[k,k]+=mpf('1e-30')
            y=mp.lu_solve(G,r); dP=J.T*y; P=[p+d for p,d in zip(P,dP)]
        S=[P[3*i:3*i+3] for i in range(2*n+2)];S0=[P0[3*i:3*i+3] for i in range(2*n+2)]; e,m=report(n,v,S,S0)
        print(n,v,'H/H*',f(mpf(q)),'iterations',len(hist),'length error',f(e),'nonmember distance change',f(m),flush=True)
    print('PART 3')
    mp.dps=60; mn=9; worst=0;cnt=0
    def Qf(C,u,tau,d):
        A2=mpf(3)/2-u+u*u/2;B2=mpf(3)/2-u/2+u*u/4;W=3*(1-u)/2;Y2=mpf(3)/2-2*u+u*u
        return C*B2-W+C/(2*d)*(C*C*A2-2*C*W+Y2)+C*tau*(u+u*u)+(1+2*C*C)*tau/(2*d)*((C-1)*u+(C+2)*u*u)+3*C*(3+2*C*C)*tau**2/(4*d)*u*u
    for n in range(4,41):
        for v in range(1,n//2+1):
            if gcd(n,v)>1 or 2*v==n-1: continue
            s,c,a,b,H=data(n,v); d=c*c; X,Y,x,M=wave(n,v,H); tau=H*H/d; eta=mpf(1) if n%2 else mpf(2)/3
            us=1-(x-(1+x)*b)/M;uc=1-(x+(1-x)*b)/M; D=us/(1-s)-uc/(1+s); qq=Qf(-s,us,tau,d)-Qf(s,uc,tau,d)
            t=mpf('1e-9')
            for lam in (mpf(0),-H*D/(2*s),mpf('.7')):
                val=c*closure(n,v,H,X,Y,t,lam*t*t)/n/t**4; pred=eta*qq-2*H*D*lam-2*s*lam**2; worst=max(worst,abs(val-pred)/(1+abs(pred)))
            top=eta*qq+H*H*D*D/(2*s); assert top>0; mn=min(mn,top/x); cnt+=1
    print('pairs',cnt,'max rel error of t^4 coefficient at t=1e-9:',f(worst),' min of (max over lambda)/x:',f(mn))
