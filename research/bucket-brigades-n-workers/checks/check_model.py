"""Second, separate program.  It moves the workers event by event straight from the model definition
(speeds, catching up, blocking, reset) in exact rational arithmetic, and asserts the statements of proof.md on it.
Every branch is counted, and a branch that is never reached is an error.  Refuses to run with asserts off."""
import sys, random
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as F
from math import comb
from collections import Counter

def one_item(v,x):
    """workers at x_1<=..<=x_n on [0,1]; returns (time until worker n reaches 1, stopping points)."""
    n=len(v); p=list(x); t=F(0)
    while p[-1]<1:
        sp=[None]*n; sp[-1]=F(v[-1])
        for i in range(n-2,-1,-1): sp[i]=F(v[i]) if p[i]<p[i+1] else min(F(v[i]),sp[i+1])
        dt=(1-p[-1])/sp[-1]
        for i in range(n-1):
            if p[i]<p[i+1] and sp[i]>sp[i+1]: dt=min(dt,(p[i+1]-p[i])/(sp[i]-sp[i+1]))
        p=[p[i]+sp[i]*dt for i in range(n)]; t+=dt
        assert all(p[i]<=p[i+1] for i in range(n-1)) and p[-1]<=1
    return t,p
def nxt(v,x):
    t,y=one_item(v,x); return t,(F(0),)+tuple(y[:-1])
def fixed(v):
    V=sum(v); return tuple(F(sum(v[:i]),V) for i in range(len(v)))
def rnd(n,d=60):
    return (F(0),)+tuple(sorted(F(random.randint(0,d),d) for _ in range(n-1)))
def trunc(x,B=10**40):      # keeps denominators bounded; used only where the text says "to 40 digits"
    return tuple(F(int(c*B),B) for c in x)
def dist(x,y): return max(abs(a-b) for a,b in zip(x,y))
def settles(v,x,tol=F(1,10**9),limit=20000):
    s=fixed(v)
    for k in range(limit):
        if dist(x,s)<tol: return k
        x=trunc(nxt(v,x)[1])
    return None

def schur(v):               # exact Schur-Cohn step-down test for v_n z^(n-1)+..+v_1
    c=[F(a) for a in v]
    while len(c)>1:
        if abs(c[0])>=abs(c[-1]): return False
        k=c[0]/c[-1]; m=len(c); c=[c[i]-k*c[m-1-i] for i in range(1,m)]
    return True

def three():
    random.seed(1); cnt=0; C=Counter()
    for _ in range(400):
        v=[F(random.randint(1,30)) for _ in range(3)]
        inside=v[0]<v[2] and v[1]<v[0]+v[2]
        assert inside==schur(v),'Theorem 1 against the root test'
        a,b=v[0]/v[2],v[1]/v[2]; x=rnd(3); T=[]
        for k in range(12):
            t,x=nxt(v,x); T.append(t*v[2])
        for k in range(1,11):
            assert T[k+1]==max(0,1-b*T[k]-a*T[k-1],(1-b)*T[k])
        if inside:
            C['case A' if b>=a else 'case B']+=1
            e=[t-1/(1+a+b) for t in T]
            if b>=a:
                d=1+a-b; V=lambda x,y:(y+a*x)**2-d/2*(y*y+a*x*x)+d/2*(y-x)**2
                for k in range(1,11): assert V(e[k],e[k+1])-V(e[k-1],e[k])<=-d/2*(1-a)*(e[k]-e[k-1])**2
            else:
                P=lambda x,y,z:-a/2*x*x+(b*b/2-1)*y*y+a/2*z*z+(a*b-b)/2*x*y+(a*b/2-a+b/2+1)*y*z+(-a*b/2+a+b/2)*x*z
                kap=(1-a)*(2-b-b*b*(1-a)/(4*a)); assert kap>0
                for k in range(1,10): assert P(*e[k:k+3])-P(*e[k-1:k+2])>=kap/2*(e[k+1]-e[k])**2
            if min(1-a,1+a-b)>F(1,10): assert settles(v,rnd(3)) is not None; cnt+=1
        elif v[0]<v[2]:
            C['2-cycle']+=1; r=a/(1+a); assert nxt(v,(F(0),F(0),r))[1]==(0,r,1) and nxt(v,(F(0),r,F(1)))[1]==(0,0,r)
        elif v[1]>=v[2]:
            C['3-cycle']+=1; z,o=F(0),F(1); assert nxt(v,(z,z,z))[1]==(0,1,1) and nxt(v,(z,o,o))[1]==(0,0,1) and nxt(v,(z,z,o))[1]==(0,0,0)
        else: C['no program, by hand only']+=1               # v_1 >= v_3 > v_2, cases 3 and 4 of "only if"
    for v in [(F(k),F(b),F(k)) for k in (5,9) for b in range(1,k)]:       # case 3, v_1 = v_3 > v_2: near balance e_k^2+b e_k e_{k-1}+e_{k-1}^2 never changes
        b=v[1]/v[2]; x=tuple(c+F((-1)**i,1000) if i else c for i,c in enumerate(fixed(v))); T=[]
        for k in range(12): t,x=nxt(v,x); T.append(t*v[2]-1/(2+b))
        I=[T[k]**2+b*T[k]*T[k-1]+T[k-1]**2 for k in range(2,12)]; assert I[0]>0 and len(set(I))==1; C['ellipse']+=1
    assert min(C[k] for k in ('case A','case B','2-cycle','3-cycle','no program, by hand only'))>=30 and C['ellipse']==12 and cnt==151,(C,cnt)
    print('three workers: recurrence, energies, boundary cycles ok;',cnt,'random lines run to balance;',dict(C))

def family():
    random.seed(2); slab=0
    for n in range(4,13):
        t=1-F(1,4*n); v=[comb(n-1,i-1)*t**(n-i) for i in range(1,n+1)]
        assert all(v[i]>v[0]+v[-1] for i in range(1,n-1)) and (n>9 or schur(v))
        r=v[0]/(v[0]+v[-1]); st=(F(0),)*(n-1)+(r,); x=st; tot=F(0)
        for k in range(n-1):
            assert k==0 or x!=st
            tt,x=nxt(v,x); tot+=tt
        assert x==st and F(n-1)/tot==(n-1)*(v[0]+v[-1])
        ratio=F(n-1)/tot/sum(v); assert F(n-1,2**(n-2))<ratio<1
        m=min(v[1:-1]); h=1-v[-1]/m-r; assert h>0
        for _ in range(5):                                # any start with x_n in the slab
            xn=r+h*F(random.randint(-100,100),100)
            if xn<0: continue
            slab+=1; x=(F(0),)+tuple(sorted(xn*F(random.randint(0,50),50) for _ in range(n-2)))+(xn,)
            y=x
            for k in range(n-1): y=nxt(v,y)[1]
            assert y[:-1]==(0,)*(n-1) and y[-1]-r==-v[0]/v[-1]*(xn-r)
        print('n =',n,'cycle period',n-1,'output / best = %.4f'%float(ratio),' limit (n-1)/2^(n-2) = %.4f'%((n-1)/2**(n-2)))
    assert slab>=30; print('starts in the slab:',slab)
    v=[729,2430,2700,1000]; assert schur(v)
    x=(F(0),F(0),F(0),F(729,1729)); y=x
    for k in range(3): y=nxt(v,y)[1]
    assert y==x and settles(v,tuple(c+F((-1)**i,2000) if i else c for i,c in enumerate(fixed(v))),limit=200000) is not None
    assert F(3*1729,sum(v))==F(273,361); print('(729,2430,2700,1000): 3-cycle, and a start near balance does settle; output ratio 273/361')

def fast_last():
    """v_1+..+v_{n-1}<v_n : one-step bounds of the proof, and convergence."""
    random.seed(3); worst=0
    for _ in range(400):
        n=random.randint(2,8); w=[random.randint(1,30) for _ in range(n-1)]; S=sum(w)
        v=[F(a) for a in w]+[S*(1+F(1,random.randint(2,10)))]; R0=S/v[-1]; Ts=1/(1+R0)
        x=rnd(n); T=[]
        for k in range(60):
            t,x=nxt(v,x); T.append(t*v[-1])
        r=[a/v[-1] for a in v]
        for k in range(n-1,60): assert T[k]>=1-sum(r[i-1]*T[k-n+i] for i in range(1,n))
        s=settles(v,rnd(n)); assert s is not None; worst=max(worst,s)
    print('last worker faster than all others together: 400 random lines ok, slowest took',worst,'resets')

def paths():
    """x_n(k) = min over backward paths, by brute force, any speeds."""
    random.seed(4)
    for _ in range(150):
        n=random.randint(2,5); v=[F(random.randint(1,12)) for _ in range(n)]; r=[a/v[-1] for a in v]
        X=[rnd(n)]; T=[]
        for k in range(7):
            t,x=nxt(v,X[-1]); T.append(t*v[-1]); X.append(x)
        def val(k,i):                       # position i (1-based) at start k
            if i==1: return F(0)
            if k==0: return X[0][i-1]
            return min([val(k-1,j)+r[j-1]*T[k-1] for j in range(i-1,n)]+[F(1)])
        for k in range(8):
            for i in range(1,n+1): assert val(k,i)==X[k][i-1]
    print('path formula ok')

def schur_vs_speed():
    random.seed(5); C=Counter()
    for _ in range(3000):
        n=random.randint(2,6); v=[F(random.randint(1,20)) for _ in range(n)]
        C[schur(v)]+=1
        if schur(v):
            assert v[0]<v[-1] and sum(v)<2**(n-1)*v[-1] and (n<3 or sum(v)<2**(n-2)*(v[0]+v[-1]))
        if sum(v[:-1])<v[-1]: assert schur(v); C['sum']+=1
    assert min(C[True],C[False],C['sum'])>=100,C; print('corollaries of the root test ok:',C[True],'lines pass it,',C[False],'fail it, the sum condition held for',C['sum'])

if __name__=='__main__':
    three(); family(); paths(); schur_vs_speed(); fast_last(); print('ALL OK')
