"""Random tests of proof.md sections 3 and 4 (mpmath, own code)."""
import random, mpmath as mp
mp.mp.dps=60; random.seed(7)
def parts(C,D,B,T,A,b,q):
    q=mp.mpf(q);u=1-q;s=C*q/(1+A*u**b); return D*q,B*u*(s-T)/(1+s),s
def Sm(m,z,T):
    if z<=0: return m*mp.exp(-T/m)/(m-z)
    if m==z: return (1+T/m)*mp.exp(-T/m)
    return (m*mp.exp(-T/m)-z*mp.exp(-T/z))/(m-z)
def F(P,q): m,z,_=parts(*P,q); return 1-Sm(m,z,P[3])
def limF(k,al,t):  # C=infinity, q=1/(1+t)
    q=1/(1+t); return 1-Sm(q/k,al*(1-q),mp.mpf(1))
# --- section 3, following the proof's order of choices
bad=0; n=0
for i in range(300):
    T=mp.mpf(10)**random.uniform(-3,3); A=mp.mpf(random.choice([0,10**random.uniform(-3,3)]))
    b=mp.mpf(random.choice([0,1,random.random()])); p=mp.mpf(random.choice([random.uniform(.01,.99),10**random.uniform(-6,-2),1-10**random.uniform(-6,-2)]))
    eps=min(p,1-p)*mp.mpf(10)**random.uniform(-3,0); dl=mp.mpf(10)**random.uniform(-3,-.1)
    k=-mp.log(1-p); D0=T/k
    tL=min(dl,1/k)/2
    while not (p-eps<limF(k,1,tL)<p): tL/=2
    al=1-mp.mpf('.1')
    while not (p-eps<limF(k,al,tL)<p): al=1-(1-al)/2
    tM=tL/2
    while not (p<limF(k,al,tM)<p+eps): tM/=2
    qL,qM=1/(1+tL),1/(1+tM); B=al*T; C=mp.mpf(10)*(T+1)*(1+A)
    while True:
        P=(C,D0,B,T,A,b); ok=p-eps<F(P,qL)<p<F(P,qM)<p+eps
        if ok and all(0<parts(*P,q)[1]<parts(*P,q)[0] for q in(qL,qM)): break
        C*=10
    D=D0*(1+mp.mpf('1e-3'))
    while True:
        P=(C,D,B,T,A,b)
        if p-eps<F(P,qL)<p<F(P,qM)<p+eps and p-eps<1-mp.exp(-T/D)<p: break
        D=D0+(D-D0)/10
    qR=(1+qM)/2
    while not p-eps<F(P,qR)<p: qR=(1+qR)/2; assert 1-qR>mp.mpf(10)**-55
    n+=1; assert max(0,1-dl)<qL<qM<qR<1
print('section 3 construction succeeded for',n,'random (T,A,b,p,eps,delta)')
# --- section 4
mp.mp.dps=30
cnt=[0,0]; sharp=0
def noninc(P,q0,N=160):
    v=[F(P,q0+(1-q0)*mp.mpf(j)/N) if j<N else 1-mp.exp(-P[3]/P[1]) for j in range(0 if q0>0 else 1,N+1)]
    return all(y<=x+mp.mpf(10)**-25 for x,y in zip(v,v[1:]))
for i in range(1500):
    T=mp.mpf(10)**random.uniform(-2,2); C=T*(1+mp.mpf(10)**random.uniform(-2,4)); D=T*mp.mpf(10)**random.uniform(-2,3)
    A=mp.mpf(random.choice([0,10**random.uniform(-3,3)])); b=mp.mpf(random.choice([0,1,random.random()]))
    h=(C-T)/(1+C)
    B=T/(h*(1+(C-T)/D))*mp.mpf(random.choice([1,random.random()]))   # condition (2), often equality
    assert noninc((C,D,B,T,A,b),mp.mpf(0)); cnt[0]+=1
    q0=mp.mpf(random.uniform(.01,.99)); B=T/(h*(1+T*(1-q0)/(D*q0)))
    assert noninc((C,D,B,T,A,b),q0); cnt[1]+=1
    # control: tuned B near the balance point must sometimes violate
    B=T/h*mp.mpf(random.uniform(.5,1.2)); sharp+= not noninc((C,D,B,T,A,b),mp.mpf(0))
print('section 4: (2)',cnt[0],'(3)',cnt[1],'all monotone; control outside the condition non-monotone in',sharp)
