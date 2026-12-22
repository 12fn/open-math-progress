"""Random tests of the inequalities inside the proof of Theorem 2 and inside EXTENSION.md."""
from common import *
rng=np.random.default_rng(5); m1=m2=m3=9e9
for _ in range(200000):
    d=np.exp(rng.uniform(-4,3)); w=sqrt(1+d*d); L=2*pi/w
    a,b=rng.uniform(0,L,2); D=w*abs(a-b)/2; S=w*(a+b)/2
    th=acos(max(-1,min(1,(cos(D)+d*d*cos(S))/w**2)))
    q=qm(quat(-1,b,d),quat(1,a,d)); assert abs(q[0]-cos(th))<1e-12
    m1=min(m1,th-D); m2=min(m2,(D*D+d*d*S*S)/w**2-th*th)       # both must be >= 0
    x,y=sorted(rng.uniform(0,L,2)); e=2*pi-L
    if y-x<=e: m3=min(m3,L-(tau(x,d)-tau(y,d)))                # Lemma of EXTENSION.md
print("min theta-D %.2e  min (D^2+d^2S^2)/w^2-theta^2 %.2e  min L-(tau(x)-tau(y)) %.2e"%(m1,m2,m3))
# brute dynamic check of pair words: whenever (pair)^n=1, is a constant strictly faster?
cnt=0;worst=9e9
from scipy.optimize import brentq
for _ in range(4000):
    d=np.exp(rng.uniform(-2.5,1.5));w=sqrt(1+d*d);L=2*pi/w;n=rng.integers(1,9);k=rng.integers(1,n+1);a=rng.uniform(0,L)
    g=lambda b:cos(w*(a-b)/2)/w**2+d*d/w**2*cos(w*(a+b)/2)-cos(k*pi/n)
    xs=np.linspace(1e-9,L-1e-9,60);v=[g(x) for x in xs]
    for i in range(59):
        if v[i]*v[i+1]<0:
            b=brentq(g,xs[i],xs[i+1],xtol=1e-14);A=n*(a-b);T=n*(a+b);t=sqrt((2*pi*k)**2-A*A)/d
            assert np.linalg.norm(qword([(1,a),(-1,b)]*n,d)[1:])<1e-8
            assert abs(A)<t<T and F(A,d)<=t+1e-9; cnt+=1; worst=min(worst,T/t-1)
print("closed pair words tested",cnt,"smallest T/t-1",worst)
