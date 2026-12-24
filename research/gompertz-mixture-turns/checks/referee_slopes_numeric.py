"""Theorem C in floating point: the signs of the forms of section 5 with the borders of the cases, and a search for a third fall.
Written by the referee session; the assertions were added for this page."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("this program takes no arguments")
import numpy as np, sys
rng=np.random.default_rng(3)
# signs of E1,E2,B2,A1+vA2 on m in (1,2] and m>=2 including boundaries
def forms(m,R,G):   # G = H q^2 >= (1+sqrt v)^2
    q=1-R;p=1-m*R;v=m*R;s2=(m-1)**2*R
    E1=2*p*p+2*s2-p*q;E2=2*p*p+2*s2-m*p*q
    return E1,E2,(q-2*p)**2+E1+v*((m*q-2*p)**2+E2),(G-(q-2*p))**2+E1,(G+m*q-2*p)**2+E2
R=np.r_[np.geomspace(1e-9,.5,1500),np.linspace(.5,1-1e-9,1500),1/8]
mn=[9]*5
for m in np.r_[1+np.geomspace(1e-6,1,300),2]:
    f=forms(m,R,0*R); mn[0]=min(mn[0],(f[0]/(m-1)**2/R).min()); mn[1]=min(mn[1],f[1].min())
mnA=mn; print('1<m<=2: min E1/((m-1)^2R)',mn[0],'min E2',mn[1],' E2 at m=2,R=1/8:',forms(2,1/8,0)[1])
mn=[9e9]*4; e2neg=0
for m in 2+np.r_[0,np.geomspace(1e-6,1e6,900)]:
    RR=np.r_[R,np.geomspace(1e-4,.9999,400)/m,1/m,1/(2*m-1) ,2/(3*m-1)]; RR=RR[RR<1]  # p=0, q=2p, q=3p boundaries
    G=(1+np.sqrt(m*RR))**2; f=forms(m,RR,G); e2neg=min(e2neg,f[1].min())
    for i,j in ((0,0),(1,2),(2,3),(3,4)): mn[i]=min(mn[i],(f[j]/(RR if i==0 else 1)).min())
    for k in (1.01,2,10,1e3): f=forms(m,RR,G*k); mn[2]=min(mn[2],f[3].min()); mn[3]=min(mn[3],f[4].min())
print('m>=2: min E1/R, A1+vA2, B1, B2 on J:',mn,'; E2 does go negative:',e2neg)
# search: number of sign changes of ln Phi
def count(b2,la1,la2,lp,t):
    h1=np.exp(la1+t);h2=np.exp(la2+b2*t);L=lp+h1-h2/b2
    A=np.logaddexp(0,-L)+la1+t; B=np.logaddexp(0,L)+np.log(b2)+la2+b2*t
    with np.errstate(divide='ignore'): F=np.logaddexp(A,B)-2*np.log(abs(h1-h2))
    assert not np.isnan(F).any(), "a value is not a number"
    s=np.sign(F); k=int((np.diff((s<0).astype(int))==1).sum()); return k,F
hist={};N=60000
best=9
for tr in range(N):
    b2=1+10**rng.uniform(-2.5,1.5); t0=rng.uniform(-2,8) if tr%2 else rng.uniform(0,4)
    # crossing of rates at t0: la1+t0=la2+b2 t0 ; choose t0=0 by shift, rate level l at crossing
    l=t0; la1=l;la2=l
    # put L-zero near a chosen time tc
    tc=rng.uniform(-3,3)/max(1,b2-1)**.5; lp=-(np.exp(la1+tc)-np.exp(la2+b2*tc)/b2)+rng.normal()*2
    w=max(8,3/(b2-1)); t=np.linspace(-w-l,min(w,40),4001)
    k,F=count(b2,la1,la2,lp,t); hist[k]=hist.get(k,0)+1
print('two groups, falling stretches histogram',hist)
assert mnA[0] > 1.7 and mnA[1] > -1e-12 and forms(2, 1/8, 0)[1] == .0625, "5.2, 5.3"
assert min(mn) > .9 and e2neg < -1, "5.4"
assert max(hist) == 2 and hist[2] > 5000 and sum(hist.values()) == N, "more than two falling stretches, or too few cases"
print("referee_slopes_numeric: PASSED")
