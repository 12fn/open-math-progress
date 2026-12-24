"""Theorem 4 (shoes-every-n.md, Section 10), checks from the definitions (floating point / exact fractions). Evidence, not proof."""
import sys, numpy as np, itertools
if not __debug__: sys.exit("Run this without -O: the checks are assert statements.")
from fractions import Fraction as Fr
rng=np.random.default_rng(5)
# 1. Y(path) by a direct Markov chain on (left has special, right has special, ordinary counts) against the corner formula and the maximum claim
def Ypath(path,s,b):
    q=1/(1+s);x=1-q; st={(0,0,0,0):Fr(1) if isinstance(s,Fr) else 1.0}; Y=0
    for side in path:
        new={}
        for (a,c,m,n),p in st.items():
            if side==0:
                if c: Y+=p*x*b**(m*n)
                else: new[(1,c,m,n)]=new.get((1,c,m,n),0)+p*x
                new[(a,c,m+1,n)]=new.get((a,c,m+1,n),0)+p*q
            else:
                if a: Y+=p*x*b**(m*n)
                else: new[(a,1,m,n)]=new.get((a,1,m,n),0)+p*x
                new[(a,c,m,n+1)]=new.get((a,c,m,n+1),0)+p*q
        st=new
    return Y
for s in (Fr(1),Fr(3,2),Fr(4)):
  for b in (Fr(0),Fr(1,3),Fr(9,10)):
    for n in (1,2,3,4):
      alt=Ypath([0,1]*n,s,b); m=max(Ypath(p,s,b) for p in set(itertools.permutations([0]*n+[1]*n))) if n<4 else max(Ypath([1 if i in c else 0 for i in range(2*n)],s,b) for c in itertools.combinations(range(2*n),n))
      assert m==alt,(s,b,n)
print("alternating order is best among all balanced orders, exact fractions: OK")
bad=0
for s in (Fr(1),Fr(21,20),Fr(3)):
  for bn in range(0,40):
    b=Fr(bn,40)
    for j in range(1,12):
      for i in range(j+1,16):
        y=b**i;z=b**j; bad+=(1-z)*((s+z)**i-z**i)<(1-y)*((s+y)**j-y**j)
print("corner inequality for s>=1, violations:",bad); assert bad==0
# 2. law of MM', E(N-MM')^+ against N F_K - C_K, S(N), and the tail/total formula
from scipy.special import gammaln
def pmf(r,n,q): return np.exp(gammaln(n+1)-gammaln(r+1)-gammaln(n-r+1)+r*np.log(q)+(n-r)*np.log1p(-q))   # binomial law
def law(s,K,cap):
    """For each k < K: P(U in step k) and E[MM'; step k]; and the law of min(MM',cap). MM'=k(l+r), r binomial."""
    q=1/(1+s);x=1-q;mass=np.zeros(K);mean=np.zeros(K);h=np.zeros(cap+1)
    for k in range(K):
        l=np.repeat(np.arange(k+1),k-np.arange(k+1)+1); r=np.concatenate([np.arange(k-m+1) for m in range(k+1)])   # 0<=r<=k-l
        p=x*x*q**(k+l)*pmf(r,k-l,q); v=k*(l+r)
        o=r<=k-1-l; p2=x*x*q**(k+l[o])*pmf(r[o],k-1-l[o],q)
        for vv,pp in ((v,p),(v[o],p2)): mass[k]+=pp.sum(); mean[k]+=(pp*vv).sum(); h+=np.bincount(np.minimum(vv,cap),pp,cap+1)
    return mass,mean,h
for s in (.05,.1,.3,.6,1.):
    K=int(36/np.log1p(s)); Nm=int((9/s)**2); mass,mean,h=law(s,K,Nm+1); q=1/(1+s);x=1-q
    kk=np.arange(K*1.);W=x*q**kk*kk*((kk+1)*q*(1-q**kk)+kk*(q-q**kk));F=(1-q**(kk+1))**2
    assert abs(mean-W).max()<1e-9 and abs(mass.cumsum()-F).max()<1e-10
    T=.5+(1+s)/(2+s)-1/(1+s)-s*s/2; assert abs(mean.sum()*s*s-(3-(1+s)/(2+s)+1/(1+s)))<1e-6
    Q=h[:Nm+1].cumsum();E=Q.cumsum()   # E[N-1]=E(N-MM')^+
    N=np.arange(1,Nm+2);S=((1-np.exp(-s*np.sqrt(N)))**2).cumsum();C=W.cumsum()
    L=np.array([(n*F[1:]-C[1:]).max() for n in N[:4000]])
    assert (E[:4000]-L).min()>-1e-9
    print("s",s,"min over N of (E(N-MM')^+ - S(N))/s^2",round(((E-S)/s**2).min(),4),"at N",N[(E-S).argmin()],"; at the end",round(E[-1]-S[-1],4),">= T/s^2 - tail",round(T/s**2-4*np.exp(-9)*10/s**2,4)); assert (E-S).min()>0
# 3. the inequality itself: Y from its series (law of Lemma S4(i) in proof.md) against quadrature of Ytilde
from scipy.integrate import quad
w=9
for e in (.02,.05,.1,.2,.4,.6,.8,.95,1.):
  for c in (.02,.1,.3,.6,1,1.5,2.2,3,5,8,20,60):
    s=c*e;q=1/(1+s);x=1-q;b=1-e*e;kk=np.arange(int(min(40/np.log1p(s),40/e))+3)*1.0
    with np.errstate(divide='ignore'):
      Bk=b**kk;A=(x+q*Bk)**kk-(q*Bk)**kk;A2=(x+q*b**kk)**(kk+1)-(q*b**kk)**(kk+1)
    # match on a left draw k+1: left k ordinary, right k draws with a special; on a right draw: right k ordinary, left k+1 draws with a special
    Y=(x*q**kk*(A+A2)).sum()
    Yt=quad(lambda t:2*c*(np.exp(-c*t)-np.exp(-2*c*t))*np.exp(-t*t),0,9,limit=300)[0]
    w=min(w,(Y-Yt)/min(1,Yt)/e**1)
    assert Y>Yt,(e,c,Y,Yt)
print("Y>Ytilde on the grid, smallest (Y-Ytilde)/(eps min(1,Ytilde)):",round(w,5))
