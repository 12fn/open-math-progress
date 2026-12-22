# Referee: validated interval Taylor integration of the treatment window; exact-formula gap; test of the one-day bounds
import random,sys
from mpmath import iv,mp
iv.dps=40; mp.dps=40
r=iv.mpf(1)/20; g=iv.mpf(29)/100
al=[iv.mpf(9)/10, iv.mpf(1)/1000]; be=[al[0]/3,al[1]/3]
def coeffs(n,rate,s0,K):
    # Taylor coeffs of n(s0+u); f_i = al_i*rate+2be_i rate^2 (s0+u)
    A=[al[i]*rate+2*be[i]*rate**2*s0 for i in (0,1)]; B=[2*be[i]*rate**2 for i in (0,1)]
    c=[[n[0]],[n[1]]]
    for k in range(K):
        S=[c[0][j]+c[1][j] for j in range(k+1)]
        new=[]
        for i in (0,1):
            quad=sum((c[i][j]*S[k-j] for j in range(k+1)),iv.mpf(0))
            v=(r-g-A[i])*c[i][k]-r*quad+g*c[1-i][k]
            if k: v-=B[i]*c[i][k-1]
            new.append(v/(k+1))
        for i in (0,1): c[i].append(new[i])
    return c
def window(n,D,l,steps,K=12):
    if D==0:
        return None
    rate=D/l; h=l/steps
    box=[iv.mpf([0,1]),iv.mpf([0,1])]
    n=list(n)
    for q in range(steps):
        s=h*q
        c=coeffs(n,rate,s,K)
        R=coeffs(box,rate,s+h*iv.mpf([0,1]),K+1)   # remainder coefficient on invariant box
        n=[sum((c[i][k]*h**k for k in range(K+1)),iv.mpf(0))+R[i][K+1]*h**(K+1) for i in (0,1)]
    return n
def gap(n,h):
    S=n[0]+n[1]; E=iv.exp(r*h); q=1/( (1-S)/E + S)
    m=iv.exp(-2*g*h)
    return [q*((1+m)/2*n[i]+(1-m)/2*n[1-i]) for i in (0,1)]
W=iv.mpf(1)/50
def L(i,D): return al[i]*D+be[i]*D*D
c1=(1-iv.exp(-2*g))/2; c49=(1-iv.exp(-2*g*(1-W)))/2
def low(n,D):
    if D: n=[iv.exp(-g*W-L(i,D))*n[i] for i in (0,1)]
    S=n[0]+n[1]; E=iv.exp(r*(1-W)) if D else iv.exp(r); q=E/(1+(E-1)*S); c=c49 if D else c1
    return [q*((1-c1)*n[i]+c*n[1-i]) for i in (0,1)]
def high(n,D):
    x=g*W
    y=[iv.exp(r*W)*((iv.exp(-L(i,D))+x*x/2)*n[i]+x*n[1-i]) for i in (0,1)]
    S=y[0]+y[1]; E=iv.exp(r); q=E/(1+(E-1)*S)
    return [q*((1-c49)*y[i]+c1*y[1-i]) for i in (0,1)],S
if __name__=='__main__':
    random.seed(5)
    states=[(.5,.5),(1e-6,1e-6),(1e-6,.999999),(.999999,1e-6),(1e-3,2e-3),(5e-4,1.7e-3),(.3,.7)]
    for _ in range(14):
        s=10**random.uniform(-4,0); p=random.random(); states.append((s*p,s*(1-p)))
    mlo=mhi=9; cnt=0; bad=0; skipped=0; wid=0
    for l in ('1/50','1/51','1/100','1/1000','1/1000000'):
        a,b=l.split('/'); ell=iv.mpf(int(a))/int(b)
        for st in states:
            n=[iv.mpf(repr(v)) for v in st]
            for D,kind in ((3,'lo'),(2,'hi'),(iv.mpf(3)/2,'hi')):
                y=gap(window(n,iv.mpf(D),ell,120),1-ell)
                wid=max(wid,float(y[0].delta),float(y[1].delta))
                if kind=='lo':
                    b_=low(n,D)
                    for i in (0,1):
                        ok= y[i].a>=b_[i].b; bad+=not ok; mlo=min(mlo,float((y[i].a/b_[i].b).a)-1)
                else:
                    b_,S=high(n,D)
                    if S.b>1: skipped+=1; continue
                    for i in (0,1):
                        ok= y[i].b<=b_[i].a; bad+=not ok; mhi=min(mhi,float((b_[i].a/y[i].b).a)-1)
                cnt+=1
    print('cases',cnt,'violations',bad,'skipped (y sum>1)',skipped,'min rel margin lower',mlo,'upper',mhi,'max width',wid)
