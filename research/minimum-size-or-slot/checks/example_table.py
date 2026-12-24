"""The table in the README: k=1, phi=5, m=.6, xb=0, r=100, h=.05, no age limit. Shares no code with the other programs.
A rule is a list of fished length bands. All integrals are written as finite sums of exponentials in age and evaluated at 40 digits.
The best rule of the form leave, fish, leave, fish and the best single minimum size (at the full rate, and at any lower rate) are found by
direct maximisation over the food level and the sizes, with births = deaths solved for the last size. Exit code 1 if a printed number changes."""
import sys
if not __debug__: sys.exit("refuses to run under python -O")
from mpmath import mp,mpf,log,exp,findroot,inf
from scipy.optimize import minimize
mp.dps=40
k,phi,m,r,h=mpf(1),mpf(5),mpf('.6'),mpf(100),mpf('.05'); C3=(1,-3,3,-1); C2=(1,-2,1)
age=lambda x,f:-log(1-x/f)/k
def piece(co,u,a,b): # int_a^b e^{-(1+u)(t-a)} * sum co_j e^{-jkt} dt
    s=mpf(0)
    for j,c in enumerate(co):
        q=1+u+j*k; s+=c*exp(-j*k*a)*(1-(0 if b==inf else exp(-q*(b-a))))/q
    return s
def rule(f,ages,rate): # ages: switch ages, starting unfished; returns births per newborn times rf, and yield
    S=mpf(1); R=E=N=mpf(0); t=mpf(0); am=age(m,f); cuts=sorted(list(ages)+[am])+[inf]; on=False; ages=list(ages)
    for b in cuts:
        u=rate if on else mpf(0); E+=S*piece(C2,u,t,b)*f**2; c=S*piece(C3,u,t,b)*f**3
        if t>=am: R+=c
        N+=u*c
        if b in ages: on=not on
        if b!=inf: S*=exp(-(1+u)*(b-t)); t=b
    return r*f*R, (1-h*f/(1-f))/f*N/E
def close(f,head,rate,lo,hi=mpf(40)): # last switch age from births = deaths
    g=lambda c:rule(f,list(head)+[c],rate)[0]-1
    if g(lo)>0 or g(hi)<0: return None
    for _ in range(70):
        c=(lo+hi)/2
        if g(c)<0: lo=c
        else: hi=c
    return (lo+hi)/2
def four(v):
    f,x1,x2=map(mpf,v)
    if not(m<f<1/(1+h) and 0<x1<x2<f): return None
    a=[age(x1,f),age(x2,f)]; c=close(f,a,phi,a[1])
    return None if c is None else (rule(f,a+[c],phi)[1],f*(1-exp(-k*c)))
def one(v,rate=phi):
    f=mpf(v[0])
    if not m<f<1/(1+h): return None
    c=close(f,[],mpf(rate),mpf(0)); return None if c is None else (rule(f,[c],mpf(rate))[1],f*(1-exp(-k*c)))
cost=lambda F:lambda v:(lambda z:1. if z is None else -float(z[0]))(F(v))
def search(F,starts,steps):
    best=None
    for s in starts:
        z=minimize(cost(F),s,method='Nelder-Mead',options=dict(initial_simplex=[s]+[[t+(d if i==j else 0) for j,t in enumerate(s)] for i,d in enumerate(steps)],xatol=1e-8,fatol=1e-13,maxiter=400))
        if best is None or z.fun<best.fun: best=z
    return best
b4=search(four,[[.85,.42,.52],[.83,.35,.5],[.87,.45,.58]],[.01,.02,.02]); y4,x3=four(b4.x)
b1=search(one,[[f] for f in(.7,.8,.85,.9)],[.01]); y1,l1=one(b1.x)
def anyrate(v): return one([v[0]],v[1]) if 0<v[1]<=5 else None
bF=search(anyrate,[[.85,2.],[.82,1.],[.87,3.5]],[.01,.3]); yF,lF=anyrate(bF.x)   # one size, any constant rate up to the largest
print("best rule       : leave below %.4f, fish to %.4f, leave to %.4f, fish above; food level %.5f; yield %.7f"%(b4.x[1],b4.x[2],x3,b4.x[0],y4))
print("best single size: fish above %.4f; food level %.5f; yield %.7f"%(l1,b1.x[0],y1))
print("gain of the best rule over the best single size: %.2f percent"%(100*(y4/y1-1)))
print("one size at any constant rate up to 5: rate %.3f above %.4f; food level %.5f; yield %.7f; gain of the best rule %.2f percent"%(bF.x[1],lF,bF.x[0],yF,100*(y4/yF-1)))
assert .583719487<=y4<=.583719717
for got,want in zip((b4.x[1],b4.x[2],x3,b4.x[0]),(.41919,.52653,.71527,.84982)): assert abs(got-want)<3e-5,(got,want)
assert abs(y1-mpf('.5197732'))<2e-7 and abs(l1-mpf('.5944'))<6e-5 and y1<yF<y4
assert abs(yF-mpf('.5528804'))<2e-6 and abs(bF.x[1]-1.746)<.005 and abs(lF-mpf('.3956'))<1e-3
