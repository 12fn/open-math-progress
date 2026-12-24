"""Theorem B: changes of sign of (lam'/lam) E - Var for four families of baselines, with random and structured mixtures; the
example that reaches the bound for n = 3..6; the exponents of the sharpness proof.
Written by the referee session; the assertions were added for this page."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("this program takes no arguments")
import numpy as np, sys
rng=np.random.default_rng(7)
def stats(p,th,z):
    e=np.log(p)[:,None]-np.outer(th,z); e-=e.max(0); w=np.exp(e); w/=w.sum(0)
    E=(w*th[:,None]).sum(0); V=(w*(th[:,None]-E)**2).sum(0); return E,V
def signs(p,th,phi,z):
    E,V=stats(p,th,z); D=phi(z)*E-V
    assert np.isfinite(D).all(), "a value is not a number"
    D=np.where(abs(D)<1e-11*(phi(z)*E+V),0,D); s=np.sign(D); s=s[s!=0]
    s=s[np.r_[True,s[1:]!=s[:-1]]]; return s
def base():
    k=rng.integers(4)
    if k==0: a=rng.choice([.1,.3,.5,1,2,4.]); return 'z^%g'%a,lambda z:a/z
    if k==1: b=10**rng.uniform(-3,4); return '1+bz',lambda z:b/(1+b*z)
    if k==2: s=10**rng.uniform(-4,3); return 'linear rate',lambda z:s/(1+2*s*z)
    a,B=rng.uniform(.2,3),10**rng.uniform(-3,3); return '(B+z)^a',lambda z:a/(B+z)
res={}; bad=0; Ntr=40000
for tr in range(Ntr):
    n=rng.integers(2,7)
    if tr%2: # structured: near geometric
        L=10**rng.uniform(.6,2.5); th=L**(np.arange(n)+rng.uniform(-.25,.25,n)); p=10**rng.uniform(-1.5,1.5,n)
    else: th=np.sort(10**rng.uniform(0,rng.uniform(.3,8),n)); p=10**rng.uniform(-3,rng.uniform(0,8),n)
    nm,phi=base(); 
    z=np.geomspace(1e-4/th[-1],3000/th[0]/min(1,(th[1]/th[0]-1)),6000)
    s=signs(p,th,phi,z); T=len(s)-1; fall=(s<0).sum()
    if T>2*(n-1) or fall>n-1: bad+=1
    k=(nm.split('^')[0],int(n)); r=res.setdefault(k,[0,0,0]); r[0]=max(r[0],T); r[1]=max(r[1],fall); r[2]+= (s[0]<0)
print('trials',Ntr,'violations of T<=2(n-1) or falls<=n-1:',bad)
for k in sorted(res): print(k,'max T',res[k][0],'max falls',res[k][1],'starts falling',res[k][2])
print('sharpness, theta=L^i, equal p'); reached=0; exps=0
for a in (.2,.5,1,2.5,5):
    for n in (3,4,5,6):
        for L in (5,10,30,100,1000,1e4,1e6,1e9):
            th=L**np.arange(n); s=signs(np.ones(n),th,lambda z:a/z,np.geomspace(1e-3/th[-1],1e4,40000))
            if len(s)-1==2*(n-1): print('a',a,'n',n,'first L in list with',2*(n-1),'turns:',L); reached+=1; break
        else: print('a',a,'n',n,'NOT reached, last',len(s)-1)
# exponents of the sharpness proof
import mpmath as mp
mp.mp.dps=60
for a in (.3,1,2.5):
    eta=min(1,1/a)/2
    for n in (4,):
        L=mp.mpf(10)**10
        r=lambda z:(z**a*sum(L**i*mp.exp(-L**i*z) for i in range(n))/sum(mp.exp(-L**i*z) for i in range(n)))
        for j in range(1,n):
            hi=r(L**-j); lo=r(L**(-j+eta)); 
            ok1,ok2=hi>=L**(-j*a+j)/(mp.e*n),lo<=3*mp.e*L**(-j*a+a*eta+j-1); assert ok1 and ok2, "exponents of the sharpness proof"; exps+=1
            print('a',a,'j',j,'peak exponent',mp.nstr(mp.log(hi,L),5),'claimed',j*(1-a),'| trough',mp.nstr(mp.log(lo,L),5),'claimed <=',-j*a+a*eta+j-1, '| bounds hold',ok1,ok2)
assert bad == 0, "Theorem B"
assert all(r[0] <= 2*(k[1]-1) and r[1] <= k[1]-1 for k, r in res.items()) and len(res) == 20, "Theorem B: table"
assert all(res['z', n][:2] == [2*(n-1), n-1] for n in range(2, 7)), "the search no longer reaches the bound for z^a"
assert reached == 20 and exps == 9, "sharp example"
print("referee_common: PASSED")
