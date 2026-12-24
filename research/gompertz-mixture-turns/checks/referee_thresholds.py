"""Section 4: the threshold 4.1 for many exponents a, its version for a population that starts at z_0, the bounds 4.2, and 4.3
exactly at its bound.
Written by the referee session; the assertions were added for this page."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("this program takes no arguments")
import numpy as np, sys
from math import *
rng=np.random.default_rng(11)
def D(p,th,a,z):
    e=np.log(p)[:,None]-np.outer(th,z); e-=e.max(0); w=np.exp(e); w/=w.sum(0)
    E=(w*th[:,None]).sum(0); V=(w*(th[:,None]-E)**2).sum(0); return z*V/E-a, E
def Psi(Y,a,t): return a*((t+1)/Y+2*t+1+t*Y)-log(Y)
def thr(a,t):
    Y=(1+sqrt(1+4*a*a*t*(t+1)))/(2*a*t); return Psi(Y,a,t),Y
bad=0
for _ in range(4000):
    rho=1+10**rng.uniform(-2,3); a=10**rng.uniform(-1.3,1); t=1/(rho-1); th=np.array([t,t+1]); L,Y=thr(a,t)
    zc=L+log(Y); z=zc*np.exp(np.linspace(-3,3,60001))
    for eps,want in ((1e-3,True),(-1e-3,False)):
        # log weights: use shifted form p1=1,p2=e^(L+eps)
        lp=np.array([0,L+eps]); e=lp[:,None]-np.outer(th,z); e-=e.max(0); w=np.exp(e); w/=w.sum(0)
        E=(w*th[:,None]).sum(0); V=w[0]*w[1]; bad+= bool((z*V/E>a).any())!=want
print('4.1 threshold +-0.001 in ln(p2/p1), 4000 random (rho,a): mismatches',bad)
for rho in (1.01,1.5,2,5,100): 
    t=1/(rho-1); print(' a=1 rho',rho,'closed form diff',thr(1,t)[0]+log(rho)-2*(rho+1)/(rho-1),'p2/p1 threshold log10',thr(1,t)[0]/log(10))
# start at z_0
bad41=bad; bad=0;c1=c2=0; far=0
for _ in range(20000):
    rho=1+10**rng.uniform(-1,2); t=1/(rho-1); L,Y=thr(1,t); z0=10**rng.uniform(-2,1.5); lq=rng.uniform(-3,3)+L-(z0 if rng.random()<.7 else 0)
    Y0=exp(-lq); pred= lq+z0 > (L if Y>=Y0 else Psi(Y0,1,t))
    z=z0+np.r_[0,np.geomspace(1e-7,200+50*t,6000)]; lp=np.array([0,lq+z0]); th=np.array([t,t+1]); e=lp[:,None]-np.outer(th,z); e-=e.max(0); w=np.exp(e); w/=w.sum(0)
    E=(w*th[:,None]).sum(0); G=(z*w[0]*w[1]/E-1).max()
    if abs(G)>1e-4 and (G>0)!=pred: print('  mismatch: margin to threshold',lq+z0-(L if Y>=Y0 else Psi(Y0,1,t)),'grid max of z Var/E - 1',G)
    assert isfinite(G)
    if abs(G)>1e-4: far+=1; bad+=(G>0)!=pred; c1+= pred!=(lq>L); c2+= pred!=(lq+z0>L)
print('age-0 start: rule with conversion mismatches',bad,'| using age-0 shares directly in 4.1 wrong in',c1,'| converted but untruncated 4.1 differs in',c2,'of 20000')
# 4.2
bad0=bad; bad=0; near=9e9;nearr=9e9;bad3=0;worst=-9;cl=0
for tr in range(60000):
    n=rng.integers(2,6); rho=1+10**rng.uniform(-1,2.5); th=np.sort(np.r_[1,rho,1+(rho-1)*rng.random(n-2)]); k=rho/(rho-1)
    z=np.geomspace(1e-3/(sqrt(rho)-1)**2,1e3/(sqrt(rho)-1)**2,1500)
    zz=(1+10**rng.uniform(-3,2))/(sqrt(rho)-1)**2; Et=1+(rho-1)*rng.random()**2 if tr%3 else (sqrt(rho) if tr%2 else 2*rho/(rho+1))
    # living shares at zz with mean near Et, mainly extremes
    w=np.full(n,1e-6); w[-1]=(Et-1)/(rho-1); w[0]=1-w[-1]
    lp=np.log(w)+(th)*zz; lp-=lp.max()
    e=lp[:,None]-np.outer(th,z); e-=e.max(0); w=np.exp(e); w/=w.sum(0); E=(w*th[:,None]).sum(0); V=(w*(th[:,None]-E)**2).sum(0); f=z*V/E>1+1e-9
    if f.any():
        m=(z[f]*(sqrt(rho)-1)**2).min(); r=((z*E)[f]*(rho-1)**2/4/rho).min(); bad+= m<1 or r<1; near=min(near,m); nearr=min(nearr,r)
    # 4.3 : put sum exactly at the bound with random split and check no fall; k from the bound
    s=rng.dirichlet(np.ones(n-1)*10**rng.uniform(-1.5,1)); s=np.maximum(s,1e-300)
    if tr%2: s=np.full(n-1,1e-300); s[rng.integers(n-1)]=1
    lp=np.r_[0,np.log(s*k)+1+k-np.log(th[1:])]; 
    e=lp[:,None]-np.outer(th-1,z); e-=e.max(0); w=np.exp(e); w/=w.sum(0); E=(w*th[:,None]).sum(0); V=(w*(th[:,None]-E)**2).sum(0); G=(z*V/E).max(); assert isfinite(G); worst=max(worst,G); bad3+=G>1+1e-9
print('4.2 violations',bad,'smallest z ratio at a fall',near,'smallest rate ratio',nearr)
print('4.3 at the bound: falls',bad3,'largest z Var/E seen (1 = fall)',worst)
g=[2+4/(r-1)-log(r/(r-1))-1-r/(r-1) for r in (1.01,1.1,2,10,1e3,1e6)]; print('n=2: ln(true threshold / 4.3 bound) for rho=1.01..1e6',g)
assert bad41 == 0, "4.1"
assert bad0 <= 2 and far > 19000, "start at z_0: more than the two known near misses (margin 0.001 and 0.0002, below the grid's resolution)"
assert c1 > 2000, "shares at the start used as shares at z = 0: the difference should matter"
assert bad == 0 and 1 <= near < 1.01 and 1 <= nearr < 1.001, "4.2"
assert bad3 == 0 and .99 < worst < 1, "4.3"
assert all(x > 0 for x in g) and abs(g[2]-2.3068528194) < 1e-9, "4.3 against 4.1"
print("referee_thresholds: PASSED")
