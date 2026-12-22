from core import *
import random
# examples (a)
def b14(S,K,M): return [0.0]+[M if k>=K else 0.0 for k in range(1,S+1)]
C=cov(b14(240,14,.01),240); x=np.array([4]*40+[2]*20+[0]*20+[-1]*160)
print('240: Q',x@C@x/(x@x),'lam',lam(C)); 
P=np.eye(240)-np.ones((240,240))/240; print('  contrast max',lam(P@C@P))
C=cov(b14(800,30,.01),800); x=np.array([1]*400+[-1]*400); print('800: Q',x@C@x/800,'lam',lam(C))
# (b) random coins
rng=np.random.default_rng(1); worst=0;mo=-9;mr=9
for it in range(6000):
    n=rng.integers(2,41); t=rng.integers(5)
    b=rng.random(n+1)
    if t==1: b=rng.integers(0,2,n+1).astype(float)
    if t==2: b=np.where(rng.random(n+1)<.5,0,b)
    if t==3: b=np.where(rng.random(n+1)<.2,1,b**4)
    if t==4: b=np.sort(b)
    b[0]=0
    # with b=1 keep higher levels arbitrary (unreachable)
    C=cov(list(b),int(n)); l=lam(C); worst=max(worst,l)
    mo=max(mo,(C-np.eye(n)).max()); mr=min(mr,C.sum(1).min())
print('random: max lam',worst,'max offdiag',mo,'min row sum',mr)
# check DP against exact rational and against enumeration
import itertools
for _ in range(20):
    n=9; bb=[Fr(0)]+[Fr(random.randint(0,6),6) for _ in range(n)]
    E=covF(lambda k:bb[k],n); C=cov([float(z) for z in bb],n)
    assert np.allclose(np.array(E,float),C,atol=1e-13)
    O=[[Fr(0)]*n for _ in range(n)]
    for T in itertools.product((1,-1),repeat=n):
        s=0;m=Fr(1)
        for e in T:
            bs=bb[abs(s)]*(0 if s==0 else 1 if s>0 else -1); m*=(1-e*bs)/2; s+=e
        if m:
            for i in range(n):
                for j in range(n): O[i][j]+=m*T[i]*T[j]
    assert O==E
print('DP = enumeration ok')
# (e)
b=[0]+[.9 if k%2 else 0 for k in range(1,13)]
bF=lambda k: Fr(9,10) if k%2 else Fr(0)
E=covF(bF,12); print('12:',sum((-1)**(i+j)*E[i][j] for i in range(12) for j in range(12))/12)
for M in (.1,.3,.5,.7,.9,.99):
    for n in range(2,3000):
        bb=[0]+[M if k%2 else 0 for k in range(1,min(n,200)+1)]
        if len(bb)-1<n: bb[-1]=1
        l=lam(cov(bb,n))
        if l>1+M+1e-12: print('odd-level M',M,'first n breaking',n,l); break
        if n>150: print('M',M,'none to 150',l); break
