from big import *
# needs mpmath; imports big.py from the same folder
import random
from fractions import Fraction as F
from itertools import product
rng=random.Random(7)
# 0. V formula against the model (ratio form), rational d,f, small placements
def Vdef(v,f,d):
    t=F(0);M=sum(v)
    for y in product(*[range(s+1) for s in v]):
        w=1
        for s,a in zip(v,y): w*=comb(s,a)
        A=sum(y);t+=w*max([f**A*(1-f)**(M-A)]+[f**(A-a)*(1-f)**(M-A-s+a)*d**a*(1-d)**(s-a) for s,a in zip(v,y)])
    return t
for _ in range(60):
    M=rng.randint(1,8);v=[]
    while sum(v)<M: v.append(rng.randint(1,M-sum(v)))
    f=F(rng.randint(1,9),20);d=f+F(rng.randint(1,10),20)
    if d>=1: continue
    m=Mod(M,mpf(f.numerator)/f.denominator*sqrt(mpf(M)),S=8,d=mpf(d.numerator)/d.denominator)
    c=[0]*9
    for s in v: c[s]+=1
    x=Vdef(v,f,d);assert abs(m.V(c)-mpf(x.numerator)/x.denominator)<mpf(10)**-35
print('V formula ok')
def W(al,d,nu):
    p=1-d;L=mpf(0);x=mpf(1);S=max(al)
    for u in range(2,S+1): L+=al.get(u,0)*mpf(u-1)/2;x-=d*p**(u-2)*exp(-nu*nu*L)
    x-=p**(S-1)*exp(-nu*nu*L)
    return sum(a*sum(comb(s,j)*d**j*p**(s-j) for j in range(3,s+1))/s for s,a in al.items())+d*d/nu**2*x
wU=wL=mpf(1);n=0
for M in (3000,10**5,5*10**7,10**10):
  for d in (mpf('.72'),mpf('.3'),mpf('.95')):
    for nu in (mpf('.25'),mpf(1),mpf(3)):
      f=nu/sqrt(mpf(M))
      if f>.1: continue
      S=40;m=Mod(M,nu,S=S,d=d);p=1-d;th=nu*nu
      eU=d/(nu*sqrt(mpf(M)))+d*d/th*p*f/(d-f)+d*d*th/M*(3/(2*d**3)-1/d**2)
      for _ in range(12):
        c=[0]*(S+1);left=M
        for s in rng.sample(range(1,rng.choice([5,8,S+1])),4): k=rng.randint(0,left//s);k=k if rng.random()<.7 else min(k,rng.randint(0,2000));c[s]+=k;left-=k*s
        c[1]+=left
        if rng.random()<.6 and left: k=rng.choice([2,3,4]);c[1]-=left-left%k;c[k]+=left//k
        assert sum(i*x for i,x in enumerate(c))==M
        al={i:mpf(i*x)/M for i,x in enumerate(c) if x}
        g=(W(al,d,nu)+eU-m.V(c)/M)/eU;wU=min(wU,g);assert g>0;n+=1
      for _ in range(6):
        x=sorted([rng.random(),rng.random()]);al={2:mpf(x[0]),3:mpf(x[1])-mpf(x[0]),4:1-mpf(x[1])}
        c=[0]*(S+1)
        for s in al: c[s]=int(al[s]*M/s)
        c[1]=M-sum(i*x for i,x in enumerate(c)); assert 0<=c[1]<=8
        eL=2*d*d*f*sum(al[s]*(s-1)/2 for s in al)+nu**3/sqrt(mpf(M))*(al[3]/3+al[4])*(mpf(1)/2+mpf(9)/M)+mpf(3)/M
        g=(m.V(c)/M-W(al,d,nu)+eL)/eL;wL=min(wL,g);assert g>0;n+=1
print('Lemma 5, 6 hold at',n,'points; least slack as fraction of the error term: U',mp.nstr(wU,4),'L',mp.nstr(wL,4))
# single share for f=mu/M, fixed d (extension)
for d in ('.72','.3','.95'):
  for mu in (0.5,1,2,5):
    for M in (10**4,10**7):
      m=Mod(M,mpf(mu)/sqrt(mpf(M)),S=14,d=mpf(d));c=[0]*15;c[1]=M//2;c[3]=(M-M//2)//3;c[1]+=M-c[1]-3*c[3]
      v,c=climb(m,c);print(d,mu,M,'single share %.5f'%(c[1]/M),'pred %.5f'%min(1,.69314718/mu),c[1:],flush=True)
