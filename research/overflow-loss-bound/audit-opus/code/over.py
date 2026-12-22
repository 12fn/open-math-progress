from mpmath import mp,mpf,sqrt,pi,mpf
import random
mp.dps=60
K=2/sqrt(pi)
def dd(N,A):
    w=mpf(1);s=w;t=mpf(0)
    for i in range(1,N+1):
        w*=(N-i+1)/A;s+=w;t+=i*w
        if w<mpf(10)**-65*s: break
    return t/s
rho=[1+mpf(10)**k for k in (-6,-4,-3)]+[1+mpf(j)/100 for j in (1,2,3,5,7,10,15,20,30,40,50,70)]+[mpf(j) for j in (2,3,5,10,30,100,1000)]
bad=[];cnt=0;mx=0; w14=9;w15=9
for N in (1,2,3,4,5,6,7,8,10,12,15,17,20,30,50,100,300,1000):
    prev={}
    h=1/sqrt(mpf(N))
    for r in [mpf(1)]+rho:
        lam=N*r;A=lam;e=(lam-N)*h
        for G in range(1,(41 if N<=30 else 16)):
            d=dd(N,A); D=dd(N*G,G*lam); cnt+=1
            R=((G*lam-G*N)+D)/(G*((lam-N)+d)); 
            H=h/sqrt(mpf(G));s=e*sqrt(mpf(G)); u=(A-N)*h; q=1/(h*d); qH=1/(H*D)
            if not R<K: bad.append(('K',N,G,r))
            if N<=1 and G==2 and abs(R-1)>1e-50: bad.append(('N1',R))
            Dl=sqrt(pi/2)+2*H/3+mpf('.57')*s; w14=min(w14,qH-Dl)
            if G>=2:
                al=mpf('.865')+mpf('.24')*H if s<=.5 else 1
                T=sqrt(mpf(2))+.75*H+al*s; w15=min(w15,T-q/sqrt(mpf(G)))
            if r>1:
                s2=N*G*(r-1)**2
                if not 1/(1+1/s2)<=R<=1+1/s2: bad.append(('16',N,G,r))
            if N>=2:
                if G==2:
                    if not(R<1 and R>prev.get(2,0)): bad.append(('open1',N,float(r),R))
                    prev[2]=R
                if G>=3 and not R>1: bad.append(('open2',N,G,float(r),mp.nstr(R-1,5)))
            A=lam+(A-N+d)
print(cnt,'bad',bad[:10],len(bad),'min14',mp.nstr(w14,8),'min15',mp.nstr(w15,8))
