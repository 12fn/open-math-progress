from mpmath import *
mp.dps=40
def dd(N,A):
    w=mpf(1);s=w;t=mpf(0)
    for i in range(1,N+1): w*=(N-i+1)/A;s+=w;t+=i*w
    return t/s,1/s   # idle mean, E(N,A)=w0/s
def Lam(N,A):
    d,E=dd(N,A); r=(N-d)/N
    return log(E*(1+d))-N*(log(r)+1-r), r
def invE(m,a):
    w=mpf(1);s=w
    for i in range(1,m+1):
        w*=(m-i+1)/a;s+=w
        if w<mpf(10)**-(mp.dps+5)*s:break
    return s
bad=[]
# shape on grid, sign changes
for N in list(range(1,16))+[20,40,100,300]:
    g=[Lam(N,mpf(N)*mpf(10)**(mpf(j)/25-3))[0] for j in range(0,151)]
    sc=sum(1 for i in range(150) if g[i]*g[i+1]<0); tu=sum(1 for i in range(1,150) if (g[i]-g[i-1])*(g[i+1]-g[i])<0)
    if sc!=(0 if N<=4 else 1) or tu>1 or g[-1]>=0: bad.append((N,sc,tu,g[-1]))
    if N>=5:
        lo,hi=mpf(N)/1000,mpf(N)*10
        while Lam(N,lo)[0]<=0: lo/=10
        for _ in range(110):
            mid=(lo+hi)/2
            if Lam(N,mid)[0]>0: lo=mid
            else: hi=mid
        print('N',N,'rho_N',nstr(Lam(N,lo)[1],14))
        if N in(5,6,8,20): 
            base=Lam(N,lo)[1]
            for f in (mpf('.9'),mpf(1),1+(1-base)*mpf('.3')/base):
                r=base*f; lam=N*r; out=[]
                # solve A
                a,b=lam,mpf(10)*N/(1-r)
                for _ in range(130):
                    c=(a+b)/2
                    if N-dd(N,c)[0]<lam:a=c
                    else:b=c
                As=a; d,E=dd(N,As); gam=E*(1+N-lam); bet=(r*exp(1-r))**N
                b0=dd(N,lam)[1]; M=N*(As-lam)/(lam*(1-gam))
                mp.dps=int(60-400*float(log10(min(gam,bet))))+0
                A=lam=N*r;
                for G in range(1,201):
                    dG,EG=dd(N,A); Bh=1-(N-dG)/lam
                    if G in(1,2,3,10,30,100,200):
                        B=1/invE(N*G,G*lam); R=B/Bh; out.append(nstr(R,5))
                        if G<=30:
                            up=b0*gam**(G-1)
                            if not(up*exp(-M)*(1-mpf(10)**-20)<=Bh<=up*(1+mpf(10)**-20)): bad.append(('Bh',N,r,G))
                            m=N*G
                            if not(bet**G/(e*sqrt(m))<=B<=bet**G/((1-r)*sqrt(m))): bad.append(('B',N,r,G))
                    A=lam+A*EG
                mp.dps=40
                print('   rho',nstr(r,8),'gam-bet',nstr(gam-bet,3),'R at G=1,2,3,10,30,100,200,400',out)
for N in (1,2,3,4):
    for r in (mpf('.1'),mpf('.5'),mpf('.95')):
        mp.dps=1200;lam=N*r;A=lam;o=[]
        for G in range(1,301):
            dG,EG=dd(N,A)
            if G in(2,10,100,300): o.append(nstr(1/invE(N*G,G*lam)/(1-(N-dG)/lam),5))
            A=lam+A*EG
        mp.dps=40; print(N,r,o)
# G=2 -> 0
for N in (10,100,1000,3000):
    mp.dps=1500 if N>300 else 100
    r=mpf('.5');lam=N*r;b0=1/invE(N,lam);A=lam+lam*b0
    d,E=dd(N,A);d0,_=dd(N,lam)
    Bh=1-(N-d)/lam; print(N,nstr(1/invE(2*N,2*lam)/Bh,5),'bound',nstr(e**2/((1-r)**2*sqrt(2*mpf(N))),5)); mp.dps=40
print('bad',bad)
