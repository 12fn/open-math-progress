import re
src=open('ref_mc.py').read()
i=src.index('N=600_000'); exec(src[:i])
import math
rng=np.random.default_rng(777)
s18=18**.5
J=lambda v:9*s18*(np.arctan(s18*(v-2/3))+s18*(v-2/3)/(1+18*(v-2/3)**2))
D=12+J(1.)-J(0.)
# tight box rejection
lo=np.array([0,-(8+6*2**.5),-1.]);hi=np.array([9.,0,9.]);bx=np.prod(hi-lo)
print('tight-box acceptance for P',D/9/bx,'trials/draw',9*bx/D)
t0=time.time();out=[];tot=0;k=0
while k<4_000_000:
    c=lo+(hi-lo)*rng.random((2_000_000,3));c=c[phys(c)];out.append(c);k+=len(c);tot+=2_000_000
R=np.concatenate(out);n=len(R);el=time.time()-t0
print('n',n,'us/accepted draw',el/n*1e6,'vol z',(n/tot*bx-D/9)/(D/9*math.sqrt(1/n)))
e=8*R[:,2]<=-3*R[:,1]
A=118.981586238961517
for nm,x,p in (('endpoint',e,12/D),('modified',mod(R),A/D),('c4>0',R[:,2]>0,(D-3)/D)):
    print(nm,x.mean(),p,'z',(x.mean()-p)/math.sqrt(p*(1-p)/n))
a,b,cc=R[:,0],-.75*R[:,1],2*R[:,2];r=R.sum(1)
m=np.where(e,a-2*b+cc,a-b*b/np.where(cc==0,1,cc));p=r-m
u=np.where(e,2*b/p,12+J(1.)-J(np.where(e,1.,b/np.where(cc==0,1,cc))))/D
C=np.c_[u,r**3,(p/r)**2]
print('KS u w h',[stats.kstest(C[:,j],'uniform').pvalue for j in range(3)])
print('chi2 16^3',stats.chisquare(np.histogramdd(C,bins=16,range=[(0,1)]*3)[0].ravel()).pvalue)
for d in (.03,.01,.003,.001):
    L=((u>12/D-d)&(u<=12/D)).sum();Rr=((u>12/D)&(u<12/D+d)).sum();ex=d*n;print('seam',d,'z left',(L-ex)/ex**.5,'z right',(Rr-ex)/ex**.5)
# Kipping's cone, Eqs 61-72
q=2**.5
def cone(n,Rad):
    ah,ar,at=rng.random((3,n));H=-4+10*q/3
    g2=Rad*ah**(1/3)*ar**.5*np.sin(2*np.pi*at);g3=Rad*ah**(1/3)*ar**.5*np.cos(2*np.pi*at);g4=H*ah**(1/3)
    return np.c_[(1.5+5*q)*g2-3*g3+(1+15/(2*q))*g4,(8/3-14*q)*g2+(2-28*q/3)*g4,(1.5+5*q)*g2+3*g3+(1+15/(2*q))*g4]
M=np.array([[(1.5+5*q),-3,(1+15/(2*q))],[(8/3-14*q),0,(2-28*q/3)],[(1.5+5*q),3,(1+15/(2*q))]])
Mi=np.linalg.inv(M);H=-4+10*q/3
print('check fwd', np.round(Mi*72*q,4)[0],(6*q-56),(-6*q-45))
for Rad in (.5,1/q):
    K=cone(4_000_000,Rad);g=R@Mi.T
    inn=(g[:,2]>0)&(g[:,2]<H)&(np.hypot(g[:,0],g[:,1])<Rad*g[:,2]/H)
    vol=math.pi*Rad**2*H/3*abs(np.linalg.det(M))
    print('cone R',Rad,'vol',vol,'validity P',phys(K).mean(),'validity A-G',mod(K).mean(),'completeness of P',inn.mean(),'of A-G',inn[mod(R)].mean())
    if Rad==.5:
        Kv=K[phys(K)]
        mu=np.array([0,.1,.2,.4,.6,.8])
        f=lambda c:1-c[:,[0]]*(1-mu)-c[:,[1]]*(1-mu**1.5)-c[:,[2]]*(1-mu**2)
        for nm,x in (('P',R[:2000000]),('cone',K[:2000000]),('cone&P',Kv[:2000000]),('A-G',R[mod(R)][:2000000])):
            I=f(x);print(nm,'mean c',x.mean(0).round(4),'sd',x.std(0).round(4),'mean I',I.mean(0).round(4),'sd I',I.std(0).round(4))
# grid test inflation: near-boundary points accepted by 10^3-grid but unphysical (interior min between nodes)
mu=np.linspace(0,1,1000);x=np.sqrt(mu)
c=lo+(hi-lo)*rng.random((40_000_000//8,3))
cnt=0;ph=0
for _ in range(8):
    c=lo+(hi-lo)*rng.random((5_000_000,3))
    near=(c[:,1]<0)&(c.sum(1)<1)&(c[:,0]>0)&(2*c[:,0]+3*c[:,1]+4*c[:,2]>0)&(8*c[:,2]>-3*c[:,1])&~(32*c[:,0]*c[:,2]>9*c[:,1]**2)&(32*c[:,0]*c[:,2]>8.9*c[:,1]**2)
    s=c[near]; ph+=phys(c).sum()
    if len(s):cnt+=((s[:,[0]]+1.5*s[:,[1]]*x+2*s[:,[2]]*mu).min(1)>0).sum()
print('grid false accepts per physical',cnt,ph)
