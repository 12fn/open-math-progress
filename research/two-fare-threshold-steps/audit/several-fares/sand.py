# independent check of ul<=u<=ub (Theorem E) with the constants of the text
import sys, math, subprocess
from decimal import Decimal as Dc, getcontext
import numpy as np
from scipy.special import gammaln
getcontext().prec=110
def lp(k,m): return -m+k*np.log(m)-gammaln(k+1)
name=sys.argv[1]; lam=eval(sys.argv[2]); pr=eval(sys.argv[3]); N=int(sys.argv[4]); r=sys.argv[5]; k=len(lam)
L=[0]+list(np.cumsum(lam)); a={j:lam[j-1]/math.log(L[j]/L[j-1]) for j in range(2,k+1)}
tmax=1.15*N/a[2]
times=sorted(set([0]+[max(1,round(16*tmax*(i/60)**1.5)) for i in range(1,61)]))
cmd=['./dp5',str(N),r,'2',str(k)]+[str(int(2*x)) for x in lam]+['2']+[str(int(2*x)) for x in pr]+[str(t) for t in times]
out=subprocess.run(cmd,capture_output=True,text=True); print(out.stderr.strip())
T={j:[0.]*(N+1) for j in range(1,k+2)}; T[1]=[0.]+[math.inf]*N; TD={}
D={t/16:[None]*(N+1) for t in times}
for l in out.stdout.split('\n'):
    z=l.split()
    if not z: continue
    if z[0]=='T': T[int(z[1])][int(z[2])]=float(z[3])
    else: D[float(z[1])][int(z[2])]=Dc(z[3])
def S1(nu,s,y):
    i=np.arange(1,int(6*(nu+20)/(y-1))+200); return float(np.sum((nu-s)/(s+i)*np.exp(lp(nu+i,y*(s+i)))))
def S2(mu,n,x):
    i=np.arange(0,int(6*(mu+20)/(1-x))+200); return float(np.sum((mu-n)/(mu+i)*np.exp(lp(n+i,x*(mu+i)))))
par={}
for j in range(2,k+1):
    x=L[j-1]/a[j];y=L[j]/a[j];rho=x*math.exp(1-x); par[j]=dict(x=x,y=y,rho=rho,gp=pr[j-1]-(pr[j] if j<k else 0),gm=pr[j-2]-pr[j-1],d=pr[0]-pr[j-1])
lu={k+1:1}
for j in range(k,1,-1):
    q=par[j]; kap=0 if j==k else L[j]/a[j+1]; assert kap<1
    sg=min(S1(nu,s*kap*nu/q['y'],q['y']) for nu in list(range(1,60))+[100,200,400,1000] for s in np.linspace(0,1,11))*.99
    need=(q['gp']/q['gm'])*(L[j]/L[j-1])*q['rho']/(sg*(1-q['rho'])); lu[j]=max(1,lu[j+1],math.ceil(need**2/(2*math.pi))); q['sg']=sg; q['kap']=kap
ll={1:0}
for j in range(2,k+1):
    q=par[j]; kp=.5 if j==2 else max(a[j-1]/L[j-1],.5); assert kp<1
    sg=min(S2(mu,n,q['x']) for mu in [1,1.3,1.7,2,2.5,3,4,5,7,10,14,20,30,50,80,120,200,400,1000] for n in sorted({min(int(kp*q['x']*mu),v) for v in list(range(0,12))+[int(f*kp*q['x']*mu) for f in np.linspace(0,1,12)]}))*.99
    need=(q['d']/q['gp'])*q['y']/(sg*(1-q['rho'])); ll[j]=max(1,math.ceil(2*ll[j-1]/q['x']),math.ceil(need**2/(2*math.pi))); q['sl']=sg; q['kp']=kp
bad=0;cnt=0;far=0;mu=9e9;ml=9e9
for j in range(2,k+1):
    q=par[j];x,y=q['x'],q['y'];A=a[j];l=lu[j];m=ll[j]; c2=math.sqrt(2*math.pi*l); d2=math.sqrt(2*math.pi*m)
    print('fare',j,'x %.4f y %.4f rho %.4f kap %.4f kap\' %.4f sigma %.4f sigma\' %.4f l_up %d l_low %d'%(x,y,q['rho'],q['kap'],q['kp'],q['sg'],q['sl'],l,m), 'range of T_n-delta n: %.3f %.3f'%(min(T[j][n]-n/A for n in range(1,N+1)),max(T[j][n]-n/A for n in range(1,N+1))))
    for n in range(1,N+1):
        assert T[j][n]<=(n+l)/A and T[j][n]>=(n-m)/A
    for t in D:
        at=A*t
        for n in range(N+1):
            if t<T[j+1][n]: continue
            u=float(Dc(str(pr[j-1]))-D[t][n])
            if at<=n+l:
                i=np.arange(1,int(40/(1-q['rho']))+100+int(3*(n+l+20)/(y-1))); ub=q['gp']/q['sg']*float(np.sum((n+l-at)/(at+i)*np.exp(lp(n+l+i,y*(at+i)))))
            else: ub=-q['gm']*c2*(1-(n+l)/at)*math.exp(lp(n+l,x*at))
            if at<=n-m: lo=q['gp']*d2/y*(n-m-at)/(at+m)*math.exp(lp(n,y*(at+m)))
            else:
                i=np.arange(0,int(40/(1-q['rho']))+100+int(3*(at+m)/(1-x))); lo=-q['d']/q['sl']*float(np.sum((at+m-n)/(at+m+i)*np.exp(lp(n+i,x*(at+m+i)))))
            e=1e-9*(abs(u)+1e-300); cnt+=1; far+=(u<-q['gm'])
            if not(lo<=u+e and u<=ub+e): bad+=1; print('VIOLATION',j,n,t,lo,u,ub)
            if ub<-q['gm']*(1+1e-9) or lo>q['gp']*(1+1e-9): bad+=1;print('AB',j,n,t)
            if n and t>=T[j-1][n] and lo>-q['d']*(1-1e-9): bad+=1;print("B'",j,n,t)
    # (A) at T^{j+1}_n
    for n in range(1,N+1):
        at=A*T[j+1][n]; i=np.arange(1,int(40/(1-q['rho']))+100+int(3*(n+l+20)/(y-1))); v=float(np.sum((n+l-at)/(at+i)*np.exp(lp(n+l+i,y*(at+i)))))/q['sg']; mu=min(mu,v)
        assert n+l-at>0 and v>=1
        if j>2:
            am=A*T[j-1][n]+m; i=np.arange(0,int(40/(1-q['rho']))+100+int(3*am/(1-x))); v=float(np.sum((am-n)/(am+i)*np.exp(lp(n+i,x*(am+i)))))/q['sl']; ml=min(ml,v); assert am>n and v>=1
print(name,'points',cnt,'with u<-g-:',far,'violations',bad,'min ub/g+ at left end %.4f'%mu,"min -ul/d at right end %.4f"%ml)
