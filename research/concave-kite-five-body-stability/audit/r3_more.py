import numpy as np, sys
from numpy import sqrt
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
def masses(a,b):
    c=a+b;h=(1+c*c)**1.5;g=(1+a*a)**1.5
    v=a*b*b*h*(g-8)/(4*g*(b**3-h));m=b*b*c*g*(h-8)/(4*h*(g-b**3));w=.25+v/h+m/g;d=(b*v-2*a)/(2+v+m);return v,m,w,d
def prim(a,b): return np.array([[-1,-a],[0,b],[1,-a],[0,0.]])
a,b=.1,1.006;v,m,w,d=masses(a,b);P=prim(a,b)-[0,d];M=np.array([1,v,1,m])
# 1. free inertial 5-body integration
def f(t,s):
    q=s[:10].reshape(5,2);A=np.zeros((5,2))
    for i in range(5):
        for k in range(4):
            if i!=k: e=q[k]-q[i];A[i]+=M[k]*e/np.hypot(*e)**3
    return np.r_[s[10:],A.ravel()]
W=sqrt(w);q=np.vstack([P,[0,-1.00607706073466-d]]);V=W*np.c_[-q[:,1],q[:,0]]
T=2*np.pi/W
s=solve_ivp(f,(0,2*T),np.r_[q.ravel(),V.ravel()],method='DOP853',rtol=1e-13,atol=1e-14).y[:,-1]
print('inertial 5-body, position error after 2 revolutions',np.abs(s[:10]-q.ravel()).max())
# 2. linear stability of the primaries themselves
def g4(q):
    A=np.zeros((4,2))
    for i in range(4):
        for k in range(4):
            if i!=k: e=q[k]-q[i];A[i]+=M[k]*e/np.hypot(*e)**3
    return A
J=np.zeros((16,16));J[:8,8:]=np.eye(8)
for j in range(8):
    dq=np.zeros(8);dq[j]=1e-5;J[8:,j]=((g4(P+dq.reshape(4,2))-g4(P-dq.reshape(4,2))).ravel()/2e-5)
J[8:,:8]+=w*np.eye(8)
for i in range(4): J[8+2*i,8+2*i+1]=2*W;J[8+2*i+1,8+2*i]=-2*W
E=np.linalg.eigvals(J)/W;print('primaries own eigenvalues / omega, max Re',E.real.max(),'\n',np.round(np.sort_complex(E),4))
# 3. perturbed test particle, primaries fixed in rotating frame, nonlinear
for nm,ww,dd,y0 in(('N',w,d,-1.00607706073466),('P',1,0,-5.10271059675539)):
    PP=prim(a,b)
    def r(t,s):
        x=s[:2];e=x-PP;R=np.hypot(e[:,0],e[:,1]);G=x-[0,dd]-(M/ww/R**3)@e
        return [s[2],s[3],G[0]+2*s[3],G[1]-2*s[2]]
    s=solve_ivp(r,(0,2000),[1e-4,y0+1e-4,0,0],method='DOP853',rtol=1e-11,atol=1e-13,max_step=1).y
    print(nm,'tau=2000 max displacement from start 1.4e-4:',np.abs(s[:2]-np.array([[0],[y0]])).max())
# 4. eq (20) and P band at a=0.1
def Phi(y,a,b): 
    v,m,_,_=masses(a,b);return -2*(a+y)/((a+y)**2+1)**1.5+v/(b-y)**2+m/y**2+y
print('Phi1c(-6) at (0.1,1.006)',Phi(-6,.1,1.006),' at (0.1,1.09), y=-2',Phi(-2,.1,1.09))
r=sqrt(1.01);
for t in (.0016145706,.005,.01,.015,.02,.022,.0235,.024):
    bb=r+t*(sqrt(3)-.1-r);v,m,_,_=masses(.1,bb);y=brentq(lambda y:Phi(y,.1,bb),-60,-.11);s=sqrt(1+(y+.1)**2);Z=2/s**3+v/(bb-y)**3+m/-y**3;X=1-Z+6/s**5;Y=2+Z-X;B=2-Z;print('P a=.1 t=%.4f b=%.5f m=%.3f y=%.4f stable'%(t,bb,m,y),X*Y>0 and B>0 and B*B>4*X*Y)
def loadc(f): return np.loadtxt(f)
# 5. cross-check my cover against the author's columns.csv: overlap of my stable with their excluded, their stable with my excluded
col=np.loadtxt('../columns.csv',delimiter=',',skiprows=1)
for nm,N in(('N',1),('P',0)):
    me=np.loadtxt('cover_%s.txt'%nm); th=col[col[:,0]==N]; C=2048
    # sample points
    rng=np.random.default_rng(1); bad=0;cnt=[0]*9;S={}
    def their(A,t):
        z=th[(th[:,1]==int(A*C))&(th[:,3]<=t*1e12)&(th[:,4]>=t*1e12)]; return 2 if len(z)==0 else(1 if z[:,2].max()==1 else 3)
    ms=me[me[:,0]==1]; w1=(ms[:,2]-ms[:,1])*(ms[:,4]-ms[:,3])
    k=rng.choice(len(ms),4000,p=w1/w1.sum()); r1=[their(*(ms[i,1]+rng.random()*(ms[i,2]-ms[i,1]),ms[i,3]+rng.random()*(ms[i,4]-ms[i,3]))) for i in k]
    print(nm,'my stable -> theirs stable/excl/undec',[r1.count(x) for x in(1,2,3)])
    ts=th[th[:,2]==1];w2=ts[:,4]-ts[:,3];k=rng.choice(len(ts),4000,p=w2/w2.sum());r2=[]
    for i in k:
        A=(ts[i,1]+rng.random())/C;t=(ts[i,3]+rng.random()*w2[i])/1e12
        z=me[(me[:,1]<=A)&(me[:,2]>=A)&(me[:,3]<=t)&(me[:,4]>=t)];r2.append(2 if len(z)==0 else int(z[0,0]))
    print(nm,'their stable -> mine stable/excl/undec',[r2.count(x) for x in(1,2,3)])
    big=ms[ms[:,3]>.04];print(nm,'my stable boxes beyond t=.04:',len(big),big[:2])
    # uniform strips
    def strip(A1,t0,t1):
        x=me[(me[:,0]==3)&(me[:,1]<A1)&(me[:,4]>t0)&(me[:,3]<t1)];return len(x)
    print(nm,'undecided boxes of mine inside common strip',strip(.125,1e-4,.011),'; inside own strip',strip(1,*((0,.0028) if N else (.015,.019))),'; my non-excluded beyond exclusion', len(me[(me[:,4]>.018)]) if N else len(me[(me[:,4]>.029)&(me[:,3]<.8)]))
