"""Exact check of the any-n energy step in proof.md section 5b, on trajectories of the event-by-event simulator.
(1) energy identity on real trajectories; (2) window bound  sum_{k<=K} z_i(k)^2 <= M_i * A(0..K+n),
with a hill climb that aims at making the quotient as large as possible; (3) the resulting criterion on examples."""
import sys, random
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as F
from check_model import one_item, rnd, settles, schur
def run(v,x,N):
    n=len(v); r=[F(a)/v[-1] for a in v]; Q=[];Sg=[];Z=[]
    for k in range(N):
        q=[x[i+1]-x[i] for i in range(n-1)]+[1-x[-1]]; t,y=one_item(v,x); T=t*v[-1]; assert T==q[-1]
        s=[F(0)]+[x[i]+r[i]*T-y[i] for i in range(n)]; assert s[n]==0 and min(s)>=0
        sg=[s[i]-s[i+1] for i in range(n)]; z=[q[i]-r[i]*T for i in range(n)]
        xn=(F(0),)+tuple(y[:-1]); qn=[xn[i+1]-xn[i] for i in range(n-1)]+[1-xn[-1]]
        E=sum(a*a/b for a,b in zip(q,r)); En=sum(a*a/b for a,b in zip(qn,r))
        assert En==E-sum((1/r[i]-1/r[i+1])*z[i]**2 for i in range(n-1))-sum(sg[i]**2/r[i] for i in range(n))-2*sum(s[i]*qn[i-1]/r[i-1] for i in range(1,n))
        Z.append(z);Sg.append(sg);x=xn
    return r,Z,Sg
def consts(r):
    n=len(r); M=[]
    for i in range(1,n-1):                                # worker i = 1..n-2
        R=sum(r[i:n-1]); M.append((1+R)**2*r[n-2]/(1-r[n-2])+R*R+R)
    return M
def crit(v):
    r=[F(a)/v[-1] for a in v]
    if r[-2]>=1: return None
    return sum((1/r[i]-1/r[i-1])*m for i,m in enumerate(consts(r),1) if r[i-1]>r[i])
def quot(v,x,K):
    n=len(v); r,Z,Sg=run(v,x,K+n+1)
    A=sum((1/r[n-2]-1)*z[n-2]**2 for z in Z)+sum(sg[j]**2/r[j] for sg in Sg for j in range(n))
    if A==0: return [F(0)]
    return [sum(Z[k][i]**2 for k in range(K+1))/(m*A) for i,m in enumerate(consts(r))]
if __name__=='__main__':
    random.seed(7); best={}; tot=0
    for n in (3,4,5,6):
        b=F(0)
        for rs in range(12):
            v=[random.randint(1,60) for _ in range(n-1)]; v.append(max(v[-1]+1,random.randint(1,60))); x=rnd(n); K=random.randint(0,4)
            cur=max(quot(v,x,K))
            for _ in range(120):
                w=[max(1,a+random.choice((-6,-1,0,0,1,6))) for a in v]
                if w[-2]>=w[-1]: continue
                y=tuple([F(0)]+sorted(min(F(1),max(F(0),c+F(random.randint(-6,6),60))) for c in x[1:]))
                q=max(quot(w,y,K)); tot+=1; assert q<=1
                if q>=cur: v,x,cur=w,y,q
            b=max(b,cur)
        best[n]=float(b)
    assert tot>5000 and all(q>.5 for q in best.values()),(tot,best)       # the attack really came near the bound
    print('window bound: never broken in',tot,'aimed exact runs; largest quotient reached',best)
    # criterion: left side of (7) and sum of the first n-1 speeds over v_n, compared with the values printed here and in proof.md
    printed=[([51,50,80,100],'0.947','1.81',True),([14,2,1,20],'3.180','0.85',False),([14,10,10,1000],'0.883','0.03',True),([41,40,60,70,100],'1.317','2.11',False),([31,30,40,39,80,100],'5.576','2.20',False)]
    ran=[]
    for v,want,wsum,holds in printed:
        c=crit(v); print(v,'left side of (7) = %.3f'%float(c),' sum of the others / last = %.2f'%(sum(v[:-1])/v[-1]))
        assert '%.3f'%float(c)==want and '%.2f'%(sum(v[:-1])/v[-1])==wsum
        if c<1: assert schur(v) and settles(v,rnd(len(v))) is not None; ran.append(v)
    assert ran==[v for v,_,_,holds in printed if holds]      # the condition was applied with the right bound
    m=0;h=0
    for _ in range(20000):
        n=random.randint(3,6); v=[random.randint(1,40) for _ in range(n)]; c=crit(v)
        if c is not None and c<1:
            h+=1; assert schur(v)
            if h%25==0: assert settles(v,rnd(n)) is not None; m+=1
    assert h>500 and m>20,(h,m)
    print('criterion held for',h,'random lines; all pass the exact root test;',m,'of them were run to balance')
