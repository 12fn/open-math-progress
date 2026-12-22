# Rigorous (interval Taylor, a priori box [0,1]^2) check: e(center) < e on the whole boundary of the feasible triangle.
import sys
from multiprocessing import Pool
from mpmath import iv,mp
iv.dps=25; mp.dps=25
q=lambda a,b:iv.mpf(a)/b
r=(q(4,100),q(34,100));g=(q(1,1000),q(1,10));al=(q(3,1000),q(5,100));be=(q(11,100),q(3,10000))
ell=q(1,50); n0=(q(100,101),q(1,101))
def co(n,A,B,K):
    c=[[n[0]],[n[1]]]
    for k in range(K):
        S=[c[0][j]+c[1][j] for j in range(k+1)];new=[]
        for i in(0,1):
            s=c[i][0]*S[k]
            for j in range(1,k+1): s+=c[i][j]*S[k-j]
            v=(r[i]-g[i]-A[i])*c[i][k]-r[i]*s+g[1-i]*c[1-i][k]
            if k:v-=B[i]*c[i][k-1]
            new.append(v/(k+1))
        c[0].append(new[0]);c[1].append(new[1])
    return c
U=iv.mpf([0,1])
def leg(n,D,h,st,K=7):
    a=D/ell if D is not None else iv.mpf(0); hs=h/st
    for t in range(st):
        s=hs*t;B=[2*be[i]*a**2 for i in(0,1)];A=[al[i]*a+B[i]*s for i in(0,1)]
        c=co(n,A,B,K);A2=[al[i]*a+B[i]*(s+hs*U) for i in(0,1)];R=co([U,U],A2,B,K+1)
        new=[]
        for i in(0,1):
            v=c[i][K]
            for k in range(K-1,-1,-1): v=v*hs+c[i][k]
            new.append(v+R[i][K+1]*hs**(K+1))
        n=new
    return n
def e(x,y):
    n=leg(n0,x,ell,10);n=leg(n,None,1-ell,4);n=leg(n,y,ell,10);n=leg(n,None,1-ell,4);return n[1]
def job(a):
    k,i,n=a;t0=q(3*i,n);t=t0+q(3,n)*U
    if k==2:  # x+y=3: treat y as its own interval
        v=e(t,3-t)
    else: v=e(iv.mpf(0),t) if k==0 else e(t,iv.mpf(0))
    return k,i,mp.mpf(v.a),mp.mpf(v.b-v.a)
if __name__=='__main__':
    cx,cy=q(int(sys.argv[1]),1000),q(int(sys.argv[2]),1000);n=int(sys.argv[3])
    c=e(cx,cy);print('e(center) in',c)
    with Pool(6) as p: res=p.map(job,[(k,i,n) for k in range(3) for i in range(n)],chunksize=20)
    for k,name in enumerate(('D1=0','D2=0','D1+D2=3')):
        v=[z for z in res if z[0]==k];print(name,'boxes',len(v),'lower bound',mp.nstr(min(z[2] for z in v),10),'max width',mp.nstr(max(z[3] for z in v),3))
    lo=min(z[2] for z in res);print('certified gap',lo-mp.mpf(c.b), 'OK' if lo>c.b else 'FAIL')
