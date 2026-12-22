"""INDEPENDENT high-precision solver: Taylor-series time stepping in colatitude at 38 digits,
event location by Newton, 2x2 Newton matching at the coast. Shares nothing with the claimant."""
import sys, json
from mpmath import mp, mpf, sin, cos, pi, acos, matrix, lu_solve, quad
mp.dps=38
A,B=mpf(203),mpf('2.09'); D=mpf('.208')*B; TC=3*pi/8; s0,s1=mpf('.523'),mpf('.716'); N=42
FACT=[mpf(1)]
for k in range(1,N+4): FACT.append(FACT[-1]*k)
def taylor(t0,y,dy,Q,f):
    sn,cs=sin(t0),cos(t0); S=[];C=[]
    for k in range(N+2):
        S.append([sn,cs,-sn,-cs][k%4]/FACT[k]); C.append([cs,-sn,-cs,sn][k%4]/FACT[k])
    # sin^2 = (1-cos 2t)/2
    s2,c2=sin(2*t0),cos(2*t0); q=[]
    for k in range(N+2):
        q.append(-[c2,-s2,-c2,s2][k%4]*mpf(2)**k/FACT[k]/2)
    q[0]+=mpf(1)/2
    r=[-Q*f*s1*v/D for v in q]; r[0]+=(A-Q*f*s0)/D
    a=[mpf(0)]*(N+3); a[0]=y; b=B/D
    if t0==0:
        for n in range(1,N+1):   # order n: (n+1)^2 a_{n+1} + known = rhs
            v=mpf(0)
            for k in range(1,n+1): v+=S[k]*(b*a[n-k]+r[n-k])
            for k in range(3,n+1,2): v-=S[k]*(n-k+2)*(n-k+1)*a[n-k+2]
            for k in range(2,n+1,2): v-=C[k]*(n-k+1)*a[n-k+1]
            a[n+1]=v/(n+1)**2
        return a
    a[1]=dy
    for n in range(0,N+1):
        v=mpf(0)
        for k in range(0,n+1): v+=S[k]*(b*a[n-k]+r[n-k])-C[k]*(n-k+1)*a[n-k+1]
        for k in range(1,n+1): v-=S[k]*(n-k+2)*(n-k+1)*a[n-k+2]
        a[n+2]=v/S[0]/((n+2)*(n+1))
    return a
def ev(a,h):
    v=d=mpf(0)
    for c in reversed(a): d=d*h+v; v=v*h+c
    return v,d
def shoot(t0,t1,y,dy,fw,fi,thr,Q,warm):
    """returns y,dy at t1, crossings [(t,slope)], pieces [(t0,h,coeffs,f)]"""
    X=[];P=[];t=t0;sg=1 if t1>t0 else -1
    while True:
        rad=min(t,pi-t) if t>0 else pi
        a=taylor(t,y,dy,Q,fw if warm else fi)
        H=min(rad/8,abs(t1-t)); M=80; hit=None; prev=mpf(0)
        for i in range(1,M+1):
            h=H*i/M; v=ev(a,sg*h)[0]-thr
            if (v<0) if warm else (v>0): hit=(prev,h);break
            prev=h
        if hit:
            lo,hi=hit
            for _ in range(12):
                m=(lo+hi)/2; v=ev(a,sg*m)[0]-thr
                if (v<0) if warm else (v>0): hi=m
                else: lo=m
            h=sg*(lo+hi)/2
            for _ in range(7):
                v,d=ev(a,h); h-=(v-thr)/d
            v,d=ev(a,h); P.append((t,h,a,warm)); t+=h; X.append((t,d)); y,dy=thr,d; warm=not warm; continue
        v,d=ev(a,sg*H); P.append((t,sg*H,a,warm)); t+=sg*H; y,dy=v,d
        if abs(t-t1)<mpf(10)**-33: return y,dy,X,P
def land(T0,Q): return shoot(pi/2,TC,T0,mpf(0),mpf('.7'),mpf('.4'),mpf(-1),Q,T0>-1)
def ocean(Tp,Q): return shoot(mpf(0),TC,Tp,mpf(0),mpf('.94'),mpf('.4'),mpf(-10),Q,Tp>-10)
def match(T0,Tp,Q):
    T0,Tp,Q=mpf(T0),mpf(Tp),mpf(Q); e=mpf(10)**-20
    for it in range(14):
        l,o=land(T0,Q),ocean(Tp,Q); F=matrix([l[0]-o[0],l[1]-o[1]])
        l2,o2=land(T0+e,Q),ocean(Tp+e,Q)
        J=matrix([[(l2[0]-l[0])/e,-(o2[0]-o[0])/e],[(l2[1]-l[1])/e,-(o2[1]-o[1])/e]])
        dx=lu_solve(J,-F); lim=max(abs(dx[0])/(abs(T0+1)/10),abs(dx[1])/mpf('.3'),1)
        T0+=dx[0]/lim; Tp+=dx[1]/lim
        if max(abs(dx[0]),abs(dx[1]))<mpf(10)**-26: break
    l,o=land(T0,Q),ocean(Tp,Q)
    return T0,Tp,l,o,max(abs(l[0]-o[0]),abs(l[1]-o[1]))
def means(l,o):
    """area-weighted mean and the paper's unweighted theta mean, by direct quadrature of T"""
    w=u=mpf(0)
    for t,h,a,_ in l[3]+o[3]:
        lo,hi=min(t,t+h),max(t,t+h)
        w+=quad(lambda x:ev(a,x-t)[0]*sin(x),[lo,hi],maxdegree=3); u+=quad(lambda x:ev(a,x-t)[0],[lo,hi],maxdegree=3)
    return w,u/(pi/2)
def signs(l,o):
    """smallest |T-threshold| slack with correct sign on 60 interior points of every piece"""
    ok=True
    for P,thr in((l[3],-1),(o[3],-10)):
        for t,h,a,warm in P:
            for i in range(1,60):
                v=ev(a,h*i/60)[0]-thr
                ok&=(v>0)==warm
    return ok
