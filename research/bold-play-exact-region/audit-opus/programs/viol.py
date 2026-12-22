# recompute flagged low-payout pairs with jump points as exact words, 120 digits; also same-seed exact parameters
from mpmath import mp, mpf
import heapq
mp.dps=120
def orb(b,r,w,x):
    a=mpf(0);m=mpf(1)
    while m>mpf(10)**-60:
        if x>=1: return a+m
        if x<=0: return a
        y=x/b
        if y>=1: a+=m*w; m*=1-w; x=(y-1)/r
        else: m*=w; x=y
    return a
def run(r,a,N,X0,Y0):
    r=mpf(r);a=mpf(a);w=1/(1+r);q=1-w;b=(1+a)*w
    h=[(-1.0,0,mpf(1),mpf(1))];k=0;pts=[]
    while h and len(pts)<N:
        m,_,x,v=heapq.heappop(h)
        if x<1: pts.append((x,v))
        k+=1;heapq.heappush(h,(m*float(w),k,b*x,w*v))
        y=b+r*b*x
        if y<1 and x<1: k+=1;heapq.heappush(h,(m*float(q),k,y,w+q*v))
    pts.sort(key=lambda t:t[0])
    e=mpf(10)**-100; e12=mpf(10)**-12
    near=lambda z:min(range(len(pts)),key=lambda i:abs(pts[i][0]-z))
    i,j=near(mpf(X0)),near(mpf(Y0))
    for ii in range(max(0,i-2),i+3):
        for jj in range(max(0,j-2),min(ii,j+2)+1):
            (x,vx),(y,vy)=pts[ii],pts[jj]; f=b*(x+r*y)
            ex=w*vx+q*vy-orb(b,r,w,f+e)
            print(mp.nstr(x,14),mp.nstr(y,14),"excess exact",mp.nstr(ex,8),"with eps1e-12",mp.nstr(w*vx+q*vy-orb(b,r,w,f+e12),8), "value err (carried-orbit)",mp.nstr(vx-orb(b,r,w,x+e),3))
    # best over a modest set, full precision
    S=pts[::max(1,len(pts)//130)]; best=max(((w*vx+q*vy-orb(b,r,w,b*(x+r*y)+e),x,y) for x,vx in S for y,vy in S if y<=x and b*(x+r*y)<1),key=lambda t:t[0])
    print("best sampled",[mp.nstr(t,8) for t in best])
run("0.04370423951","0.03458091397",1500,"0.0693190276","0.0693190276")
run("0.03463471745","0.03376051959",1500,"0.7668827446","0.281649704")
