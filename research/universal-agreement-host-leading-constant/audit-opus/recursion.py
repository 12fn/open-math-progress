# Exact finite inequalities of sections 2 and 4-6, in base-two logs. t = 2^h, mpmath for size.
from mpmath import mp, mpf, floor, ceil, log, nint
import math
mp.dps=60
L2=lambda x: log(x,2)
print("LOWER: (log2 N_D) * ln ln K *ln2/ (t^2 ln2^2)... = ratio with natural logs")
def lower(h):
    t=mpf(2)**h; F=L2(t+2); D=int(floor((t-3*h)/F)) if h<4000 else None
    # sum_i (t-log 2D-(i-1)F), minus at most D rounding bits
    S=D*(t-L2(2*mpf(D)))-mpf(D)*(D-1)/2*F
    lo=S-D
    c=(log(t)+log(log(mpf(2))))/(log(mpf(2))*t*t)
    minB=t-L2(2*mpf(D))-(D-1)*F
    return D,lo*c,S*c,minB
for h in [6,8,10,15,20,30,50,100,150]:
    D,a,b,m=lower(h); print(f"h={h:4d} D={D if D<1e9 else '%.2e'%D} ratio in [{float(a):.4f},{float(b):.4f}]  log2 min B_i={float(m):.1f}")
def exactlower(t):
    F=t+2;D=int((t-3*math.log2(t))//math.log2(F));K=1<<t;N=1;Bs=[];u=1;r=1
    for i in range(D):
        B=K//(2*D*F**i);assert B>=2
        N*=B;u+=(B-1)*r;r*=2+((B-1).bit_length());Bs.append(B)
        assert r<=F**(i+1)
    assert u<K
    return D,math.log2(N)
print("exact integers: t, D, log2 N_D, ratio")
for t in [20,50,100,200,400]:
    D,x=exactlower(t);print(t,D,round(x,1),round(x*math.log(t*math.log(2))/(t*t*math.log(2)),4))
def best(t):
    # best use of the same recursion (greedy: equal shares, actual F_i), all D
    K=1<<t;bestv=(0,0)
    for D in range(1,t):
        N=1;r=1;ok=True
        for i in range(D):
            B=K//(2*D*r)
            if B<2: ok=False;break
            N*=B;r*=2+((B-1).bit_length())
        if ok: bestv=max(bestv,(math.log2(N),D))
    return bestv
print("tuned D with true per-step F: t, log2 N, ratio")
for t in [20,50,100,200,400,800]:
    x,D=best(t);print(t,D,round(x,1),round(x*math.log(t*math.log(2))/(t*t*math.log(2)),4))
print("small-k sanity: largest N with A<k from the recursion vs n(4)=6,n(5)=11,n(6)=19")
from functools import lru_cache
def small(k):
    b=1;st=[(1,1,1)]
    while st:
        N,r,u=st.pop();b=max(b,N)
        for B in range(2,k+1):
            u2=u+(B-1)*r
            if u2<k: st.append((N*B,r*min(B,2+(B-1).bit_length()),u2))
    return b
for k in range(3,40): print((k,small(k)),end=" ")
print()
print("UPPER: check every numerical requirement at eta, then report size ratio")
def upper(h,eta,verbose=False):
    t=mpf(2)**h; e=mpf(eta); a=e**4
    b=floor(t**(1-2*e)); lb=L2(b); d=ceil(t/lb); dl=lb/(e*t); H=ceil(2*e*t); lC=a*t/8  # log2 C, +tiny
    s=ceil(e*d); w=ceil(3*a*d/e); n0=ceil(6/a); one=mpf(1)
    c={}
    c['w<s']=w<s
    c['rows']=H-1-e*t>=lC+1
    c['positions']=(1+10*e)*t-d*lb-2-e*t>lC+1
    c['index']=lC/L2(4*H)>=b**(1+a/e)-1
    c['shallow']=3/t<=a/2
    nm=2*e*d
    def P(n): return (n+2+3/e)*lb/t+3*(n+1)*dl/t   # log_K p
    c['p<=3eta']=P(nm)<=3*e
    c['p slope']=P(0)<=a/8 and P(nm)<=a*(nm+1)/8   # affine in n, so two endpoints suffice
    q=(2+3/e)*lb/t+(3*(nm+1)/t+a*d)*dl
    c['q']=q<=e
    c['13a']=3/t+a/8+1/t+5*e< 10*e
    c['13b']=(lC+1)/t+P(0)-a/2<-3/t and (lC+1)/t+3*e-3<-3/t
    c['wide1']=lC+1+2*t+2+e*t<4*t
    c['wide2']=lC+1+t-3*t<-3
    c['term']=n0+s+w<=nm
    c['full']=-a*d*t-3*d+w*e*t>0
    wide=(d/s+1)*w
    size=d*H+d*((1+10*e)*t+1)-d*(d+1)/2*lb+4*t*wide
    r=size*(log(t)+log(log(mpf(2))))/(log(mpf(2))*t*t)
    return c,r
mp.dps=80
for eta in ['0.0099','0.005','0.002','0.001']:
    # least h at which all requirements hold (search)
    for h in range(100,200001,100):
        mp.dps=int(h*0.302*1.05)+60 if h<20000 else int(h*0.302)+60
        c,r=upper(h,eta)
        if all(c.values()): break
    else: print(eta,'none',[k for k,v in c.items() if not v]);continue
    e=float(eta); lim=(0.5+12*e+12*e*e+12*e**3)/(1-2*e)
    print(f"eta={eta}: all requirements hold from about t=2^{h}; ratio there {float(r):.4f}; stated limit for this eta {lim:.4f}",flush=True)
