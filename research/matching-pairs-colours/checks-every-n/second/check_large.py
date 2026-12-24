# Tests of the bounds for many colours (shoes-every-n.md, Sections 5 to 7) against exact finite sums for concrete distributions with many equal colours.
# usage: check_large.py path/to/driver
import sys,math,subprocess,numpy as np
if not __debug__: sys.exit("Run this without -O: the checks are assert statements.")
if len(sys.argv)!=2: sys.exit("usage: check_large.py path/to/driver")
rng=np.random.default_rng(3)
drv=subprocess.Popen([sys.argv[1]],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def ask(*a): drv.stdin.write(" ".join(repr(float(z)) if isinstance(z,(float,np.floating)) else str(z) for z in a)+"\n"); drv.stdin.flush(); return float(drv.stdout.readline())
bad=0
def chk(name,ok,info=""):
    global bad
    if not ok: bad+=1; print("VIOLATION",name,info)
def occ(N,K):
    """rows k=0..K of P(d different colours among k draws from N equal colours)"""
    P=np.zeros(min(N,K)+2); P[0]=1; d=np.arange(len(P)); yield P.copy()
    for k in range(K):
        Q=P*d/N; Q[1:]+=P[:-1]*(N-d[:-1])/N; P=Q; yield P.copy()
# 1. YU: Y_a for colour a=al*b, large colour xi*b, N equal ordinary colours with square sum b^2
for al,xi,b in [(1.5,0,.004),(1.2,.6,.004),(.6,1.2,.004),(.2,1.5,.004),(1,1,.01),(2.3,0,.01)]:
    a=al*b;x=xi*b;N=int((1-a-x)**2/b**2);z=b/math.sqrt(N);q=1-a;K=int(9/b); d=np.arange(min(N,K)+2)
    S=0; g=N*z; blank=1-a-x-g
    # words: j ordinary letters among k (rest blank or x). blank is < z, merge it into probability: handle by letters ordinary prob g, x, blank
    G=lambda w,k:(np.clip(1-w,0,1)**k)*(2-w)-(np.clip(q-w,0,1)**k)*(1+q-w)
    # ignore the blank (mass < z): it is added to the ordinary colours, which keeps b^2 up to a factor 1+O(1/N)
    z2=(1-a-x)/N; b2=z2*math.sqrt(N)
    if xi==0:
        for k,P in enumerate(occ(N,K)): S+=(1-a)**k*(P*G(d*z2,k)).sum()
    else:
        # chain with x: two rows (x not seen / seen)
        P0=np.zeros(min(N,K)+2);P1=P0.copy();P0[0]=1; o=1-a-x
        for k in range(K):
            S+=(P0*G(d*z2,k)).sum()+(P1*G(d*z2+x,k)).sum()
            st=lambda P:(lambda Q:(Q.__setitem__(slice(1,None),Q[1:]+P[:-1]*(N-d[:-1])/N*o),Q)[1])(P*d/N*o)
            P0,P1=st(P0),st(P1)+x*(P0+P1)
    val=a*S; lo=ask("YU",al*b/b2,xi*b/b2,b2*(1+1e-9),0); print(f"YU al={al} xi={xi} b={b}: true {val:.5f} bound {lo:.5f}"); chk("YU",lo<=val)
    lo2=ask("YU",al*b/b2,xi*b/b2,b2*(1+1e-9),1)*(al*b/b2)**2; chk("YU div",lo2<=val,(lo2,val))
# 2. Lemma L: 4th derivative bound; ordinary = u,v + N equal, compare second w-derivative of Y_0 (exact split into Q's) with the bound
import mpmath as mp
def T0(x,u,v,N,rest,K):
    """x sum_k (T_{k+1,k}+T_{kk}) by the law of (u seen, v seen, number of rest colours)"""
    q=1-x; z=rest/N; d=np.arange(min(N,K)+2); P=np.zeros((4,len(d)),dtype=np.longdouble); P[0,0]=1; add=np.array([0,u,v,u+v],dtype=np.longdouble)[:,None]; w=add+d*np.longdouble(z); S=np.longdouble(0)
    A=np.clip(1-w,0,1); C=np.clip(q-w,0,1); Ak=np.ones_like(w); Ck=np.ones_like(w)
    for k in range(K):
        S+=(P*(Ak*(1+A)-Ck*(1+C))).sum(); Ak*=A; Ck*=C
        Q=P*d/N*rest; Q[:,1:]+=P[:,:-1]*(N-d[:-1])/N*rest; Q[1]+=u*(P[0]+P[1]); Q[2]+=v*(P[0]+P[2]); Q[3]+=u*(P[2]+P[3])+v*(P[1]+P[3]); P=Q
    return x*S
for n,c,sp in [(60,1.5,.5),(200,1.3,.8),(400,1.56,.3),(400,2.0,1.5)]:
    x=c/(c+math.sqrt(n)); q=1-x; sg=2*q/n*1.2; e=(sp*q/n)**2/4*1.0; rest=q-sg; N=n-2; K=int(12*math.sqrt(n))
    f=lambda e:T0(x,sg/2+math.sqrt(e),sg/2-math.sqrt(e),N,rest,K); h=e*.4; D2=float((f(e+h)-2*f(e)+f(e-h))/np.longdouble(h)**2)
    u=sg/2+math.sqrt(e);v=sg/2-math.sqrt(e); B=u*u+v*v+rest**2/N; Bp=rest**2/N; r2=(u*u+v*v)/B; r=math.sqrt(r2); b=math.sqrt(B)
    s2=x*x+B; tot=0
    for k in range(K*2):
        kap=max(k-5,0)*b; H=((1-math.exp(-r*kap))/r)**2; tot+=math.exp(-(x/b*kap+r*kap+(1-r2)*H))*(4*(k+1)**4*(x+sg+2*(k+1)*Bp)+6*(k+1)**3)
    bound=x*tot/3; print(f"Lemma L n={n}: Y_ww {D2:.4g} bound {bound:.4g} needed below {8*x*x/s2**3:.4g}"); chk("Lemma L",D2<=bound)
# 3. Z for larger m: compare Zlow with a difference quotient of the exact Y_0 with one more colour of weight t
for m in (30,100):
    for c in (1.3,1.6,2.1):
        x=c/(c+math.sqrt(m)); K=int(20*math.sqrt(m)); q=1-x
        def F(t): return T0(x*(1-t),t,0.0,m,q*(1-t),K) if t>0 else T0(x,0.0,0.0,m,q,K)
        t=1e-5; der=float((-3*F(0)+4*F(t)-F(2*t))/(2*t)); Z=ask("Z",m,x); chk("Z",abs(-der-Z)<1e-5,(m,c,-der,Z)); print(f"Z m={m} c={c}: {-der:.6f} {Z:.6f}  Z sqrt(m)={Z*math.sqrt(m):.4f}")
print("ALL OK" if not bad else f"{bad} VIOLATIONS"); sys.exit(1 if bad else 0)
