# Auditor's own rigorous enclosure (cylinder trace method, independent code).
import itertools, numpy as np, sys
from fractions import Fraction as Fr
sys.path.insert(0,'.')
from count488 import count

K = [[3,2],[2,1]]
def g_brute(w):
    # row states: each of w cyclic horizontal edges e_j between point j and j+1: 0 none,1 port at j, 2 port at j+1
    g=[0]*(1<<w)
    for st in itertools.product(range(3),repeat=w):
        s=0
        for j,x in enumerate(st):
            if x==1: s|=1<<j
            elif x==2: s|=1<<((j+1)%w)
        g[s]+=1
    return g

def applyK_int(x,w):
    x=list(x)
    for k in range(w):
        d=1<<k
        for i in range(0,len(x),2*d):
            for j in range(i,i+d):
                a,b=x[j],x[j+d]   # bit k: 0 at j, 1 at j+d
                x[j]=3*a+2*b; x[j+d]=2*a+b
    return x

def M_int(z,g,w):
    return applyK_int([gi*zi for gi,zi in zip(g,z)],w)

def M_float(z,g,w):
    y=(np.array(g,float)*z).reshape([2]*w)
    Kf=np.array(K,float)
    for ax in range(w):
        y=np.moveaxis(np.tensordot(Kf,y,axes=([1],[ax])),0,ax)
    return y.reshape(-1)

def perron(g,w,it=3000):
    z=np.ones(1<<w)
    for _ in range(it):
        y=M_float(z,g,w); z=y/np.max(y)
    return z

def ratios(w):
    g=g_brute(w)
    z=perron(g,w)
    zi=[max(1,int(round(v*1e15))) for v in z]
    y=M_int(zi,g,w)
    r=[Fr(a,b) for a,b in zip(y,zi)]
    return min(r),max(r)

# --- sanity: identities (2) on small cylinders, via geometric construction ---
from fractions import Fraction as F
def cyl(m,w):
    # m rows of octagons, w columns cyclic (x mod w)
    t1,t2=F(1,3),F(2,3); V={};E=set()
    def vid(p):
        p=(p[0]%w,p[1])
        if p not in V: V[p]=len(V)
        return V[p]
    for r in range(m):
        for c in range(w):
            x,y=c,r
            pts=[(x+t1,y),(x+t2,y),(x+1,y+t1),(x+1,y+t2),(x+t2,y+1),(x+t1,y+1),(x,y+t2),(x,y+t1)]
            ids=[vid(p) for p in pts]
            for k in range(8):
                a,b=ids[k],ids[(k+1)%8]; E.add((min(a,b),max(a,b)))
    return V,E
def Zmask(m,w):
    g=g_brute(w); x=[1]*(1<<w)
    # 1^t B^m 1 = sum_s g(s) (M^m 1)(s)
    for _ in range(m): x=M_int(x,g,w)
    return sum(gi*xi for gi,xi in zip(g,x))
if __name__=="__main__":
    for m,w in [(1,3),(2,3),(2,4),(3,4),(2,6),(3,5)]:
        V,E=cyl(m,w); print("cyl check",m,w,count(V,E),Zmask(m,w),flush=True)
    w1=int(sys.argv[1]); w2=w1+2
    _,a=ratios(w1); b,c=ratios(w2)
    print("a=",float(a)," b=",float(b)," c=",float(c))
    # eta^8 >= b/a ; eta^(4*w2) <= c
    D=10**13
    lo=0;hi=2*D
    while hi-lo>1:
        mid=(lo+hi)//2
        if Fr(mid,D)**8 <= b/a: lo=mid
        else: hi=mid
    L=Fr(lo,D)
    lo2=0;hi2=2*D
    while hi2-lo2>1:
        mid=(lo2+hi2)//2
        if Fr(mid,D)**(4*w2) >= c: hi2=mid
        else: lo2=mid
    U=Fr(hi2,D)
    print("L=",lo,"/1e13  U=",hi2,"/1e13  width",float(U-L))
    cl=Fr(1549560101335769447091537724760,10**30); cu=Fr(1549560101335769447091538174606,10**30)
    print("contains claimed interval:", L<=cl and cu<=U)
