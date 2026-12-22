"""Exact certificate over Q(i): build E(S) in Gaussian integers, normalise to Q[S], count real roots by Sturm/isolation. Separated + deg E distinct real roots => all configurations real (conjugation swaps s and conj s)."""
import sys,time
from math import factorial
from fractions import Fraction as Fr
from sympy import Poly,symbols,ZZ
from math import gcd,lcm
class G:
    __slots__=('x','y')
    def __init__(s,x,y=0): s.x=x;s.y=y
    def __add__(a,b): return G(a.x+b.x,a.y+b.y)
    def __sub__(a,b): return G(a.x-b.x,a.y-b.y)
    def __mul__(a,b): return G(a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x)
    def zero(a): return a.x==0==a.y
    def div(a,b):
        n=b.x*b.x+b.y*b.y; p=a*G(b.x,-b.y); assert p.x%n==0==p.y%n; return G(p.x//n,p.y//n)
O=G(0);I=G(1)
def pw(a,k):
    r=I
    for _ in range(k): r=r*a
    return r
def res(h,q):   # h[k] coeff z^k nominal degree m; q=(c,b,a)
    c,b,a=q; m=len(h)-1
    if a.zero():
        s=O
        for i in range(m+1): s=s+h[i]*pw(c,i)*pw(O-b,m-i)
        return h[m]*s
    # a^(m-1) h = u+v z mod q
    u,v=h[m-1],h[m]           # h_m z + h_{m-1}, power 0
    ak=I
    for i in range(m-2,-1,-1):
        ak=ak*a
        u,v=ak*h[i]-c*v, a*u-b*v
    return (a*u*u-b*u*v+c*v*v).div(pw(a,m-1))
def interp1(vals):
    d=len(vals)-1; f=factorial(d); basis=[1]; out=[0]*(d+1); v=list(vals)
    for k in range(d+1):
        w=f//factorial(k)*v[0]
        for i,c in enumerate(basis): out[i]+=c*w
        v=[y-x for x,y in zip(v,v[1:])]
        basis=[0]+basis
        for i in range(len(basis)-1): basis[i]-=k*basis[i+1]
    assert all(o%f==0 for o in out); return [o//f for o in out]
def interp(V):
    a=interp1([g.x for g in V]);b=interp1([g.y for g in V]); return [G(x,y) for x,y in zip(a,b)]
def E(C,r,t):
    n=len(C)
    def quad(i,x):
        j=(i+1)%n;A=C[i]-C[j];B=G(A.x,-A.y); # F_i(x,z) in z
        # (A+x-z)(z(Bx+ri) - rj x) - t x z
        p=B*x+G(r[i]);q=G(-r[j])*x;e=A+x
        return (e*q, e*p-q-G(t[i])*x, O-p)
    def H(x):
        h=list(quad(0,x))
        for i in range(1,n-1):
            m=len(h)-1
            # need coefficients as quadratic in z (site i) for given y (site i+1)
            h=interp([res(h,quadback(i,G(y))) for y in range(2*m+1)])
        return res(h,quadback(n-1,x))
    def quadback(i,y): # F_i(z,y) as quadratic in z
        j=(i+1)%n;A=C[i]-C[j];B=G(A.x,-A.y)
        # (A-y+z)(z(By-rj)+ri y)-t z y
        e=A-y;p=B*y-G(r[j]);q=G(r[i])*y
        return (e*q,e*p+q-G(t[i])*y,p)
    R=interp([H(G(x)) for x in range(2**(n+1)+1)])
    assert R[0].zero() and R[1].zero() and R[-1].zero() and R[-2].zero()
    h=R[2:-2]; assert not h[0].zero() and not h[-1].zero()
    A=C[0]-C[1];B=G(A.x,-A.y);AB=(A*B).x
    V=[res(h,(A*G(r[0]),G(AB+r[0]-S),B)) for S in range(len(h))]
    e=interp(V); L=e[-1]; e=[c*G(L.x,-L.y) for c in e]; assert all(c.y==0 for c in e)
    e=[c.x for c in e]; g=0
    for c in e: g=gcd(g,c)
    return [c//g for c in e]
def report(name,C,r,t):
    t0=time.time(); e=E(C,r,t); N=2**(len(C)+1)-4
    p=Poly(e[::-1],symbols('S'),domain=ZZ); sq=p.gcd(p.diff()).degree()==0
    print(name,'deg',p.degree(),'expected',N,'squarefree',sq,'maxdigits',max(len(str(abs(c))) for c in e),round(time.time()-t0,1),'s',flush=True)
    print('   real roots (exact count)',p.count_roots(),round(time.time()-t0,1),'s',flush=True)
def dec(x,k): return int((Fr(str(x))*10**k))
T={3:([(0,0),(1,0),(-.775,.889)],[2.031,1.890,1.385],[1.087,1.449,2.204]),
4:([(0,0),(1,0),(1.017,-.998),(2.071,-1.056)],[2.196,1.952,1.703,2.186],[1.373,1.606,1.881,2.2]),
5:([(0,0),(1,0),(-1.101,-.0284),(-1.399,-2.088),(-2.201,-.442)],[1.888,2.221,2.131,2.099,1.946],[1.714,2.211,2.049,1.857,2.186])}
if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    w=sys.argv[1]
    if w=='paper':
        for n in (3,4,5):
            k=4 if n==5 else 3; p,d,l=T[n]
            report(f'paper table n={n}',[G(dec(x,k),dec(y,k)) for x,y in p],[dec(x,k)**2 for x in d],[dec(x,k)**2 for x in l])
    else:
        sys.path.insert(0,'../..'); import real_examples as re
        for n in map(int,sys.argv[2:]):
            D=re.DATA[n];k=10**21//10**6; C=[G(0,0)]
            for x,y in D[:-1]: C.append(C[-1]-G(x*k,y*k))
            t=[(x*x+y*y)*k*k+(10**10 if i==0 else 1) for i,(x,y) in enumerate(D)]
            report(f'author DATA n={n}',C,[10**42]*n,t)
