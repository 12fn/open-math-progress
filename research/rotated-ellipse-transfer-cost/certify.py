"""Outward integer intervals. No third-party dependencies. Run after optimize.cpp."""
from fractions import Fraction as F
from math import isqrt, tan, pi
import csv

B = 10**36
class I:
    def __init__(self, x=0, *, ends=None):
        if ends is None:
            p = F(x)*B
            ends = (p//1, -(-p//1))
        self.l, self.h = ends
        assert self.l <= self.h
    def __add__(x,y):
        y = as_i(y)
        return I(ends=(x.l+y.l,x.h+y.h))
    __radd__ = __add__
    def __neg__(x):
        return I(ends=(-x.h,-x.l))
    def __sub__(x,y):
        return x + -y
    def __rsub__(x,y):
        return y + -x
    def __mul__(x,y):
        y = as_i(y)
        p = (x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h)
        return I(ends=(min(p)//B,-(-max(p)//B)))
    __rmul__ = __mul__
    def __truediv__(x,y):
        y = as_i(y)
        assert y.l > 0
        return x * I(ends=(B*B//y.h,-(-B*B//y.l)))
    def __rtruediv__(x,y):
        return as_i(y)/x
    def root(x):
        return I(ends=(isqrt(B*x.l),isqrt(B*x.h)+1))

def as_i(x):
    return x if isinstance(x,I) else I(x)

def atan_inv(n):
    # Alternating series, n >= 5. 1/(61 * 5**61) < 1/B.
    return I(sum(F((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(30)))+I(ends=(-1,1))

PI = 16*atan_inv(5)-4*atan_inv(239)
def trig(t):
    assert 0<=t.l<=t.h<=2*B
    def series(j):
        # Taylor through degree 49 or 48. 2**49/49! < 1/B.
        term = t if j else I(1)
        total = term
        for i in range(2+j,50,2):
            term = -term*t*t/(i*(i-1))
            total += term
        return total + I(ends=(-1,1))
    return series(0),series(1)

def circle(h):
    # Floating point is only a way to pick a rational number.
    u = F(h)
    return I((1-u*u)/(1+u*u)),I(2*u/(1+u*u))

def mag(x,y):
    return (x*x+y*y).root()

def replay(row,a,b):
    # Rational directions near the saved contacts. Use the saved U exactly.
    cm,sm = circle(tan((float(row['m'])-pi)/2))
    cm,sm = -cm,-sm
    c,s = circle(tan(float(row['d'])/2))
    U = I(row['U'])
    X,Y = cm*U,sm*U
    contacts = []
    for j in (-1,1):
        rx,ry = cm*c-j*sm*s,sm*c+j*cm*s
        tx,ty = -ry,rx
        sx,sy = -j*a,b
        q = 1+tx*sx+ty*sy
        contacts.append((tx,ty,sx,sy,q))
    q0,q1 = [r[-1] for r in contacts]
    V = (q1-q0)/(2*s)
    P = (q1+q0)/2-U*c
    X -= sm*V
    Y += cm*V
    assert P.l>mag(X,Y).h and row['sense']=='1'
    L = P.root()
    Sx,Sy = -Y/L,X/L
    total = I(0)
    for tx,ty,sx,sy,q in contacts:
        residual = L*L+L*(Sx*tx+Sy*ty)-q
        assert residual.l<=0<=residual.h and q.l>0
        total += mag(Sx-sx+(L-1)*tx,Sy-sy+(L-1)*ty)
    err = total/I(row['found'])-1
    assert max(-err.l,err.h)<B//10**6
    return total

def M(b):
    # Monotone in b. Evaluate at an upper endpoint. Bisect in v.
    b = I(ends=(b.h,b.h))
    l,h = -B,0
    for _ in range(84):
        mid = (l+h)//2
        v = I(ends=(mid,mid))
        f = b*b*v*v*v+3*b*v*v+(3+b*b)*v+2*b
        if f.h<0: l = mid
        elif f.l>0: h = mid
        else: break
    v = I(ends=(l,h))
    q = 1+b*v
    return (1+(1-v*v)*(2/q+1/(q*q))).root()

def show(n, up=False):
    k = -(-n*10**7//B) if up else n*10**7//B
    return '%d.%07d'%divmod(k,10**7)

def check(row,k):
    if k:
        x = I(F(2*k,k*k+1))
        a,b = x*x*x,I(F(k*k-1,k*k+1))
        e = mag(a,b)
    else:
        e = I({'0.8181818182':'9/11','0.9083969466':'119/131'}.get(row['e'],row['e']))
        c,s = trig(PI*I(row['deg'])/360)
        a,b = e*s,e*c
    assert a.l>0 and e.h<B
    gap = 1-a-b*b
    assert gap.l>0 or gap.h<0
    minus = gap.l>0
    assert int(row['minus_ok'])==minus
    root = (1-a if minus else 1+a).root()
    simple = 2*a*root/(1+root)
    got = replay(row,a,b)
    lower = max(B,(simple/got).l)
    upper = ''
    eps = simple/(2*(1-e))
    g = (1-b*b).root()
    if eps.h<B:
        bound = simple/(2*a)*M(b)/((1-eps)*(1-a/g))
        assert bound.h>=lower
        upper = show(max(B,bound.h),True)
    if k:
        # Exact rational substitution of the paper-proof construction.
        t = F(2*k,k*k+1)
        w = F(k*k-1,k*k+1)
        L = 1+t*t
        assert t*t+w*w==1 and 1/w<L and w*w+t**6<1
        for sign in (-1,1):
            assert L*L-L==1+(sign*t**3)*(sign*t)-w*w==t*t+t**4
            assert (L-1)*sign*t-sign*t**3==0
            assert 1/w-w-(L-1)*w==t**4/w
        U = 2*x*x*x*x/b
        assert got.h<U.l
        print(k,show((simple/U).l),show(lower),upper)
    return [k or '',row['e'],row['deg'],int(minus),show(lower),upper]

with open('bounds.csv','w',newline='') as out:
    writer = csv.writer(out,lineterminator='\n')
    writer.writerow(['k','e_label','degrees_label','minus_ok','ratio_lower','ratio_upper'])
    print('k  simple/construction (down)  ratio lower  upper')
    for f,n in [('path',7),('map',800)]:
        with open(f+'.csv') as data:
            rows = list(csv.DictReader(data))
        assert len(rows)==n
        for i,row in enumerate(rows):
            writer.writerow(check(row,[5,10,20,40,100,200,400][i] if f=='path' else 0))
        print(f,n,'verified')
