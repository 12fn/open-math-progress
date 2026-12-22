"""Rational interval proof for individual parameters. No external modules."""
from fractions import Fraction as Q
from math import isqrt

class I:
    def __init__(self,l,h=None):
        self.l,self.h = Q(l),Q(l if h is None else h)
        assert self.l<=self.h
    def __add__(self,o):
        o=iv(o)
        return I(self.l+o.l,self.h+o.h)
    __radd__=__add__
    def __neg__(self): return I(-self.h,-self.l)
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        o=iv(o)
        p=[x*y for x in (self.l,self.h) for y in (o.l,o.h)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def inv(self):
        assert self.l*self.h>0
        return I(1/self.h,1/self.l)
    def __truediv__(self,o): return self*iv(o).inv()
    def __rtruediv__(self,o): return o*self.inv()
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        r=I(1)
        for _ in range(n): r=r*self
        return r
    def root(self):
        k=10**25
        def f(x): return isqrt(x.numerator*k*k//x.denominator)
        return I(Q(f(self.l),k),Q(f(self.h)+1,k))
    def __repr__(self):
        def fmt(n): return ('-' if n<0 else '')+f'{abs(n)//10**10}.{abs(n)%10**10:010d}'
        return '['+fmt(self.l*10**10//1)+','+fmt(-((-self.h)*10**10//1))+']'
def iv(x): return x if isinstance(x,I) else I(x)
def prove(a,b,physical,l,r,stable=True):
    a,b,L,R=map(iv,(a,b,l,r))
    assert a.l>0 and b.l>0 and a.h**2<3
    if 3*a.h**2<1:
        assert b.l**2>1+a.h**2 and (a.h+b.h)**2<3
    else:
        assert 3*a.l**2>1 and b.h**2<1+a.l**2 and (a.l+b.l)**2>3
    t=(b-(1+a*a).root())/(I(3).root()-a-(1+a*a).root())
    if stable=='edge': assert Q('.9866')<t.l<=t.h<Q('.9867')
    elif stable:
        assert Q('.0001')<t.l<=t.h<Q('.011') and (8*a).h<I(3).root().l
    g=(1+a*a).root()**3
    h=(1+(a+b)**2).root()**3
    v=a*b*b*(g-8)*h/(4*g*(b**3-h))
    m=b*b*(a+b)*g*(h-8)/(4*h*(g-b**3))
    if stable=='edge': assert 0<m.l<=m.h<1<v.l
    else: assert 0<v.l<=v.h<1<m.l
    d,w=((b*v-2*a)/(2+v+m),Q(1,4)+v/h+m/g) if physical else (I(0),I(1))
    assert R.h < -a.h and w.l>0
    def force(y):
        return y-d-(2*(y+a)/(1+(y+a)**2).root()**3-v/(b-y)**2-m/y**2)/w
    fl,fr=force(L),force(R)
    assert fl.h<0<fr.l
    y=I(l,r)
    s=(1+(y+a)**2).root()
    Z=(2/s**3+v/(b-y)**3+m/(-y)**3)/w
    X=1-Z+6/(w*s**5)
    Y=2+Z-X
    B,C=4-X-Y,X*Y
    disc=B*B-4*C
    assert B.l>Q('.1') and C.l>0 and Y.l>0
    if stable=='edge':
        assert C.l>Q('.0009') and disc.l>Q('.006')
    elif stable:
        assert B.l>Q('.99') and C.l>Q('.028' if physical else '.0049') and disc.l>Q('.88')
    else: assert disc.h<0
    print('Newton' if physical else 'Printed','a',a,'b',b,'t',t,'y',y)
    print('v',v,'m4',m,'d',d,'w',w,'\nF(L)',fl,'F(R)',fr)
    print('X',X,'Y',Y,'B',B,'C',C,'disc',disc)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('run without optimization')
    prove('0.1','1.006',True,'-1.006078','-1.006076')
    prove('0.1','1.006',False,'-5.102711','-5.102710')
    prove('0.1','1.09',False,'-1.3914274','-1.3914272',False)
    prove('1.67735','1.9',False,'-3.4082290','-3.4082288',False)
    prove(I('.51073612794','.51073612796'),I('1.21999999999','1.22000000001'),False,'-.821190','-.821176','edge')

def offaxis():
    a,b=I('1.3'),I('1.62')
    assert 1<3*a.l**2<9 and a.l+b.l>0 and (a.l+b.l)**2>3 and b.h**2<1+a.l**2
    g=(1+a*a).root()**3
    h=(1+(a+b)**2).root()**3
    v=a*b*b*(g-8)*h/(4*g*(b**3-h))
    m=b*b*(a+b)*g*(h-8)/(4*h*(g-b**3))
    assert 0<v.l<=v.h<1<m.l
    d,w=(b*v-2*a)/(2+v+m),Q(1,4)+v/h+m/g
    col=2048*a/I(3).root()
    t=(b-(1+a*a).root())/(I(3).root()-a-(1+a*a).root())
    assert 1537<col.l<=col.h<1538 and Q('.0166')<t.l<=t.h<Q('.0167')
    def derivatives(x,y):
        fx,fy=x,y-d
        X,Y,U=I(1),I(1),I(0)
        for mass,dx,dy in [(1,x+1,y+a),(1,x-1,y+a),(v,x,y-b),(m,x,y)]:
            rr=dx**2+dy**2
            k=mass/(w*rr.root()**3)
            fx,fy=fx-k*dx,fy-k*dy
            X,Y,U=X+k*(3*dx**2/rr-1),Y+k*(3*dy**2/rr-1),U+3*k*dx*dy/rr
        return fx,fy,X,Y,U
    x,y=I('1.63174036732'),I('.13707412131')
    eps=Q('1e-7')
    pad=I(-eps,eps)
    f,g,*_=derivatives(x,y)
    _,_,X,Y,U=derivatives(x+pad,y+pad)
    A,H,J=I('.467'),I('-1.36'),I('14.82')
    assert (A*J-H*H).l>0
    def norm(u):return max(abs(u.l),abs(u.h))
    error=max(norm(A*f+H*g),norm(H*f+J*g))
    lip=max(norm(1-A*X-H*U)+norm(A*U+H*Y),norm(H*X+J*U)+norm(1-H*U-J*Y))
    B,C=4-X-Y,X*Y-U*U
    disc=B*B-4*C
    assert error<eps/10 and lip<Q('.01') and min(B.l,C.l,disc.l)>0
    print('Newton off axis',x+pad,y+pad,'v',v,'m4',m)
    print('error',I(error),'lip',I(lip),'B',B,'C',C,'disc',disc)
if __name__=='__main__': offaxis()
