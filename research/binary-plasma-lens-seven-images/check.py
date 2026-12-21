#!/usr/bin/env python3
"""Stand-alone exact verifier. Only standard Python. Coefficients in ascending order."""
import json
import sys
from fractions import Fraction
from pathlib import Path

def require(test, label):
    if not test:
        raise ValueError(label)

# Rational polynomials in four variables. No simplifier or CAS.
class Poly(dict):
    def __init__(self, arg=0):
        if type(arg) in (int,Fraction):
            arg = {(0,0,0,0):arg}
        super().__init__((k,n) for k,n in arg.items() if n)
    def __add__(self, other):
        c = dict(self)
        for k,n in Poly(other).items():
            c[k] = c.get(k,0)+n
        return Poly(c)
    __radd__ = __add__
    def __neg__(self):
        return Poly({k:-n for k,n in self.items()})
    def __sub__(self, other):
        return self + (-other)
    def __rsub__(self, other):
        return -self + other
    def __mul__(self, other):
        c = {}
        for (i,j,k,l),m in self.items():
            for (a,b,d,e),n in Poly(other).items():
                idx = i+a,j+b,k+d,l+e
                c[idx] = c.get(idx,0)+m*n
        return Poly(c)
    __rmul__ = __mul__
    def __pow__(self, n):
        ans = Poly(1)
        for _ in range(n):
            ans *= self
        return ans
    def diff(self, i):
        c = {}
        for e,m in self.items():
            if e[i]:
                c[tuple(a-(i==j) for j,a in enumerate(e))] = m*e[i]
        return Poly(c)

def critical(u,d):
    return (d**3 + 5928*d**2 + (-11856*u**2+206856*u-2190240)*d
            + 24336*u**3)

def verify_family(data,x,y,a,w):
    def K(u,d,A):
        low = u*u-4*(A-1)*(u-A)
        return (d**3+4*w*(w-1)*d**2+
                (8*w*u**2-4*w*w*(u*u+2*u+low))*d+16*w*w*u**3)
    # Differentiate before any change of variables.
    dp,dm=(x-a)**2+y**2+1,(x+a)**2+y**2+1
    d=dp*dm
    u=x**2+y**2+a**2+1
    X=x*d+w*((x-a)*dm+(x+a)*dp)
    Y=y*d+w*y*(dp+dm)
    require(X==x*(d+2*w*(u-2*a**2)) and Y==y*(d+2*w*u), 'family map')
    def j(n,i):
        return d*n.diff(i)-n*d.diff(i)
    require(j(X,0)*j(Y,1)-j(X,1)*j(Y,0)==d*K(u,d,a**2+1),'family determinant')
    # Reuse indeterminates with u=x and A=a+6.
    u,A=x,a+6
    j=A-1
    L=u**2-4*j*(u-A)
    Q=L**2+2*w*((3*u-2*A-2*j)*L-4*(u-A)*(u-2*j)**2)
    require(K(u,L,A)==(L+2*w*u)*Q and L-A*u==(u-A)*(u-4*j),'family horizontal')
    require(K(u,u**2,A)==u**2*(u**2+2*w*(u-2*j))*(u**2-2*w*u+4*A*w),'family vertical')
    require(K(4*A,(4*A)**2,A)==(4*A)**2*((4*A)**2+2*w*(4*A-2*j))*(16*A*A-4*A*w),
            'family threshold')
    # Use r = 3A/w. Compute (3A)^2*K(u,Au)/(u*w^2) by reversing powers.
    for r,key,lead in [(0,'disc0',9*A**2*(16-8*A)),(1,'disc1',A**2*(168-71*A))]:
        coeff=[Poly(0),Poly(0),Poly(0)]
        for (i,j,k,l),c in K(u,A*u,A).items():
            require(j==0 and 1<=i<=3 and 0<=l<=2,'separator degrees')
            coeff[i-1]+=c*a**k*(3*A)**l*r**(2-l)
        v=data[key]
        require(type(v) is list and len(v)==3 and all(type(t) is int and t>0 for t in v),key)
        disc=coeff[1]**2-4*coeff[0]*coeff[2]
        require(coeff[2]==lead and disc==-16*(81 if not r else 9)*A**6*
                sum(t*a**i for i,t in enumerate(v)),key+' discriminant')
    print("Family determinant, axes and discriminants OK")

def verify_strip(data,x,y,u,v):
    # x = 10/A and y = 10*w/A - 39. In normalized coordinates A becomes 1.
    from math import comb
    f=Fraction
    j=1-x*f(1,10)
    W=(39+y)*f(1,10)
    B=f(46,100)-y*f(1,20)
    C=f(51105,10000)-x*f(525,100000)+y*f(87,1000)
    def values(N,H):
        # v=N/H. Return r*H, a*H^3, m*H^3, Y*H^2
        r=N+2*W*H
        Y=r*r+C**2*N**2
        a=(N-H)*r**2+4*j*H*(N+W*H)**2-(B**2+C**2)*N**2*H
        m=4*j*N*(Y+W**2*r*H)
        return r,a,m,Y
    r,a,m,Y=values(v,1)
    Q=r**2*(u**2-(4*j+v)*u)+4*j*Y
    T=(u-v)*(r*u-4*j*W)**2-4*j*B**2*v**2*u
    require(r*T==(r*u+4*j*v)*Q+4*j*(a*r*u-m),'strip elimination')
    def positive(p,label):
        # Expand (1+X)^d(1+Y)^e p(X/(1+X),Y/(1+Y)).
        # Demand a positive term with y-index 0 even on x=1, y=0;
        # similarly at y=1. The box is open only at x=0.
        d=max(k[0] for k in p)
        e=max(k[1] for k in p)
        coeff=[[0]*(e+1) for i in range(d+1)]
        for (i,j,k,l),c in p.items():
            require(k==l==0,'strip variable')
            for a in range(i,d+1):
                for b in range(j,e+1):
                    coeff[a][b]+=c*comb(d-i,a-i)*comb(e-j,b-j)
        require(all(c>=0 for row in coeff for c in row)
                and coeff[d][0]>0 and coeff[d][e]>0,label)
        return (d,e)
    raw=data['strip']
    require(type(raw) is list and len(raw)==6 and all(type(t) is str for t in raw),'strip cuts')
    cuts=[(Poly(0),Poly(1)),(x*(5-x),25-10*x)]
    cuts.extend((Poly(f(t)),Poly(1)) for t in raw)
    deg=[]
    for i,(N,H) in enumerate(cuts):
        positive(H,'strip denominator')
        if i:
            n,h=cuts[i-1]
            positive(N*h-n*H,'strip order')
        r,a,m,Y=values(N,H)
        pol=m*m*H**2-(4*j*H+N)*m*a*r+4*j*Y*a**2
        deg.append(positive((-1)**i*pol,'strip sign '+str(i)))
    print('Uniform strip signs OK, bidegrees',deg)

def verify(data):
    x,y = Poly({(1,0,0,0):1}),Poly({(0,1,0,0):1})
    verify_family(data,x,y,Poly({(0,0,1,0):1}),Poly({(0,0,0,1):1}))
    verify_strip(data,x,y,Poly({(0,0,1,0):1}),Poly({(0,0,0,1):1}))
    u = x*x+y*y+10
    dp,dm = (x-3)**2+y*y+1,(x+3)**2+y*y+1
    d = dp*dm
    require(d==u**2-36*x*x, 'distance product')
    nx = x*d+39*(x-3)*dm+39*(x+3)*dp
    ny = y*d+39*y*dm+39*y*dp
    require(nx==x*(d+78*u-1404) and ny==y*(d+78*u), 'map')
    def J(n,i):
        return n.diff(i)*d-n*d.diff(i)
    require(J(nx,0)*J(ny,1)-J(nx,1)*J(ny,0)==d*critical(u,d), 'Jacobian')
    u,v = x,y
    L = u*u-36*u+360
    def q(t):
        return t**4-150*t**3+4980*t**2-48384*t+73440
    def g(t):
        return t**2+78*t-1404
    require(critical(u,u*u)==u**2*((u-39)**2+39)*g(u), 'vertical axis')
    require(critical(u,L)==(u+12)*(u+30)*q(u), 'horizontal axis')
    require(critical(u,10*u)==-u*(93224*u**2-2661360*u+21902400)
            and 2661360**2<4*93224*21902400, 'separator')
    require(L-10*u==(u-10)*(u-36), 'lower endpoint')
    require(all(q(i)*q(j)<0 for i,j in [(1,2),(14,15),(26,27),(107,108)])
            and g(15)<0<g(16), 'critical brackets')
    print("Map, differentiated determinant, separator and axis signs OK")

    r=v+78
    a=400*v**3-33129*v**2+2932800*v-2433600
    m=36*v*(108329*v**2+1232400*v+71791200)
    Y=4000*r**2+323**2*v**2
    Q=400*r**2*(u**2-(36+v)*u)+36*Y
    T=(u-v)*(r*u-1404)**2-144*v**2*u
    require(400*r*T==(r*u+36*v)*Q+36*(a*r*u-m), 'linear elimination')
    require(critical(u,u*v)==u*((v**3-11856*v+24336)*u**2+
                (5928*v**2+206856*v)*u-2190240*v), 'determinant substitution')
    require(set(data)=={'cuts','P','S','den','l','h','disc0','disc1','strip'},'keys')
    def read(key,n):
        arr=data[key]
        require(type(arr) is list and len(arr)==n and all(type(i) is int for i in arr), key)
        return sum(c*v**i for i,c in enumerate(arr))
    P,S=read('P',8),read('S',10)
    require(data['P'][7]!=0 and -351*P==400*m**2-400*(36+v)*m*a*r+36*Y*a**2,
            'septic identity')
    require(S==m*m*(v**3-11856*v+24336)+m*a*r*(5928*v*v+206856*v)
            -2190240*v*(a*r)**2,'regularity polynomial')
    require(type(data['den']) is int and data['den']>0 and
            read('l',9)*P+read('h',7)*S==Poly(data['den']), 'Bezout identity')
    require(type(data['cuts']) is list and len(data['cuts'])==8 and
            all(type(i) is str for i in data['cuts']), 'cut format')
    points=list(map(Fraction,data['cuts']))
    require(points[0]>0 and all(a<b for a,b in zip(points,points[1:])), 'cut order')
    vals=[sum(c*t**i for i,c in enumerate(data['P'])) for t in points]
    require(all(a*b<0 for a,b in zip(vals,vals[1:])), 'septic brackets')
    print('Septic, sign changes and regularity identity OK')
    print('P(cuts) =',', '.join(map(str,vals)))

if __name__=='__main__':
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    try:
        verify(json.loads(path.read_text()))
    except (ValueError, TypeError, ZeroDivisionError, KeyError) as e:
        sys.exit('REJECT: '+str(e))
    print('ACCEPT')
