"""Independent certificate verification, Python 3.10+, standard library only."""
from fractions import Fraction as Q
import json
import os
import sys

def require(test, name):
    if not test:
        raise ValueError(name)

# Reaction j uses rate k_j. Species numbers follow Table 3.
reactions = [
    ((1,2),(3,)), ((3,),(1,2)), ((3,),(4,)), ((4,),(5,2)),
    ((5,6),(7,)), ((7,),(5,6)), ((7,),(8,6)),
    ((8,6),(9,)), ((9,),(8,6)), ((9,),(1,6))]
totals = [(2,3,4),(6,7,9),(1,3,4,5,7,8,9)]
keep = (1,3,4,5,7,9)
N = range(6)

def lift(v):
    a,b,c,d,e,h = v
    return (None,a,-b-c,b,c,d,-e-h,e,-sum(v),h)

def eye(j):
    return [Q(i==j) for i in N]

def field(rates,x,v=None,w=None):
    # Value, derivative applied to v, or Hessian applied to v,w
    out = [0]*10
    for rate,(lhs,rhs) in zip(rates,reactions,strict=True):
        i = lhs[0]
        if len(lhs)==1:
            value = x[i] if v is None else (v[i] if w is None else 0)
        else:
            j = lhs[1]
            if v is None:
                value = x[i]*x[j]
            else:
                y = x if w is None else w
                value = v[i]*y[j]+v[j]*y[i]
        for t in lhs:
            out[t] -= rate*value
        for t in rhs:
            out[t] += rate*value
    return out[1:] if v is None else [out[t] for t in keep]

def jac(rates,x):
    return list(map(list,zip(*(field(rates,x,lift(eye(j))) for j in N))))

def det(M):
    # Expansion by the sparsest row, including for interval matrices.
    if len(M)==1:
        return M[0][0]
    i = min(range(len(M)), key=lambda t:sum(x!=0 for x in M[t]))
    return sum((-1)**(i+j)*x*det(minor(M,i,j)) for j,x in enumerate(M[i]) if x!=0)

def minor(M,i,j):
    return [row[:j]+row[j+1:] for row in M[:i]+M[i+1:]]

def pencil(A,z):
    return [[(z if i==j else 0)-A[i][j] for j in N] for i in N]

def val(c,x):
    r=0
    for a in c:
        r=r*x+a
    return r

def diff(c):
    return [a*(len(c)-1-i) for i,a in enumerate(c[:-1])]

def verify_poly(A,c,col=None):
    # Seven samples prove equality in degree <= 6.
    for z in range(7):
        M=pencil(A,Q(z))
        if col is not None:
            for i in N:
                M[i][0]=col[i]
        require(det(M)==val(c,z),'characteristic polynomial')

def hurwitz(c,m):
    return det([[c[2*i-j] if 0<=2*i-j<len(c) else 0
                 for j in range(1,m+1)] for i in range(1,m+1)])

# Rational intervals, outward rounded to multiples of 10^-60.
D=10**60
class I:
    def __init__(self,a,b=None):
        self.l=Q(Q(a)*D//1,D)
        self.h=-Q(-Q(a if b is None else b)*D//1,D)
        require(self.l<=self.h,'interval order')
    def __neg__(self):
        return I(-self.h,-self.l)
    def __add__(self,y):
        if isinstance(y,C): return NotImplemented
        y=iv(y)
        return I(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return -self+y
    def __mul__(self,y):
        if isinstance(y,C): return NotImplemented
        y=iv(y)
        p=[a*b for a in (self.l,self.h) for b in (y.l,y.h)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def inv(self):
        require(self.l*self.h>0,'zero in denominator')
        return I(1/self.h,1/self.l)
    def __truediv__(self,y): return self*iv(y).inv()
    def __rtruediv__(self,y): return self.inv()*y
    def __eq__(self,y): return self.l==self.h==y if type(y) in (int,Q) else False

def iv(a):
    return a if isinstance(a,I) else I(a)

# Rectangles in basis (1,Z), Z = i sqrt(s).
class C:
    def __init__(self,a,b=0): self.a,self.b=iv(a),iv(b)
    def bar(self): return C(self.a,-self.b)
    def __neg__(self): return C(-self.a,-self.b)
    def __add__(self,y):
        y=cx(y)
        return C(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return -self+y
    def __mul__(self,y):
        if not isinstance(y,C): return C(self.a*y,self.b*y)
        return C(self.a*y.a-S*self.b*y.b,self.a*y.b+self.b*y.a)
    __rmul__=__mul__
    def __truediv__(self,y):
        y=cx(y)
        return self*y.bar()*(y.a*y.a+S*y.b*y.b).inv()
    def __eq__(self,y): return self.a==y and self.b==0 if type(y) in (int,Q) else False

def cx(x): return x if isinstance(x,C) else C(x)

def solve(M,r):
    d=cx(det(M))
    return [cx(det([row[:j]+[b]+row[j+1:] for row,b in zip(M,r)]))/d for j in N]

def point(t):
    u=1/t
    rates=[300*t,1,Q(1,2),Q(1,10),7500,1,Q(1,2),Q(101,6),1,100]
    x=[None,u,Q(1,100),2,10,Q(2,5),Q(1,1000),2,60,Q(1,100)]
    return rates,x

def bound(name,y,pair):
    y=iv(y)
    print(name, "in", pair)
    a,b=map(Q,pair)
    require(a<y.l and y.h<b,name)
    return a,b

def hopf(H):
    global S
    c0,c1=[[Q(x) for x in H[key]] for key in ('constant','slope')]
    require(len(c0)==len(c1)==7 and c0[0]==1 and c1[0]==0,'shape')
    for t in (Q(1),Q(2)):
        rates,x=point(t)
        require(field(rates,x)==[0]*9,'steady state')
        verify_poly(jac(rates,x),[a+t*b for a,b in zip(c0,c1)])
    def parts(c):
        return [-c[0],c[2],-c[4],c[6]],[c[1],-c[3],c[5]]
    E,F=parts(c0)
    G,L=parts(c1)
    def elim(s):
        return val(E,s)*val(L,s)-val(F,s)*val(G,s)
    lo,hi=map(Q,H['s'])
    require(0<lo<hi and elim(lo)*elim(hi)<0,'bracket')
    S=I(lo,hi)
    der=val(diff(E),S)*val(L,S)+val(E,S)*val(diff(L),S)-val(diff(F),S)*val(G,S)-val(F,S)*val(diff(G),S)
    der.inv()
    t=-val(F,S)/val(L,S)
    require(t.l>0,'positive inverse u')
    bound('u',1/t,H['u'])
    c=[a+t*b for a,b in zip(c0,c1)]
    quartic=[1,c[1],c[2]-S,c[3]-S*c[1],c[4]-S*(c[2]-S)]
    for m in range(1,5):
        require(hurwitz(quartic,m).l>0,'complement')
    Z=C(0,1)
    speed=(-val(c1,Z)/val(diff(c),Z)).a
    bound('speed',speed,H['speed'])
    rates,x=point(t)
    A=jac(rates,x)
    M=pencil(A,Z)
    def adj(i,j): return (-1)**(i+j)*cx(det(minor(M,j,i)))
    r=[adj(i,0) for i in N]
    v=[a/r[0] for a in r]
    vb=[a.bar() for a in v]
    row=[adj(0,i) for i in N]
    norm=sum(a*b for a,b in zip(row,v))
    def B(y,z): return field(rates,x,lift(y),lift(z))
    h11=solve(pencil(A,0),B(v,vb))
    h20=solve(pencil(A,2*Z),B(v,v))
    g=[2*a+b for a,b in zip(B(v,h11),B(vb,h20))]
    real=(sum(a*b for a,b in zip(row,g))/norm).a
    bound('Re G21',real,H['G'])
    require(real.l>0 and speed.l>0,'Hopf signs')
    # coefficient with unit Euclidean right eigenvector
    n2=sum((a*b).a for a,b in zip(v,vb))
    a,b=map(Q,H['unit_l1'])
    ratio=real/(2*n2)
    require(0<a<b and ratio.l>0 and a*a*S.h<ratio.l**2 and ratio.h**2<b*b*S.l,'unit l1')
    print("unit l1 in",H['unit_l1'])

def kinase(K):
    rates=[1,1,1,1,100,1,Q(9,10),3,1,100]
    q,f=Q(4),Q(1,10)
    x=[None,0,0,q,q,19*q/(900*f),f,10*q/9,101*q/(300*f),q/100]
    require([sum(x[i] for i in T) for T in totals[1:]]==[Q(K['P']),Q(K['S'])],'totals')
    c=list(map(Q,K['scaled']))
    require(len(c)==6 and c[0]==900,'quintic')
    verify_poly(jac(rates,x),[v/900 for v in c],[1,-1,0,0,0,0])
    h=[hurwitz(c,j) for j in range(1,6)]
    require(h==K['H'] and h[3]<0,'Hurwitz')
    # The Lean residual at the limit has degree at most six.
    B,T,U,V=100*f,100*x[5],3*f,3*x[8]
    for j in range(7):
        z=Q(j)
        ell=(z+1)**2/100
        m=z*(z+Q(19,10)+T)+B*(z+Q(9,10))
        n=B-z*T*ell
        residual=(z*(z+101+V)*ell+U*(z*(z+2+ell)+1))*m+(z*V-Q(9,10)*U)*n
        require(residual==z*val(c,z)/90000,'scalar limit')
    squares=[]
    for sign in (1,-1):
        r,i=Q(sign,100),Q(27,20)
        a,b=0,0
        for y in c+[0]:
            a,b=a*r-b*i+y,a*i+b*r
        squares.append((a*a+b*b)/90000**2)
    require(squares==list(map(Q,K['scores'])) and squares[0]<squares[1],'reflection')
    print("quintic determinants",list(map(int,h)))

def main(data):
    for a,b in reactions:
        for T in totals:
            require(sum(i in T for i in a)==sum(i in T for i in b),'conservation')
    for j in N:
        require(all(sum(lift(eye(j))[i] for i in T)==0 for T in totals),'lift')
    kinase(data['kinase'])
    hopf(data['hopf'])

if __name__=='__main__':
    default=os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificate.json')
    with (sys.stdin if sys.argv[1:]==['-'] else open(sys.argv[1] if len(sys.argv)>1 else default)) as stream:
        main(json.load(stream))
    print('PASS')
