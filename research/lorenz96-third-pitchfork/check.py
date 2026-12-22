"""Independent certificate verifier. Python 3.10+, standard library only.
All polynomials are sparse with rational coefficients. h=t-2 is invertible.
Reduction first removes pairs of x, then pairs of e. L is a free variable.
"""
import json
from pathlib import Path
from itertools import permutations
from fractions import Fraction as F
from functools import lru_cache

def require(test,msg):
    if not test:
        raise ValueError(msg)

class Poly(dict):
    def __add__(self,b):
        out=Poly(self)
        for k,v in poly(b).items():
            out[k]=out.get(k,0)+v
            if not out[k]:
                del out[k]
        return out
    __radd__=__add__
    def __neg__(self):
        return Poly({i:-a for i,a in self.items()})
    def __sub__(self,b): return self+-b
    def __rsub__(self,b): return -self+b
    def __mul__(self,b):
        out=Poly()
        for i,a in self.items():
            for j,c in poly(b).items():
                k=tuple(u+v for u,v in zip(i,j))
                out[k]=out.get(k,0)+a*c
        return Poly({i:a for i,a in out.items() if a})
    __rmul__=__mul__
    def __pow__(self,n):
        return poly(1) if not n else self*self**(n-1)

def poly(c):
    if isinstance(c,Poly): return c
    return Poly({(0,0,0,0):F(c)}) if c else Poly()

h,e,x,L=[Poly({tuple(int(i==j) for i in range(4)):F(1)}) for j in range(4)]
hi=Poly({(-1,0,0,0):F(1)})
t=h+2
D=(t-1)**2+1
H=(t+1)*hi*F(1,2)
X2=H*(D+(t-1)*e)
@lru_cache(None)
def basis(b,c):
    if c>=2:
        return sum(a*Poly({(i,0,0,0):1})*basis(b+j,c-2)
                   for (i,j,_,_),a in X2.items())
    if b>=2: return D*basis(b-2,c)
    return Poly({(0,b,c,0):F(1)})
def reduce_poly(p,at=None):
    out=Poly()
    for (a,b,c,d),v in poly(p).items():
        out+=Poly({(a,0,0,d):v})*basis(b,c)
    if at is None: return out
    return sum((Poly({(0,b,c,d):v*F(at)**a}) for (a,b,c,d),v in out.items()),Poly())
def verify(p,label,at=-5):
    rem=reduce_poly(p,at)
    require(not rem,f'{label} residue {rem}')

def horner(coefs,s):
    v=0
    for a in coefs: v=v*s+F(a)
    return v
def dot(a,b): return sum(i*j for i,j in zip(a,b,strict=True))
def lift(a,sign): return a+[sign*v for v in a]
def Q(a,b):
    return [a[i-1]*(b[(i+1)%8]-b[i-2]) for i in range(8)]
def cross(a,b):
    return [u+v for u,v in zip(Q(a,b),Q(b,a))]
def J(z,b):
    return [u-v for u,v in zip(cross(z,b),b)]
def det(M):
    val=0
    for p in permutations(range(4)):
        term=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        for i,j in enumerate(p): term*=M[i][j]
        val+=term
    return val
def check_formulas():
    # First work with four free indeterminates, without quotient reduction.
    a,b,u,v = h,e,x,L
    z = lift([a+u,b+v,a-u,b-v],1)
    f = [q-i for q,i in zip(Q(z,z),z)]
    halves = [(f[i]+s*f[i+2])*F(1,2) for s in (-1,1) for i in (0,1)]
    require(halves == [(b-1)*u+a*v, -b*u+(a-1)*v,
                       b*b-a*b-v*v-u*v-a, a*a-a*b-u*u+u*v-b],
            'opposite equation split')
    A,B,C,G = a,b,u,v
    for s in (1,-1):
        M = [[1,-G,s*G,s*(C-B)],[G-C,1,-A,s*A],
             [B,A-G,1,-B],[-s*C,C,B-A,1]]
        for j in range(4):
            unit = lift([int(i==j) for i in range(4)],s)
            actual = J(lift([A,B,C,G],1),unit)
            require(all(not (actual[i]+M[i][j]) for i in range(4)),
                    'matrix at lambda zero')
    a,b = (t+e)*F(1,2),(t-e)*F(1,2)
    r = 1-t+e
    for residual in [2*a*b-t+1,b-1+a*r,-b+(a-1)*r,
                     1+r*r-2*e*r,1-r*r-2*(t-1)*r,r*(t-1+e)-1,
                     t-D+2*D*H-2*(2*t+3*hi)]:
        verify(residual,'branch identity',None)

def check(c):
    check_formulas()
    y=(1-t+e)*x
    a,b=(t+e)*F(1,2),(t-e)*F(1,2)
    z=lift([a+x,b+y,a-x,b-y],1)
    forcing=2*t+3*hi
    verify(h*hi-1,'unit',None)
    verify(forcing+F(33,5),'critical F')
    verify(forcing+3,'birth F',-3)
    verify(e**2-D,'D',None)
    verify(x*y-e*H,'xy',None)
    verify(x*x+y*y-2*D*H,'norm',None)
    for u,q in zip(z,Q(z,z)):
        verify(q-u+forcing,'whole branch',None)
    for sign,name,root in [(1,'Plus',-1),(-1,'Minus',-3)]:
        cols=[]
        for j in range(4):
            col=J(z,lift([int(i==j) for i in range(4)],sign))
            for i in range(4): verify(col[i+4]-sign*col[i],'invariance',None)
            cols.append(col[:4])
        M=[[L*int(i==j)-cols[j][i] for j in range(4)] for i in range(4)]
        cp=det(M)
        coef=c['det'+name]
        require(len(coef)==5 and all(((-1)**i)*sign*v<0 for i,v in enumerate(coef)),'det signs')
        verify(h**2*det(cols)-(t-root)*horner(coef[::-1],t),'generic det '+name,None)
        # Also check every coefficient of the two general formulas in Lean.
        if sign==1:
            m2=-12+15*t-8*t**2+4*t**3
            m1=2+20*t-36*t**2+28*t**3-8*t**4
        else:
            m2=-20+21*t-12*t**2+4*t**3
            m1=-38+40*t-8*t**2-12*t**3+8*t**4
        verify(h**2*(cp-L**4-4*L**3)-h*(m2*L**2+m1*L)
               -(t-root)*horner(coef[::-1],t),'characteristic identity',None)
        chars=list(map(F,c['char'+name]))
        require(len(chars)==5 and chars[:2]==[1,4],'monic')
        verify(cp-horner(chars,L),'spectrum '+name)
        _,_,f,g,k=chars
        if sign==1:
            require(g/4>f>0 and k>0,'plus spectral test')
        else:
            require(k==0 and g<0,'minus spectral test')
            slope=horner(coef[::-1],-3)/25/(2-F(3,25))
            require(-slope/g==F(c['alpha']),'spectral derivative')
        verify(cp-horner([1,4,13,30,0] if sign==1 else [1,4,19,22,58],L),'birth',-3)
    q=c['quartic']
    prod=poly(25)
    for u in z[:4]: prod*=L-u
    verify(prod-horner(q,L),'coordinate polynomial')
    last=None
    require(len(c['brackets'])==4,'root count')
    for l,r in c['brackets']:
        l,r=F(l),F(r)
        require((last is None or last<=l) and l<r and horner(q,l)*horner(q,r)<0,'isolation')
        last=r
    def vector(key):
        scale,rows=c[key]
        require(len(rows)==4 and scale>0,key)
        return [dot(row,[1,e,x,e*x])*F(1,scale) for row in rows]
    v,p,r,w=map(vector,'vprw')
    verify(v[0]-1,'v0')
    verify(dot(p,v)-1,'pairing')
    V=lift(v,-1)
    N=dot(v,v)
    for u in J(z,V): verify(u,'right kernel')
    for j in range(8):
        verify(dot(lift(p,-1),J(z,[int(i==j) for i in range(8)])),'left kernel')
    for u in J(z,lift(r,1)): verify(u+1,'tangent')
    for u,q in zip(J(z,lift(w,1)),Q(V,V)): verify(N*u+q,'complement')
    for vec,key in [(r,'alpha'),(w,'beta')]:
        verify(dot(p,cross(lift(vec,1),V)[:4])-F(c[key]),key)
        require(F(c[key])>0,key+' sign')
    require(F(c['curvature'])==-F(c['beta'])/F(c['alpha']),'curvature')
    require((F(33,5)-3)==F(18,5) and (3-F(1,2))/F(18,5)==F(25,36),'spacing')
    require(F(22,4)**2-19*F(22,4)+58!=0 and F(30,4)!=13,'birth spectrum')
def read():
    return json.loads(Path(__file__).with_name('certificate.json').read_text())
if __name__=='__main__':
    check(read())
    print('PASS: branch, determinants, isolation, spectrum, jets and signs')
