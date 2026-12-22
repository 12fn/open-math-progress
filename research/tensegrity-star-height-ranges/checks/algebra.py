"""Identity certificates using an elementary integer polynomial ring, no CAS."""
from collections import Counter

names = "abGHTKsclUxyzAB"
zero = (0,)*len(names)


class P(dict):
    def __init__(self, d):
        if isinstance(d,int):
            d = {zero:d}
        super().__init__((k,v) for k,v in d.items() if v)

    def __add__(self, other):
        t = Counter(self)
        t.update(P(other))
        return P(t)

    __radd__ = __add__

    def __neg__(self):
        return P({k:-v for k,v in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return other+(-self)

    def __mul__(self, other):
        t = Counter()
        q = P(other)
        for i,v in self.items():
            for j,w in q.items():
                t[tuple(a+b for a,b in zip(i,j))] += v*w
        return P(t)

    __rmul__ = __mul__

    def __pow__(self,n):
        assert n >= 0
        ans = P(1)
        for _ in range(n):
            ans *= self
        return ans

    def replace(self, name, y, power=1):
        # Replace each occurrence of name^power by y.
        i = names.index(name)
        total = P(0)
        for k,v in self.items():
            m,r = divmod(k[i],power)
            total += P({k[:i]+(r,)+k[i+1:]:v})*y**m
        return total

    def coeff(self, name, degree):
        i = names.index(name)
        return P({k[:i]+(0,)+k[i+1:]:v for k,v in self.items() if k[i]==degree})

    def diff(self, name):
        i = names.index(name)
        return P({k[:i]+(k[i]-1,)+k[i+1:]:v*k[i] for k,v in self.items() if k[i]})


a,b,G,H,T,K,s,c,l,U,x,y,z,A,B = [P({zero[:i]+(1,)+zero[i+1:]:1}) for i in range(len(names))]
d = 1-a
Z = 1+G
L = Z**2-G**2*d
def check(expr):
    assert not expr, list(expr.items())[:4]

def reduce_sq(expr):
    return expr.replace('c',d,2).replace('s',a,2).replace('l',L,2)

def eq(expr):
    check(reduce_sq(expr))


def mechanism():
    # Variables l=sqrt(L), s=sin(phi), c=cos(phi). Clear density
    # denominator 2s and coordinate denominator Z=1+G.
    p,q = l-G*s,l+G*s
    eq(p*q-(1+2*G))
    eq(q-p-2*s*G)
    # Complex dot products with u, Ju. Build rotations directly.
    cs,ss = G*c*c-l*s,-l*c-G*c*s
    cc,sc = G*c*c+l*s,-l*c+G*c*s
    eq(q*cc-p*cs-2*s*Z**2)
    eq(q*sc-p*ss)
    eq(cs*cc+ss*sc-(1-2*a)*Z**2)
    eq(cs*sc-cc*ss-2*s*c*Z**2)
    # Constant-mode horizontal and vertical components. Use z,y for
    # vertical speeds, A,B for tangential components.
    g = G*H
    u,v = (g*z,A,z),(-g*y,B,y)
    def norm(v):
        return sum(e**2 for e in v)
    def pair(v,w):
        return sum(e*f for e,f in zip(v,w))
    def rotate(v,C,S):
        x,y,t = v
        return (x*C-y*S,x*S+y*C,t*Z)
    def energy(C,S):
        return (norm(u)+norm(v))*Z-2*pair(u,rotate(v,C,S))
    raw = 2*s*Z*(norm(u)+norm(v))+q*energy(cc,sc)-p*energy(cs,ss)
    eq(raw-2*s*Z*(Z*((g*(z+y))**2+(A-B)**2)+z**2+y**2+G*(z-y)**2))
    # Nonconstant velocities scaled by H*l, so vertical component -c.
    u,v = (-g*c,H*l,-c),(g*c,H*l,-c)
    eq(norm(u)-norm(v))
    E = []
    for C,S in [(cs,ss),(cc,sc)]:
        eq(C**2+S**2-Z**2)
        r = (Z-C,-S,H*Z)
        # Both endpoints can move individually perpendicular to the member.
        eq(pair(r,u))
        eq(pair(r,rotate(v,C,S)))
        E.append(reduce_sq(pair(u,rotate(v,C,S))))
    Es,Ec = E
    # Direct Gram determinant via the cosine of the frequency angle.
    diagonal = Z*norm(u)
    det = reduce_sq((2*s*Z*diagonal)**2-(p*Es)**2-(q*Ec)**2
                    +2*(1-2*b)*p*q*Es*Ec)
    # Compare with a H^4 Phi computed without dividing by a.
    phi = a*(d+2*G**2*Z*d*H**2)*((1+2*G)*d+2*Z*L*H**2)
    phi -= b*(1+2*G)*(d**2-2*G*Z*d**2*H**2+Z**2*(G**2*d-a*Z**2)*H**4)
    check(det-4*Z**2*phi)
    check(phi.replace("G",0)-(a*b*H**4+2*a*d*H**2+(a-b)*d**2))
    # Verify substitution G=e/T, H^2=T^2*d/U by clearing denominators.
    for e in [-1,1]:
        terms = P(0)
        for j in range(3):
            coefficient = phi.coeff('H',2*j)
            for m in range(3+2*j):
                terms += (coefficient.coeff('G',m)*e**m*T**(2+2*j-m)
                          * d**j*U**(2-j))
        assert all(k[names.index('H')] in (0,2,4) and
                   k[names.index('G')] <= 2+k[names.index('H')] for k in phi)
        check(terms.replace('T',K-e)-d**2*sextic(e))
    print('OK  force balance, projected motions, direct Gram determinants, substitution')


def sextic(e):
    return (a*(U*(K-e)+2*K*d)*(U*(K+e)+2*K*(K**2-d))
            - b*(K**2-1)*((U-e*d*K)**2-a*K**2*(K**2-d)))


def bounds():
    for e in [-1,1]:
        p = sextic(e)
        check(p-a*b*K**6-(4*a*d-b+2*a*U)*K**4-2*e*(b*d-a)*U*K**3
              -(d*(b-4*a*d)-(b-a)*U**2)*K**2-2*e*d*(2*a-b)*U*K-(b-a)*U**2)
        check(p.replace('b',a).coeff('U',1)-2*a*K*(K**3+e*(d-a*K**2)))
        r = p.replace('K',1+x)
        p0,p1,p2,p3,p4,p5,p6 = [r.coeff('x',j) for j in range(7)]
        check(p5-6*p6)
        check(p6-a*b)
        # The value at the boundary is always positive.
        check(p0-a*(U*(1-e)+2*d)*(U*(1+e)+2*a))
        if e==1:
            check(p.replace('U',2*d) - 4*a*d*(2*K-1)*(d+K**3)
                  -a*b*(K**2-1)*K**2*(K**2-d)+b*(K**2-1)*d**2*(2-K)**2)
            continue
        check(p4-(15*a*b+4*a*d-b+2*a*U))
        check(p3-(20*a*b+16*a*d-4*b+(10*a-2*b*d)*U))
        check(2*p2-p1-8*(3*a*b+4*a*d-b)-(26*a-4*a**2-8*b*d)*U)
        # Lower bound when a=(1+4x)/(4+4x), b <= 1.
        check(26*a-4*a**2-8*b*d-(34*a-4*a**2-8)-8*d*(1-b))
        lower = 34*(1+4*x)*(1+x)-(1+4*x)**2-32*(1+x)**2
        check(lower-1-98*x-88*x**2)
        # Directly differentiate P/Q twice as rational functions.
        den = K**2*(K**2-1)
        check(p-(a*b*K**2+d*(4*a-b)+2*a*U)*den+(b-a)*U**2*(K**2-1)
              -2*d*(2*a-b)*U*K*(K**2-1)
              -2*a**2*(d+U)*K**2*(K+1)+2*a*d*(a+U)*K**2*(K-1))
        num = K**3*(p.diff('K')*den-p*den.diff('K'))
        wanted = ((4*a*b*K**3+d*(b-2*a)*U)*(K**2-1)**3
                  -a**2*(d+U)*K**2*(K-3)*(K+1)**3
                  +a*d*(a+U)*K**2*(K+3)*(K-1)**3)
        check(num.diff('K')*den-2*num*den.diff('K')-2*wanted*K**6)
    print('OK  polynomial expansions, Descartes bound and inward derivative')


if __name__=='__main__':
    assert __debug__
    mechanism()
    bounds()

