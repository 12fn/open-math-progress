"""Standalone verification. Python standard library, no generator imports."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, gcd, isqrt
import sys
import json

if not __debug__:
    raise RuntimeError("run without -O")

# Sparse Q[r,x,y,z,U,V]. Eliminate only squares of the last four variables.
zero=(0,)*6
class Poly(dict):
    def __init__(self,v):
        if isinstance(v,dict):
            super().__init__((e,Q(c)) for e,c in v.items() if c)
        else: super().__init__({zero:Q(v)} if v else {})
    def __add__(self,v):
        d=self.copy()
        for e,c in Poly(v).items(): d[e]=d.get(e,0)+c
        return Poly(d)
    __radd__=__add__
    def __neg__(self):return self*(-1)
    def __sub__(self,v):return self+-Poly(v)
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        d={}
        for e,c in self.items():
            for f,k in Poly(v).items():
                m=tuple(i+j for i,j in zip(e,f))
                d[m]=d.get(m,0)+c*k
        return Poly(d)
    __rmul__=__mul__
    def __pow__(self,n):
        v=Poly(1)
        for _ in range(n):v*=self
        return v

r,x,y,z,U,V=[Poly({tuple(int(i==j) for i in range(6)):1}) for j in range(6)]

def at(co,t):
    return sum(c*t**i for i,c in enumerate(co))

def modzero(poly,f):
    # Frobenius companion action in Q[r]/f
    assert all(not any(e[1:]) for e in poly)
    d=len(f)-1
    v=[Q(0)]*d
    for i in reversed(range(1+max((e[0] for e in poly),default=0))):
        top=v.pop()
        v.insert(0,poly.get((i,0,0,0,0,0),0))
        v=[u-top*c/f[-1] for u,c in zip(v,f)]
    assert not any(v), "nonzero polynomial remainder"

def interval(co,l,h):
    a=b=0
    for c in reversed(co):
        ends=a*l,a*h,b*l,b*h
        a,b=c+min(ends),c+max(ends)
    return a,b

def root(f,l,h):
    assert l<h and at(f,l)*at(f,h)<0, "no sign change"
    a,b=interval([j*f[j] for j in range(1,len(f))],l,h)
    assert a*b>0, "derivative not separated from zero"

def orbit(n,expected):
    # Signed binary truth tables under Eq. (13) and coordinate permutations.
    words=set()
    flips=[sum(((j&k).bit_count()%2)<<j for j in range(16)) for k in range(16)]
    for order in permutations([1,2,4,8]):
        idx=[sum(w for i,w in enumerate(order) if (j>>i)&1) for j in range(16)]
        for u in range(16):
            base=sum(((n>>(v^u))&1)<<j for j,v in enumerate(idx))
            for flip in flips:
                words.update((base^flip,65535^base^flip))
    assert (min(words),len(words))==(n,expected)

def walsh(n,c):
    v=[1 if b=='0' else -1 for b in format(n,'016b')[::-1]]
    for step in [1,2,4,8]:
        for i in range(16):
            if i&step:continue
            j=i+step
            v[i],v[j]=v[i]+v[j],v[i]-v[j]
    # 16 times beta, in triple-first coordinates, then the fourth.
    for j in range(16):
        a=(j%8).bit_count()
        if n==319:
            # New triple corresponds to sites 1,2,3. Last phase to site 0.
            k=((j%8)*2+j//8)^9
            t=v[k]*(-1)**((k&9).bit_count())
        else:t=v[j]
        assert t*comb(3,a)==2*c['8'+'AB'[j//8]][a]
        if n==279: assert v[j]==v[(1<<j.bit_count())-1]

def norm(poly,rhs):
    # Evaluate at 4 rational points of the unit circle. Both sides are
    # cubics or lower in the real part (pair conjugate powers).
    for k in range(4):
        u,v=Q(1-k*k,1+k*k),Q(2*k,1+k*k)
        s=t=0
        for w in reversed(poly):
            s,t=s*u-t*v+w,t*u+s*v
        assert s*s+t*t==8*at(rhs,u)

def irreducible(g,prime):
    # A monic proper factor of degree at most half would kill the
    # residue of g on the quotient with that companion recurrence.
    assert type(prime)==int and prime>1 and all(prime%i for i in range(2,prime))
    assert g[-1]%prime
    for d in range(1,1+(len(g)-1)//2):
        for coeff in product(range(prime),repeat=d):
            v=[0]*d
            for a in reversed(g):
                carry=v[-1]
                v=[(b-carry*c)%prime for b,c in zip([a]+v[:-1],coeff)]
            assert any(v), "proper modular factor"
    # A square in Q(B^2) has square rational field norm.
    norm=Q((-1)**(len(g)-1)*g[0],g[-1])
    assert norm<0 or any(isqrt(k)**2!=k for k in [norm.numerator,norm.denominator])

def verify(n,c,orbit_size,decimal,printed):
    assert set(c)==set("8A 8B a b root box narrow p q value2 prime dual".split())
    for k in "8A 8B a b p q root value2".split():
        assert all(type(i)==int for i in c[k])
        if k in ['root','value2']:
            assert len(c[k])>=2 and c[k][-1] and gcd(*c[k])==1
        else:assert len(c[k])==(3 if k in ['p','q'] else 4)
    orbit(n,orbit_size)
    walsh(n,c)
    a,b=c['a'],c['b']
    norm(c['8A'],a)
    norm(c['8B'],b)
    L,H=map(Q,c['box'])
    l,h=map(Q,c['narrow'])
    assert -1<L<l<h<H<(Q(1,2) if n==319 else 1)
    f=c['root']
    root(f,L,H)
    root(f,l,h)
    ar,br,ax,bx=at(a,r),at(b,r),at(a,x),at(b,x)
    p,q=at(c['p'],r),at(c['q'],r)
    for k in ['a','b','p','q']: assert interval(c[k],L,H)[0]>0
    assert not (q*at([a[1],2*a[2],3*a[3]],r)+p*at([b[1],2*b[2],3*b[3]],r))
    modzero(q**2*ar-p**2*br,f)
    if n==319:
        assert interval(a,L,H)[0]>=Q(158,100)
        assert interval(b,L,H)[0]>=Q(2296,100)
    # beta_max^2=(p+q)^2*a/(8*p^2)
    g=c['value2']
    irreducible(g,c['prime'])
    modzero(sum(t*((p+q)**2*ar)**i*(8*p**2)**(len(g)-1-i) for i,t in enumerate(g)),f)
    pl,ph=interval(c['p'],l,h)
    ql,qh=interval(c['q'],l,h)
    al,ah=interval(a,l,h)
    lo,hi=Q(2*decimal-1,2*10**12),Q(2*decimal+1,2*10**12)
    assert Q(2*printed-1,2000)<lo<hi<Q(2*printed+1,2000)
    assert lo**2<(pl+ql)**2*al/(8*ph**2)<=(ph+qh)**2*ah/(8*pl**2)<hi**2
    root(g,lo**2,hi**2)

    dual=c['dual']
    assert set(dual)=={'left','right','square'}|({'excess','scale','tail'} if n==319 else set())
    def bern(key,t=r,left=L,right=H):
        weights=list(map(Q,dual[key]))
        assert len(weights)=={'left':6,'right':6,'scale':5,'excess':8,'tail':4}[key]
        assert min(weights)>0, 'negative or zero diagonal'
        m=len(weights)-1
        return sum(w*comb(m,i)*(t-left)**i*(right-t)**(m-i)
                   for i,w in enumerate(weights))*((right-left)**(-m))
    # Each test expands the complete dual identity modulo four monic equations.
    def identity(sos):
        d=p*q*((U+V)**2-(y+z)**2)+(q*U-p*V)**2-sos
        reduced=Poly(0)
        for e,t in d.items():
            e=list(e)
            part=Poly(t)
            for i,rhs in enumerate([ax,bx,ar,br],2):
                power,e[i]=divmod(e[i],2)
                part*=(8*rhs)**power
            reduced+=part*Poly({tuple(e):1})
        assert not reduced, 'gap identity failed'
    end=Q(1,2) if n==319 else Q(1)
    w=dual['square']
    assert len(w)==6 and all(type(i)==int for i in w)
    form=sum(t*m for t,m in zip(w,[y,r*y,r*r*y,z,r*z,r*r*z]))
    mult=((end-x)*bern('left')+(x+1)*bern('right'))*(1/(1+end))
    assert form==q*y-p*z
    assert mult==-(p+q)*(q*a[2]+p*b[2]+(q*a[3]+p*b[3])*(x+2*r))
    identity(form**2+8*(x-r)**2*mult)
    if n==319:
        assert bern('excess')==(p+q)*(q*ar+p*br)-36*p*q
        assert 2*bern('scale')==p*q
        assert bern('tail',x,Q(1,2),Q(1))==72-6*ax-3*bx
        identity(8*bern('excess')+bern('scale')*((2*y-z)**2+8*bern('tail',x,Q(1,2),Q(1))))
    print(n, 'certified',str(decimal)[0]+'.'+str(decimal)[1:], 'squared polynomial',g)

def check(data):
    assert set(data)=={'22','279','319','360'}
    for n,size,d,t in [(22,2048,1932428587168,1932),(279,512,2555772416985,2556),
                       (319,2048,2138892862171,2139),(360,1024,2325660809285,2326)]:
        verify(n,data[str(n)],size,d,t)
if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'certificates.json') as f:
        check(json.load(f))
