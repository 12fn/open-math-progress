"""Rational parameter test, independently compared with Sturm chains."""
from fractions import Fraction as F
from math import comb
from itertools import product


def trim(p):
    p = list(map(F,p))
    while p and not p[-1]:
        p.pop()
    return p


def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            r[i+j] += x*y
    return trim(r)


def diff(p):
    return [i*p[i] for i in range(1,len(p))]


def rem(p,q):
    p = trim(p)
    while len(p)>=len(q):
        c = p[-1]/q[-1]
        k = len(p)-len(q)
        for i,v in enumerate(q):
            p[k+i] -= c*v
        p = trim(p)
    return p


def gcd(p,q):
    while q:
        p,q = q,rem(p,q)
    return [x/p[-1] for x in p]


def signature(M):
    value = 0
    while M:
        i = next((i for i,v in enumerate(M) if v[i]),None)
        if i is None:
            ij = next(((i,j) for i,r in enumerate(M) for j,x in enumerate(r) if x),None)
            if ij is None:
                break
            i,j = ij
            for k in range(len(M)):
                M[i][k] += M[j][k]
            for k in range(len(M)):
                M[k][i] += M[k][j]
        v = M[i]
        value += 1 if v[i]>0 else -1
        t = [j for j in range(len(M)) if j!=i]
        M = [[M[j][k]-v[j]*v[k]/v[i] for k in t] for j in t]
    return value


class Trace:
    def __init__(self,S):
        assert S[0]
        self.m = len(S)-1
        # Newton sums of all complex roots including multiplicities.
        self.sums = [F(self.m)]
        for k in range(1,4*self.m+1):
            total = sum(S[-1-i]*self.sums[k-i] for i in range(1,min(k,self.m+1)))
            if k<=self.m:
                total += k*S[-1-k]
            self.sums.append(-total/S[-1])

    def T(self,h):
        z = [sum(c*self.sums[j+i] for i,c in enumerate(h)) for j in range(2*self.m-1)]
        return signature([z[j:j+self.m] for j in range(self.m)])

    def C(self,h):
        z = self.T(h)+self.T([0]+h)
        assert z%2==0
        return z//2


def classify(R):
    R = trim(R)
    assert R[0]>0 and R[-1]>0
    N = Trace(R).C([1])
    S,h = R,R
    odd = even = total = 0
    for j in range(1,5):
        if len(S)==1:
            break
        h = diff(h)
        t = Trace(S)
        # Reduce modulo S before taking products to keep Newton degrees small.
        u = rem(h,S)
        nj = t.C(mul(u,u))
        total += nj
        if j%2:
            odd += nj
        else:
            even += nj+t.C(u)
        S = gcd(S,h)
    assert N==total and odd%2==0 and even%2==0
    return N,odd//2,even//2


def variations(x):
    v = [t for t in x if t]
    return sum(a*b<0 for a,b in zip(v,v[1:]))


def sturm(R):
    p,q = trim(R),diff(R)
    zero,inf = [],[]
    while p:
        zero.append(p[0])
        inf.append(p[-1])
        p,q = q,[-v for v in rem(p,q)] if q else []
    return variations(zero)-variations(inf)


def shifted(a,b,e,U):
    d = 1-a
    coeff = [(b-a)*U**2,2*e*d*(2*a-b)*U,d*(b-4*a*d)-(b-a)*U**2,
             2*e*(b*d-a)*U,4*a*d-b+2*a*U,0,a*b]
    return trim([sum(comb(j,i)*coeff[j] for j in range(i,7)) for i in range(7)])


def witnesses():
    integers = [1899748359184384,746445889000000,-449609375000000,-2332366679000000,
                -346846239000000,721000000000000,22489297201000000,42370370254921000000]
    R = shifted(F(1,2),F(1),-1,F(5000,441))
    assert classify(R)==(2,1,0) and sturm(R)==2
    for j,integer in zip([422,440,460,500,600,610,700,2000],integers,strict=True):
        x = F(j-420,210)
        assert sum(c*x**i for i,c in enumerate(R))*2*210**6==integer
    t = Trace(R)
    for l,u in [(440,460),(600,610)]:
        L,V = F(l-420,210),F(u-420,210)
        h = [-L*V,L+V,-1]
        assert t.T(mul(h,h))+t.T(h)==2
    for k in [F(3,2),F(3)]:
        assert (4*(2*k-1)*(1+k**3)+(k*k-1)*k**4)/256 < F(3,4)*(k*k-1)*F(255,256)**2*(2-k)**2
    # Independent rational interval proof for n=64, v=1.
    # a = sin^2(pi/64) by four applications of 4x(1-x)
    # taking x to 1/2 at pi/4. Invert on [0,1/2].
    lo,hi = F(24,10000),F(25,10000)
    L,V = lo,hi
    for _ in range(4):
        assert 0<L<V<F(1,2)
        L,V = 4*L*(1-L),4*V*(1-V)
    assert L<F(1,2)<V
    # Evaluate expanded expression, b=1, U=2(1-a), without factoring.
    def val(k):
        D,E = 1-hi,1-lo
        # Coefficients of K^6,K^4,...,1 enclosed independently.
        def endpoint(a,d,c,e,f):
            return (a*k**6+(8*a*d-1)*k**4+4*(d-c)*d*k**3+
                    (d-4*c*e**2-4*f*e**2)*k**2-4*e**2*(1-2*a)*k+4*d**3)
        return endpoint(lo,D,hi,E,E),endpoint(hi,E,lo,D,D)
    for k,sign in zip([F(1001,1000),F(3,2),F(2),F(3),F(30)],[1,-1,1,-1,1]):
        l,u = val(k)
        assert l<=u and sign*l>0 and sign*u>0,(k,l,u)
    print('OK  n=4 integer signs, brackets, n=64 interval signs, infinite-family bounds')


def tests():
    # Multiplicity degeneracies, including a zero inside a negative gap.
    for mult,w,i in [([],0,0),([2],0,1),([4],0,1),([1,1],1,0),([3,1],1,0),
                     ([1,2,1],1,0),([2,1,1],1,1),([2,2],0,2),([1]*4,2,0)]:
        p = [1]
        for j,c in enumerate(mult,1):
            for _ in range(c):
                p = mul(p,[-j,1])
        while len(p)<7:
            p = mul(p,[1,0,1])
        assert classify(p)==(len(mult),w,i)
    count = 0
    seen = set()
    for b,a,e,u in product([F(3,4),F(99,100),F(1)],
                            [F(1,400),F(1,100),F(1,8),F(1,4),F(1,2),F(3,4),F(9,10)],
                            [-1,1],[F(1,10),F(1),F(2),F(10),F(50)]):
        if a>b:
            continue
        R = shifted(a,b,e,u)
        n,w,i = classify(R)
        assert sturm(R)==n
        assert n<=4 and w+i<=2
        if len(gcd(R,diff(R)))==1:
            assert n==2*w and not i
        if e==-1:
            assert w+i<=1
        if a==b:
            assert n==0
        seen.add(w+i)
        count+=1
    assert seen=={0,1,2}
    print('OK ',count,'rational parameter tests vs Sturm, plus repeated-root fixtures')


if __name__=='__main__':
    witnesses()
    tests()

