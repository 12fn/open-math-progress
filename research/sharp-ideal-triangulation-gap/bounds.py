"""Upper bounds on local support costs using integer intervals.

All angles passed to angle() are rational fractions of pi. Interval
endpoints are integers in units of 1/U, including the return value of cost().
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import acos, exp, factorial, pi as guess_pi
from topology import require

U = 10**24
DEN = 10**7                   # unit denominator for edge multipliers
TARGET = U*88167//10**6
ONE = U,U

def frac(q):
    return q.numerator*U//q.denominator, -(-q.numerator*U//q.denominator)

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def neg(a):
    return -a[1],-a[0]

def times(n,a):
    return (n*a[0],n*a[1]) if n>=0 else (n*a[1],n*a[0])

def div(a,n):
    require(n>0,'denominator')
    return a[0]//n, -(-a[1]//n)

def mul(a,b):
    p = (a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return min(p)//U, -(-max(p)//U)

def atan_inv(n):
    def partial(m):
        return sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(m))
    return frac(partial(22))[0],frac(partial(23))[1]

PI = add(times(16,atan_inv(5)),times(-4,atan_inv(239)))
R = div(PI,3)

def log_reduced(x):
    # 1 <= x <= 2 in fixed point. Positive atanh series.
    require(U<=x<=2*U,'log reduction')
    z = div(((x-U)*U,)*2,x+U)
    zz = mul(z,z)
    s = (0,1)  # tail after factoring out 2*z, at most (1/9)^28 * 9/8
    for k in reversed(range(28)):
        s = add(div(ONE,2*k+1),mul(zz,s))
    return times(2,mul(z,s))

LOG2 = log_reduced(2*U)

@cache
def log_point(x):
    require(x>0,'log domain')
    if x<U:
        return add(log_point(x*2),neg(LOG2))
    if x>2*U:
        return add(LOG2,(log_point(x//2)[0],log_point((x+1)//2)[1]))
    return log_reduced(x)


@cache
def angle(q):
    """Enclose (radian angle, Lambda, Lambda') at pi*q."""
    require(0<q<1,'angle domain')
    t = div(times(q.numerator,PI),q.denominator)
    if q>Q(1,2):
        _,v,d = angle(1-q)
        return t,neg(v),d
    x = frac(4*q*q)
    s = h = (0,0)
    for a,b in reversed(CS):
        s = mul(x,add(a,s))
        h = mul(x,add(b,h))
    # Each neglected series is <= 2*4^(-43)/(1-1/4) < 1/U.
    log = log_point(2*t[0])[0],log_point(2*t[1])[1]
    d0 = add(neg(log),(0,1))
    return t,mul(t,add(ONE,add(d0,h))),add(d0,s)

# Scale coefficients by (pi/2)^(2*k) before rounding.
def scaled():
    # Use rational arithmetic here so even the last coefficient is accurate.
    s = [Q((-1)**k,factorial(2*k+1)) for k in range(43)]
    c = [Q(0)]
    for k in range(1,43):
        c.append(-s[k]-sum(i*c[i]*s[k-i] for i in range(1,k))/Q(k))
        lo,hi = [frac(c[k]*Q(x,2*U)**(2*k)) for x in PI]
        a = lo[0],hi[1]
        yield a,div(a,2*k+1)
CS = list(scaled())
V = times(3,angle(Q(1,3))[1])
require(1014941606409*10**12<V[0]<=V[1]<1014941606410*10**12,'regular')

def cost(w):
    a,b,c = sorted(w)
    return support(b-a,c-a)

@cache
def support(b,c):
    if not c:
        return 0
    # Floating point only chooses a point at which to take a tangent.
    w = [0,b,c]
    sides = [exp(x/DEN) for x in w]
    m = 10**14
    q = []
    for i in range(2):
        a,x,y = sides[i],sides[i-1],sides[i-2]
        q.append(Q(round(m*acos((x*x+y*y-a*a)/(2*x*y))/guess_pi),m))
    q.append(1-sum(q))
    val = neg(V)
    g = []
    for r,z in zip(q,w):
        t,L,d = angle(r)
        h = div(times(z,ONE),DEN)
        val = add(val,add(L,mul(h,add(t,neg(R)))))
        g.append(add(d,h))
        val = add(val,neg(mul(g[-1],t)))
    return add(val,mul(PI,(max(a for a,b in g),max(b for a,b in g))))[1]

@cache
def outside(y):
    return max(-(-cost([a*y for a in r])//sum(r))
               for r in product(range(3),repeat=3) if sum(r))

def charge():
    a,b = U*818//100000,U*6//10000
    p,q = DEN*81//1000,DEN*5//1000
    cases = 0
    choices = [(i,j) for i in range(3) for j in range(3-i)]
    for row in product(choices,repeat=3):
        w = [p*i-q*j for i,j in row]
        require(cost(w)<=sum(a*i+b*j for i,j in row),('charge',row,cost(w)))
        cases += 1
    v = (p+q)*R[0]//DEN-5*a-7*b
    require(cases==216 and v>44958*U//10**6 and 2*v>TARGET,'shortfall')
    return v

if __name__=='__main__':
    print(PI,V,charge())
