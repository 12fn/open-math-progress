"""Integer interval certificate. Run with Python 3.8+ without -O."""
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise RuntimeError("enable assertions")

U = 1 << 112


class Box:
    """Endpoints are integers in units of 1/U."""
    __slots__ = ("l", "h")

    def __init__(self, l, h):
        assert l <= h
        self.l, self.h = l, h

    def __add__(self, b):
        return Box(self.l + b.l, self.h + b.h)

    def __sub__(self, b):
        return Box(self.l - b.h, self.h - b.l)

    def __mul__(self, b):
        p = (self.l*b.l, self.l*b.h, self.h*b.l, self.h*b.h)
        return Box(min(p)//U, -(-max(p)//U))

    def __truediv__(self, b):
        assert b.l > 0
        return self * Box(U*U//b.h, -(-U*U//b.l))

    def sqrt(self):
        return Box(isqrt(self.l*U), isqrt(self.h*U)+1)

    def report(self):
        return (self.l*1000000//U, -(-self.h*1000000//U))


def rat(a, b=1):
    assert b > 0
    return Box(a*U//b, -(-a*U//b))


zero, one, two = rat(0), rat(1), rat(2)


def atan_recip(q):
    a = sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(10))
    b = a + Fraction(1, 21*q**21)
    return Box(rat(a.numerator, a.denominator).l, rat(b.numerator, b.denominator).h)


pi = rat(16)*atan_recip(5) - rat(4)*atan_recip(239)
assert 314159*U < 100000*pi.l < 100000*pi.h < 314160*U
normal = one/(two*pi).sqrt()


def small_log(a, b):
    assert b <= a <= 2*b
    t = rat(a-b, a+b)
    t2 = t*t
    s = zero
    for i in range(19, -1, -1):
        s = rat(1, 2*i+1) + s*t2
    return two*t*s + Box(0, rat(3, 3**41).h)


log2 = small_log(2, 1)


def log_ratio(a, b):
    assert min(a, b) > 0
    if a < b:
        return zero-log_ratio(b, a)
    k = 0
    while a > 2*b:
        b *= 2
        k += 1
    return small_log(a, b) + rat(k)*log2


def exp_negative(a):
    assert a.l >= 0
    v = a*rat(1, 2**48)
    lo, hi = one-v, one/(one+v)
    assert lo.l > 0
    r = Box(lo.l, hi.h)
    for _ in range(48):
        r = r*r
    return r


def integrate(n):
    # I = integral F''/sqrt(z-y), A = integral 2 sqrt(z-y) F''
    # Tuples are ordered y*S, S.
    assert n % 1000 == 0
    end = 19*n//20
    i0 = n//1000
    left = log_ratio(i0, n-i0)
    assert left.h < -6*U
    # At y=.001, S' <= 1002 exp(-18), S <= .001 S'.
    assert 1002*10000*10**18 < 27**18  # e > 27/10
    # 1/sqrt(x), 2 sqrt(x) < 2 throughout the tail.
    I = [Box(0, rat(1, 5000).h) for _ in range(2)]
    A = [Box(0, rat(1, 5000).h) for _ in range(2)]
    root = rat(end-i0, n).sqrt()
    for i in range(i0, end):
        right = log_ratio(i+1, n-i-1)
        ell = Box(left.l, right.h)
        left = right
        near = max(0, ell.l, -ell.h)
        far = max(-ell.l, ell.h)
        ab = Box(near, far)
        y = Box(rat(i, n).l, rat(i+1, n).h)
        t = y*(one-y)
        sp = normal*exp_negative(ab*ab*rat(1, 2))/t
        second = (sp*(one-ell)/(one-y), sp*(two*y-one-ell)/t)
        nxt = rat(end-i-1, n).sqrt()
        weight = two*(root-nxt)
        moment = rat(4, 3)*(root*root*root-nxt*nxt*nxt)
        root = nxt
        for j in range(2):
            I[j] = I[j] + weight*second[j]
            A[j] = A[j] + moment*second[j]
    return I, A


I, A = integrate(10000)
for j, name in enumerate(("y*S", "S")):
    print(name, "I and A in millionths", I[j].report(), A[j].report())
    assert 0 < A[j].l <= A[j].h < rat(232, 100).l
assert -104*U < I[0].l*100 <= I[0].h*100 < -97*U
assert -4*U < I[1].l <= I[1].h < -3*U

# Bounds proved in PROOF.md
def error(D):
    return rat(63, 10)*D*rat(232, 100) + rat(85, 2)*D*D


assert error(rat(1, 19)).h < rat(89, 100).l
assert error(rat(1, 99)).h < rat(16, 100).l
print("Uniform error < 0.89 for d <= 1/20, < 0.16 for d <= 1/100")

# R = 4, d = 1/100, G = b = M_parent = 1
R, d, z = rat(4), rat(1, 100), rat(19, 20)
w = one-d*z
v = (one+R*w)/(one+R)
B = (one+w)/(w*v*v*v)
C = one/(two*pi*R*(one+R)*(one+R)*(one+R))
L = R*d/((one+R)*(one+R))
core = R*(one-d)/(one+R*(one-d))
ratio = core*(one+R)/R
m0 = ratio*ratio
m = Box(m0.l, one.h)
gz = Box((m0/(w*w)).l, (one/(v*v)).h)
qt = m*R/((one+R)*(one+R))
q = qt + L*z*Box(m0.l, gz.h)
a = L*gz
prefactor = C*d*B/(rat(8).sqrt()*pi*pi*a*a.sqrt())
e = error(d/w)
J = I[0] + Box(-e.h, e.h)
f = prefactor*J
for name, value in (("Q_T", qt), ("Q", q), ("prefactor", prefactor), ("J", J), ("f", f)):
    print(name, "in millionths", value.report())
assert qt.h < q.l and rat(1608, 10000).h < q.l <= q.h < rat(1616, 10000).l
assert -43*U < f.l*10000 <= f.h*10000 < -29*U
