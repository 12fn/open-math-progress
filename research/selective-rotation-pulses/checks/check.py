"""Independent certificate verifier. Only Python standard library, no floating point."""
from fractions import Fraction as Q
from math import factorial, isqrt
import json
import os
import sys

def require(ok, description):
    if not ok:
        raise ValueError(description)

# All endpoints are rationals. Rounding out to a common grid controls growth.
G = 10**44

class Ball:
    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        require(lo <= hi, "reversed interval")
        self.l = Q((Q(lo)*G)//1, G)
        self.r = Q(-((-Q(hi)*G)//1), G)

    def __neg__(self):
        return Ball(-self.r, -self.l)

    def __add__(self, y):
        y = ball(y)
        return Ball(self.l + y.l, self.r + y.r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if isinstance(y, (int, Q)):
            return Ball(min(y*self.l, y*self.r), max(y*self.l, y*self.r))
        y = ball(y)
        v = [a*b for a in (self.l, self.r) for b in (y.l, y.r)]
        return Ball(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = ball(y)
        require(y.l > 0, "division")
        return self * Ball(1/y.r, 1/y.l)

    def sqrt(self):
        require(self.l >= 0, "radicand")
        return Ball(Q(isqrt(int(self.l*G*G)), G), Q(1+isqrt(int(self.r*G*G)), G))

def ball(x):
    return x if isinstance(x, Ball) else Ball(x)

def trig(x, parity):
    # Taylor through degree 80, Lagrange bound since all derivatives have size <= 1.
    r = max(abs(x.l), abs(x.r))**81 / factorial(81)
    power = Ball(1)
    total = Ball(-r, r)
    for i in range(81):
        if i % 2 == parity:
            total += power * Q((-1)**(i//2), factorial(i))
        power *= x
    return total

def pi_box():
    # The only zero of sin between 3 and 4 is pi.
    left = Q("3.14159265358979323846264338327950288")
    right = left + Q(1, 10**35)
    require(trig(Ball(left), 1).l > 0 and trig(Ball(right), 1).r < 0, "pi")
    return Ball(left, right)

def check(c):
    fields = {"time", "positive", "negative", "constant", "optimum"}
    require(set(c) == fields | {"delta", "phi_over_pi", "resonant_winding", "signs"}, "fields")
    require(c["delta"] == "1/5" and c["phi_over_pi"] == "1/300", "instance")
    require(c["resonant_winding"] == 1 and c["signs"] == [1,-1,1,-1], "word")
    boxes = {}
    for key in fields:
        l, r = map(Q, c[key])
        require(0 < l < r and r-l <= Q(1,10**10), key + " width")
        boxes[key] = l, r

    def inside(x, key):
        l, r = boxes[key]
        require(l < x.l <= x.r < r, key)

    pi = pi_box()
    d = Q(c["delta"])
    phi = pi * Q(c["phi_over_pi"])
    area = 2*pi + phi
    w = Ball(1+d*d).sqrt()
    period = 2*pi / w
    require((w*phi).r < (2*pi).l, "selective")
    # Compute the product directly from the two axes and half angles.
    def scalar(time):
        a = (time+area)/4
        b = (time-area)/4
        x, y = w*a/2, w*b/2
        return trig(x,0)*trig(y,0) - Q(d*d-1,d*d+1)*trig(x,1)*trig(y,1)
    l, r = boxes["time"]
    require(scalar(Ball(l)).r < 0 < scalar(Ball(r)).l, "pair scalar signs")
    time = Ball(l,r)
    require(pi.r < (w*time/4).l and (w*time/4).r < (2*pi).l, "branch")
    inside((time+area)/4, "positive")
    inside((time-area)/4, "negative")

    # The general theorems in proof.md identify both times. In addition,
    # independently exclude all constants up to 32 by direct integer bounds.
    def duration(x):
        return ((2*pi-x)*(2*pi+x)).sqrt()/d
    const = duration(phi)
    inside(const, "constant")
    residual = phi-period
    second = duration(residual)
    require(residual.r < 0 and -residual.l < second.l, "second field")
    opt = period + second
    inside(opt, "optimum")
    require(opt.r < time.l < time.r < const.l and const.r < 32, "time ordering")
    require((32*w).r < (12*pi).l and (14*pi-phi).l > 32, "integer limits")
    for k in range(1,6):
        for j in range(-6,7):
            a = phi + 2*j*pi
            rad = (2*k*pi-a)*(2*k*pi+a)
            if rad.r < 0:
                continue
            t = rad.sqrt()/d
            if t.r < max(a.l, -a.r) or (k,j) == (1,0):
                continue
            require(t.l > const.r, f"other constant {k} {j}")

    # Independent evaluation after the paper reduction to full turns.
    # No three turns can tie. One would be a constant. In a minimizing
    # two-turn list at least one is saturated. Area bounds force |j| <= 1.
    require((3*period).l > opt.r and (4*pi-phi).l > (2*period).r, "turn limits")
    for j in (-1,0,1):
        for sign in (-1,1):
            if (j,sign) == (0,1):
                continue
            other = phi + 2*j*pi - sign*period
            if max(other.l, -other.r) > period.r:
                continue
            require((period+duration(other)).l > opt.r, "other two-turn time")

if __name__ == "__main__":
    try:
        with open(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")) as f:
            check(json.load(f))
    except ValueError as e:
        sys.exit(f"REJECT {e}")
    print("PASS. Four-pulse root bracket, durations, fastest constant and two-piece time.")
