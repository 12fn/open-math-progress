"""Exact checker. Python standard library only.

Reads certificate.json: both examples, the two root intervals for Table B.6,
and the first line of (A.12)."""
from fractions import Fraction as F
from math import comb
import json
import sys
from pathlib import Path


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def number(x):
    check(type(x) in (str, int), "expected integer or rational string")
    return F(x)


def branch(rows, inlets, fixed):
    # Independently enforce hot/cold balances, transfer law, then solve
    # their differentiated equations at w=1. beta = inverse hot capacity.
    check(len(rows) == len(inlets), "wrong length")
    beta, k = (0, F(2, 3)) if fixed else (1, F(1))
    t = dt = previous = score = derivative = F(0)
    for row, h in zip(rows, inlets):
        H, T, out, left, right, a, dq, cumulative = map(number, row)
        q = T - t
        check(H == h and q > 0 and out == H - beta*q, "inlet or balance")
        check(left == H - T > 0 and right == out - t > 0, "terminal gaps")
        check(2*q == k*(left+right), "transfer law")
        check(a*(H-t) == q*(T+t-previous), "Eq. 18")
        # Q' = q + T' - t', hot out' = -beta Q'.
        # Substitute these in 2Q' = k(-T' - beta Q' - t').
        slope = k*(q-2*dt)/(2+k*(1+beta))
        check(dq == slope, "duty derivative")
        dt += slope-q
        score += a
        derivative += slope
        check(2*derivative == cumulative, "cumulative")
        t, previous = T, a
    return score, derivative


def split(data, fixed):
    check(set(data) == {"A","B","scores","heatDerivatives","costSlope"}, "keys")
    a, qa = branch(data["A"], [16]*(3 if fixed else 4), fixed)
    b, qb = branch(data["B"], [84 if fixed else 124], fixed)
    check(list(map(number, data["scores"])) == [a,b] and a == b, "equality")
    check(list(map(number, data["heatDerivatives"])) == [qa,qb], "heat")
    check(number(data["costSlope"]) == qb-qa > 0, "cost slope")
    print("fixed hot" if fixed else "finite hot", a, b, qa, qb, qb-qa)


# Polynomials in u, ascending powers. Use only addition, multiplication,
# differentiation, evaluation and the binomial theorem.
class Poly(tuple):
    def __new__(cls, *coeffs):
        values = list(map(F, coeffs))
        while len(values) > 1 and not values[-1]:
            values.pop()
        return tuple.__new__(cls, values)

    def __add__(self, other):
        other = poly(other)
        return Poly(*(self.at(i)+other.at(i) for i in range(max(len(self),len(other)))))

    __radd__ = __add__

    def at(self, i):
        return self[i] if i < len(self) else 0

    def __neg__(self):
        return Poly(*(-x for x in self))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = poly(other)
        c = [F(0)]*(len(self)+len(other)-1)
        for i, x in enumerate(self):
            for j, y in enumerate(other):
                c[i+j] += x*y
        return Poly(*c)

    __rmul__ = __mul__

    def diff(self):
        return Poly(*(list(i*self[i] for i in range(1,len(self))) or [0]))

    def value(self, x):
        return sum(c*x**i for i,c in enumerate(self))


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def line(w, stages):
    # N/D = shifted cold outlet, C/D = cumulative cost,
    # a/D^2 = previous Eq. 18 term, P/D^2 = Eq. 20.
    N, D, C, a, P = map(poly, (0,1,0,0,0))
    for hot, b, k, price in stages:
        L = 1 + w*(F(2,k)+F(1,b))
        R = 2*((hot-130)*D-N)
        M = N*L + R
        a = 2*(D*(M+N*L)-a*L)
        P = P*L*L + price*a
        C = C*L - price*w*R
        N, D = M, D*L
    return D, C, P


def bracket(polynomial, interval):
    # Restrict to u > 1/25 by linear substitution, then map (0,1) to v > 0.
    x = Poly(F(1,25), F(24,25))
    q = Poly(0)
    for a in reversed(polynomial):
        q = q*x + a
    n = len(polynomial)-1
    c = [sum(q[i]*comb(n-i,j-i) for i in range(j+1))
         for j in range(n+1)]
    signs = [x > 0 for x in c if x]
    check(sum(a != b for a,b in zip(signs,signs[1:])) == 1, "variation")
    check(len(c) == 9 and all(x < 0 for x in c[:7]) and all(x > 0 for x in c[7:]),
          "coefficient signs")
    lo,hi = map(number, interval)
    check(F('.70') < lo < hi < F('.73') and hi-lo == F('1e-8'), "width")
    check(polynomial.value(lo) < 0 < polynomial.value(hi), "endpoint signs")
    print("negative to positive", *interval, "coeff signs",
          ''.join('+' if x>0 else '-' if x<0 else '0' for x in c))


def appendix(data):
    check(set(data) == {"stationary","equal"}, "bracket keys")
    w = Poly(0,100)
    D,C,P = line(w, [(190,50,5,1),(203,30,7,F('1.2')),
                     (220,15,10,F('1.3')),(235,25,12,F('1.5'))])
    E,G,R = line(100-w, [(225,70,11,F('1.5'))])
    num,den = C*E + G*D, D*E
    bracket(num.diff()*den-num*den.diff(), data["stationary"])
    bracket(R*D*D-P*E*E, data["equal"])
    check(number(data["stationary"][1]) < number(data["equal"][0]), "order")

def expanded():
    # (A.12), first displayed fraction. Identity of polynomials with
    # individual degrees <= 3, so a grid of four values per variable suffices.
    from itertools import product
    for x,y,z,h,k in product(range(4), repeat=5):
        num = (-x*x*y*h+x*x*y*k+x*x*z*h-x*x*z*k-x*x*y*y+z*z*h*k
               +x*y*y*h-y*y*h*k-x*z*z*h+x*x*y*z-y*y*z*h+y**3*h)
        paper = (z-y)*((z+y)*h*(k-x)-(y-x)*((y+x)*h-x*x))
        check(num == paper-(z-y)*x*x*(k-x), "A.12 numerator")
    print("A.12 polynomial identity OK")


def unique(pairs):
    result = dict(pairs)
    check(len(result) == len(pairs), "duplicate keys")
    return result


def main():
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("certificate.json")
    data = json.loads(path.read_text(), object_pairs_hook=unique)
    check(set(data) == {"unit","constantHot","tableB6"}, "case keys")
    split(data["unit"], False)
    split(data["constantHot"], True)
    appendix(data["tableB6"])
    expanded()
    print("PASS")


if __name__ == "__main__":
    main()
