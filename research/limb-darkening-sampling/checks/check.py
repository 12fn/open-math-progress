"""Standalone proof checker. No sampler, trig, CAS or floating math."""
import json
import sys
from fractions import Fraction as Q
from functools import lru_cache


def require(ok, why):
    if not ok:
        raise ValueError(why)


@lru_cache(None)
def panel(i, tail):
    # Exact integral of truncated reciprocal-square polynomial in local x.
    # D(c+x)=a+b*x+d*x^2. Numerator 1, or (c+x)^2 on reciprocal tail.
    c = Q(2*i+1, 32)
    d = Q(1,2) if tail else Q(1)
    b = 2*d*c-Q(4,3)
    a = d*c*c-Q(4,3)*c+(1 if tail else Q(1,2))
    rho = (abs(b)/32 + d/1024)/a
    require(a > 0 and rho < 1, "invalid convergence bound")
    n = 48
    err = (n+2)*rho**(n+1)/((1-rho)**2*a*a)
    poly = [Q(0)]*(2*n+3)
    power = [c*c,2*c,Q(1)] if tail else [Q(1)]
    for j in range(n+1):
        new = [Q(0)]*(len(power)+2)
        for k, v in enumerate(power):
            poly[k] += (j+1)*v
            new[k+1] -= b*v/a
            new[k+2] -= d*v/a
        power = new
    return c, [v/(a*a*(i+1)) for i,v in enumerate(poly)], err


@lru_cache(None)
def integrate(i, stop, tail):
    c, co, err = panel(i, tail)

    def primitive(x):
        s = Q(0)
        for v in reversed(co):
            s = (s+v)*x
        return s

    p = primitive(stop-c)-primitive(Q(-1,32))
    margin = err*(stop-Q(i,16))
    return p-margin, p+margin


@lru_cache(None)
def mass(t, tail=False):
    require(0 <= t <= 1, "outside integration range")
    a = b = Q(0)
    for i in range(16):
        if Q(i,16) >= t:
            break
        l, h = integrate(i, min(t, Q(i+1,16)), tail)
        a += l
        b += h
    return a,b


def root(q, n):
    a,b = Q(0),Q(1)
    for _ in range(100):
        m = (a+b)/2
        if m**n < q:
            a = m
        else:
            b = m
    return a,b


def binary(s):
    x = float.fromhex(s)
    require(s == x.hex(), "noncanonical binary64")
    return Q(x)


def case(data, D, E):
    require(set(data) == {"inputs","angle","branch","coefficients"}, "case format")
    u,w,h = map(binary,data["inputs"])
    require(all(0 < q < 1 for q in (u,w,h)), "cube")
    a,b = map(Q,data["angle"])
    require(0 <= a < b and b-a <= Q(1,2**52), "width")
    r,R = root(w,3)
    p,P = root(w*w*h**3,6)
    if data["branch"] == "endpoint":
        require(a <= u*D <= u*E <= b <= 12, "endpoint enclosure")
        y,Y = 2*a*p/3,2*b*P/3
        x,X = a*p/3-P,b*P/3-p
    else:
        require(data["branch"] == "vertex" and u*D > 12 and b <= 1, "branch")
        require(mass(a)[1] <= (1-u)*D and mass(b)[0] >= (1-u)*E, "inverse CDF")
        l,L = a*a-4*b/3+Q(1,2), b*b-4*a/3+Q(1,2)
        require(l > 0, "singular")
        x,X = p/(2*L), P/(2*l)
        y,Y = 8*a*x/3,8*b*X/3
    c,d,e = map(binary,data["coefficients"])
    # Use original profile, including the conditional interior check.
    require(d < 0 and c > 0 and 2*c+3*d+4*e > 0 and 0 < c+d+e < 1, "physical")
    require(8*e <= -3*d or 32*c*e > 9*d*d, "minimum")
    for value,lo,hi in [(c,r+y-X,R+Y-x),(d,-Y,-y),(e,x,X)]:
        require(value-Q(1,10**12) < lo <= hi < value+Q(1,10**12), "output error")
    return u


def check(c):
    i,j = mass(Q(1))
    t,v = mass(Q(1), True)
    D,E = i+12,j+12
    A,B = i+t,j+v
    require(0 < A <= B < D <= E, "ordering")
    boxes = dict(D=(D,E),A=(A,B),full=(D/9,E/9),cut=(A/9,B/9),
                 percent=(100*A/E,100*B/D),endpoint=(12/E,12/D))
    require(set(c) == set(boxes) | {"cases"}, "format")
    for key,(lo,hi) in boxes.items():
        q = Q(c[key])
        require(q*10**18 % 1 == 0 and max(abs(q-lo),abs(q-hi))*2*10**18 < 1, key)
    us = [case(d,D,E) for d in c["cases"]]
    require(len(us) == len(set(us)) == 12 and min(us) < Q(1,1000)
            and max(us) > Q(999,1000), "coverage")


if __name__ == "__main__":
    with open(sys.argv[1] if len(sys.argv)>1 else "certificate.json") as f:
        check(json.load(f))
    print("Verified six 18-place roundings and 12 direction/output certificates.")
