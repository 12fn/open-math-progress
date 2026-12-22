#!/usr/bin/env python3
"""Verify algebraic certificates over Q, with no ODE solver or external packages."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys


def require(ok, label):
    if not ok:
        raise ValueError(label)


# Sparse polynomials in commuting indeterminates. A key is a sorted word.
class Poly(dict):
    def __init__(self, v):
        if isinstance(v, dict):
            super().__init__((k, Q(x)) for k, x in v.items() if x)
        elif isinstance(v, str) and v.isalpha():
            super().__init__({v: Q(1)})
        else:
            super().__init__({"": Q(v)} if v else {})

    def __add__(self, other):
        s = dict(self)
        for key, v in Poly(other).items():
            s[key] = s.get(key, 0) + v
        return Poly(s)

    __radd__ = __add__

    def __mul__(self, other):
        s = {}
        for a, u in self.items():
            for b, v in Poly(other).items():
                key = "".join(sorted(a + b))
                s[key] = s.get(key, 0) + u*v
        return Poly(s)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + Poly(other)*(-1)

    def __rsub__(self, other):
        return other + self*(-1)


def square(x):
    return x*x


def check(c):
    require(set(c) == set("""curing adjacency initial_in_endemic_units
        equilibrium_in_endemic_units phase_projection difference_decay_ascending
        projection_square_coefficient square_remainder threshold_transverse_area
        threshold_mean_area threshold_total""".split()), "schema")
    A = c["adjacency"]
    C = c["curing"]
    require(A == [[0, 1], [1, 0]] and C == [1, 1], "model")
    u, v = c["initial_in_endemic_units"]
    e = c["equilibrium_in_endemic_units"]
    require([u, v] == [1, 0] and e == [1, 1], "witness")
    require(all(0 <= w <= h for w, h in zip([u,v],e)) and u+v > 0, "seed")
    p = Q(c["phase_projection"])
    require(p*sum(square(w) for w in e) == u*e[0]+v*e[1] and 0 < p < 1, "phase")

    r,x,y,b,m,d,q,z = map(Poly, "rxybmdqz")
    require((z-r*A[0][0])*(z-r*A[1][1])-r*r*A[0][1]*A[1][0] ==
            (z-r)*(z+r), "determinant")

    # Original RHS or RHS after division by endemic size (r-1)/r.
    def field(state, scaled):
        return [(-C[i])*state[i] + (r-(r-1 if scaled else r)*state[i]) *
                sum(A[i][j]*state[j] for j in range(2)) for i in range(2)]

    require(field(e, True) == [Poly(0), Poly(0)], "equilibrium")
    k0, k1 = c["difference_decay_ascending"]
    F, G = field([x,y], False)
    require(F-G == (k0+k1*r)*(y-x), "difference")
    H, J = field([m+d,m-d], True)
    M = (H+J)*Q(1,2)
    require(H-J == (-2)*d*(k0+k1*r), "scaled difference")
    # Clear m*q from the log(m/q) derivative identity.
    require(M*q - (r-1)*q*(1-q)*m == (r-1)*q*(m*(q-m)+square(d)), "mean")

    # Normalized squared error in endemic units, decomposed as a sum of squares.
    k = Q(c["projection_square_coefficient"])
    require(k > 0, "positive projection")
    rhs = square(x-y)*k
    for weight, (a1,a2,a3) in c["square_remainder"]:
        require(Q(weight) >= 0, "negative weight")
        rhs += square(x*a1+y*a2+b*a3)*Q(weight)
    require(rhs*sum(square(w) for w in e) == square(x-b)+square(y-b), "projection")
    f = Q(c["threshold_transverse_area"])
    g = Q(c["threshold_mean_area"])
    # Only the rational arithmetic of the limits proved on paper.
    require(k0+k1 > 0 and f > 0 and square(f*(k0+k1)) == k*square(u-v), "fast area")
    require(g*2*(k0+k1)*p == square(Q(u-v,2)), "mean area")
    require(f+g == Q(c["threshold_total"]), "total")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.json")
    try:
        check(json.loads(path.read_text()))
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError) as err:
        sys.exit("REJECT " + str(err))
    print("PASS exact network, projection, mean identity and rational constants")
