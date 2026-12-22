"""Independent rational sign and quadrature checks. No external packages."""
from fractions import Fraction as F
from math import comb, isqrt

p = [F(1), F("1.0424"), F("0.24590"), F("0.0089270")]
q = [F(1), F("1.1138"), F("0.29663"), F("0.014362")]


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def positive_derivative():
    # Collect contributions p_i q_j q_k directly in 2 sqrt(1+x) Q^3 R'.
    h = [F(0)] * 10
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            for k, c in enumerate(q):
                d = i+j+k
                t = a*b*c*(1+6*(i-j))
                u = 2*(i+j-2*k)*t
                h[d] += t+u
                if d:
                    h[d-1] += u
    require(h[0] == F(1,2500) and h[9] > 0)
    # x = (r+(r+1)t)/((8-r)+(7-r)t), r=0,...,7.
    for r in range(8):
        coeff = [F(0)] * 10
        for d, a in enumerate(h):
            for i in range(d+1):
                for j in range(10-d):
                    coeff[i+j] += (a * comb(d,i)*r**(d-i)*(r+1)**i
                                   * comb(9-d,j)*(8-r)**(9-d-j)*(7-r)**j)
        require(min(coeff) > 0)
    print("PASS five digits: all 80 transformed coefficients positive")


scale = 10**24


def reference(z):
    # Simpson's rule for 1/sqrt(0.7+0.3*(1+u)^3), u in [0,z].
    require(0 < z <= 3)
    n = 32768
    den = z.denominator*n
    num = z.numerator
    total = 0
    for i in range(n+1):
        weight = 1 if i in (0,n) else 4 if i%2 else 2
        floor_value = isqrt((10*den**3*scale**2)//(7*den**3+3*(den+i*num)**3))
        total += weight*floor_value
    step = z/n
    lower = step*total/(3*scale)
    rem = z*step**4*10**6/180
    return lower-rem, lower+z/scale+rem


def endpoint(z):
    # 2 Phi(x_z) / sqrt(0.3*(1+z))
    x = F(7,3)/(1+z)**3
    def value(v):
        return sum(a*x**i for i,a in enumerate(v))
    factor = 2*value(p)/value(q)
    root = isqrt((scale**2*F(10,3)/(1+z)).__floor__())
    return factor*root/scale, factor*(root+1)/scale


def certify(z, start):
    a, b = endpoint(F(0))
    c, d = endpoint(z)
    l, u = reference(z)
    require(0 < l <= u and a > d)
    low, high = 100*((a-d)/u-1), 100*((b-c)/l-1)
    end = F(start)+F(1,10**8)
    require(F(start) < low <= high < end)
    print(f"PASS five digits: z={z}, error in ({start}, {float(end):.8f})%")


if __name__ == "__main__":
    positive_derivative()
    certify(F(1), "0.00628754")
    certify(F(3), "0.00414641")
    certify(F(3,100), "0.02072921")
