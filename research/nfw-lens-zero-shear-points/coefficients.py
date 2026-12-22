"""Exact redundant coefficient check of HK (30),(31),(35),(36),(46).
Pairs represent real and imaginary parts. Only integer arithmetic is used.
"""
from itertools import product


def mul(a, b):
    x, y = a
    u, v = b
    return (x*u-y*v, x*v+y*u)


def components(a, factor):
    x, y = mul(a, factor)
    return x, -y


def check(x, y, d):
    X, Y, q2 = x*x, y*y, 1-d
    z, qB = (x, y), (q2*x, y)
    m, P, U = X+Y, X-Y-d, 2*x*y
    C, bar = (P, U), (P, -U)
    assert components(qB, bar) == (x*(q2*(X-d)+(1+d)*Y), y*((1-2*d)*X+Y+d))
    assert components(z, bar) == (x*(m-d), y*(m+d))
    assert components((y, -x), bar) == (-y*(m+d), x*(m-d))
    bar2 = mul(bar, bar)
    delta = (m+d)**2-4*d*X
    assert components(C, bar2) == (delta*P, delta*U)
    re, im = mul(z, qB)
    twice_V = (q2*P-4*re, q2*U-4*im)
    assert components(twice_V, bar2) == (
        4*d*(X-1)*(P*P-4*X*Y)-(3+d)*P**3+12*X*Y*(d-1)*P,
        U*((m+d)*((5*d-3)*X-3*(1+d)*Y+(5-3*d)*d)-4*d*X*(1+d)))
    E, L = P*(m*m-d*d)-8*d*X*Y, (m+d)**2-4*d*(Y+d)
    assert components((-P-2*d, -U), bar2) == (-E, -U*L)
    assert components((-U, P+2*d), bar2) == (U*L, -E)
    if x == 0:
        assert (2*P, twice_V, -2*(P+2*d)) == (
            -2*(Y+d), ((3+d)*Y-d*q2, 0), 2*(Y-d))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for point in product(range(7), range(7), range(5)):
        check(*point)
    print('All coefficient identities passed on the 7 x 7 x 5 integer grid.')

