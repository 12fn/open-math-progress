"""Gaussian interpolation weights rounded down, using integer bounds."""
from math import isqrt
from functools import lru_cache

B = 1 << 192
Q = 1 << 64


def atan_bounds(p):
    # arctan(1/p), rounded terms through index 59, then next term
    s = sum(((-1)**i*B)//((2*i+1)*p**(2*i+1)) for i in range(60))
    assert B < 121*p**121
    return s, s+61


def density_zero():
    a, b = atan_bounds(5)
    e, f = atan_bounds(239)
    lo, hi = 16*a-4*f, 16*b-4*e
    return isqrt(B**3//(2*hi)), isqrt(B**3//(2*lo))+1


@lru_cache(None)
def call(d, j):
    # B * E[(Z-j/(2d))^+], signed j
    if j < 0:
        l, u = call(d, -j)
        return l+(-j*B)//(2*d), u-((j*B)//(2*d))
    r = 2*d
    # exp(-x^2/2) + x * int_0^x exp(-t^2/2) dt
    # = 1 + sum_{i>=1} (-1)^(i-1) (x^2/2)^i / (i! (2i-1))
    a, b, s = B, 1, B
    for i in range(1, 321):
        a *= -j*j
        b *= 2*r*r*i
        s += (-a)//(b*(2*i-1))
    assert j*j <= 2*r*r*320 and abs(a)<b and s>0
    l, u = density_zero()
    return (s*l//B-j*B//(2*r)-1, (s+321)*u//B+1-j*B//(2*r))


def weights(d, half):
    row = []
    for i in range(-10*d+half, 10*d+1):
        j = 2*i-half
        a, b = call(d,j-2)
        c, e = call(d,j)
        f, g = call(d,j+2)
        low = max(0, (a+f-2*e)*d*Q//B)
        assert low < Q and (b+g-2*c)*d*Q <= (low+2)*B
        row.append(low)
    assert row == row[::-1] and 0 <= Q-sum(row) < Q
    return row


def data(d):
    return ''.join(' '.join(map(str,weights(d,h)))+'\n' for h in (0,1))


if __name__ == '__main__':
    import sys
    print(data(int(sys.argv[1])),end='')
