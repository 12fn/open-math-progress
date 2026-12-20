"""Untrusted proposal of decimal enclosures. Uses Decimal exp/log via **."""
from decimal import Decimal as D, getcontext
getcontext().prec = 80


def powers(t):
    return (D(2)**t, (D(2)/3)**t, (D(1)/2)**t, (D(1)/3)**t, (D(1)/4)**t, (D(4)/9)**t)


def F(t):
    u, w, _, c, d, _ = powers(t)
    return 4*u+4*w+2*c+d-11


def A(t):
    u, w, v, c, _, _ = powers(t)
    return u+2*w+c-v-3


def endpoints(f):
    l, h = 7*10**17, 8*10**17
    while h-l > 1:
        m = (h+l)//2
        if f(D(m)/10**18) < 0:
            l = m
        else:
            h = m
    return [D(x)/10**18 for x in (l, h)]


for t in [D('0.75'), D('0.8'), *endpoints(F), *endpoints(A)]:
    print(format(t, '.18f') if t not in (D('0.75'), D('0.8')) else t, *(int(v*10**27) for v in powers(t)))
