"""Locate the extremum using Decimal and emit small candidate certificates.
Exploratory only. The proof and checkers need no assumptions about this search.
"""
from decimal import Decimal as R, getcontext
import json
getcontext().prec = 55

def root(f, start, stop):
    a, b = R(start), R(stop)
    for _ in range(143):
        m = (a + b) / 2
        if f(m) > 0:
            a = m
        else:
            b = m
    return (a+b)/2

def evaluate(rho):
    c = 1 / rho
    def H(t):
        return (4+3*t+t*t)*(-t).exp()
    def short(t):
        return (3+2*t+t*t/2)*(-t).exp()
    l = root(lambda t: H(t)-c, 2, 3)
    gain = (c-short(l))*(-l).exp()
    x = root(lambda u: gain+(H(u)-2*c)*(-u).exp(), 1, '1.54')
    ratio = (3-2*(-x).exp()-x*(-l).exp()) / (4-(-x).exp()*short(x)-x*(-l).exp()*short(l))
    return x, l, ratio

def box(t, eps='1e-29'):
    return [str(t-R(eps)), str(t+R(eps))]

def generate():
    rho = R('0.68524')
    for _ in range(6):
        x, l, rho = evaluate(rho)
    print('Exploration only', x, l-x, rho)
    bracket = []
    for r in box(rho, '1e-24'):
        x, l, _ = evaluate(R(r))
        bracket.append(dict(ratio=r, x=box(x), l=box(l)))
    with open('roots.json', 'w') as f:
        json.dump(bracket, f, indent=2)
        f.write('\n')
    d = 2048
    with open('finite.json', 'w') as f:
        json.dump(dict(D=d, n=round(x*d), m=round((l-x)*d), jackpot=10**6,
                       lower='0.6852488491048', upper='0.6852488491049'), f, indent=2)
        f.write('\n')

if __name__ == '__main__':
    generate()
