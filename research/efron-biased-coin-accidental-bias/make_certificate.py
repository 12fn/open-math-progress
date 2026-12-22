"""Produce sparse interval decompositions using the proof's survival formula."""
from fractions import Fraction as Q
import json

N = 40

def generate(p):
    # m[i] is the coefficient of survival for the i-th row increment.
    mass = {0: Q(1)}
    m = {1: Q(1)}
    for i in range(2, N + 1):
        m[i] = p * (2*p-1) * mass.get(1, 0)
        nxt = {}
        for k, v in mass.items():
            if k:
                nxt[k-1] = nxt.get(k-1, 0) + v*p
            nxt[k+1] = nxt.get(k+1, 0) + v*(1-p if k else 1)
        mass = nxt
    # Absorb a positive walk at zero, propagating its survival function.
    f = [Q(0)] + [Q(1)] * N
    surv = []
    for _ in range(N-1):
        surv.append(f[1])
        f = [Q(0)] + [p*f[k-1] + (1-p)*f[k+1] for k in range(1,len(f)-1)]
    delta = {}
    for j in range(1, N+1):
        total = Q(0)
        for i in range(1,j):
            delta[i,j] = m[i] * surv[j-1-i]
            total += delta[i,j]
        delta[j,j] = 1-total
    out = []
    for (i,j),v in sorted(delta.items()):
        value = (v-delta.get((i,j+1),0)) * (2*p-1) * 20**N
        if value:
            if value.denominator != 1:
                raise ArithmeticError(value)
            out.append([i,j,value.numerator])
    return out

if __name__ == '__main__':
    print(json.dumps([generate(Q(k,20)) for k in range(10,21)], separators=(',',':')))
