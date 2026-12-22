#!/usr/bin/env python3
"""At k = 2, R = 147 the quartic has Galois group S4 over K = Q(kappa), kappa^2 = 8192/3875.
Method: reduce modulo primes where kappa exists, and read off factor degrees of a squarefree quartic.
A pattern {4} gives a 4-cycle (hence transitivity) and {1,3} a 3-cycle; together they force S4.
Standard library only."""
import sys
from fractions import Fraction as F
k2, R = F(4), F(147)
r2 = (5*k2-4)/(5*k2+11); rho2 = ((k2+4)/(k2+1))**3; l = (k2+1)**3/k2/R
kap2 = r2*rho2
# coefficients as (rational part, kappa part), from the highest power of m down
Q = [(l*(rho2-kap2)-2, 2*l), (2*(l*(r2-rho2)-2*r2), 4*l),
     (2*(1-r2*r2)-l*(3*kap2+rho2-r2*r2-3*r2), -l*(1*r2-3*r2+3-1)),
     (2*r2*(2-l*(rho2-r2)), -4*r2*l), (r2*(2*r2-l*(r2-1)), -2*r2*l)]
def pmod(a, b, p):
    a = a[:]
    while len(a) >= len(b):
        c = a[0]*pow(b[0], -1, p) % p
        for i in range(len(b)): a[i] = (a[i]-c*b[i]) % p
        a.pop(0)
    while a and a[0] == 0: a.pop(0)
    return a
def gcd(a, b, p):
    while b: a, b = b, pmod(a, b, p)
    return a
def mul(a, b, f, p):
    o = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): o[i+j] = (o[i+j]+x*y) % p
    while o and o[0] == 0: o.pop(0)
    return pmod(o, f, p) if len(o) >= len(f) else o
def frob(g, f, p):
    res, e, b = [1], p, g
    while e:
        if e & 1: res = mul(res, b, f, p)
        b = mul(b, b, f, p); e >>= 1
    return res
def sub(a, b, p):
    n = max(len(a), len(b)); a = [0]*(n-len(a))+a; b = [0]*(n-len(b))+b
    o = [(x-y) % p for x, y in zip(a, b)]
    while o and o[0] == 0: o.pop(0)
    return o
def pattern(f, p):
    """degrees of the irreducible factors of a squarefree quartic mod p"""
    der = [c*(4-i) % p for i, c in enumerate(f[:-1])]
    if len(gcd(f, der, p)) != 1: return None
    h = [1, 0]; fixed = []
    for _ in range(2):
        h = frob(h, f, p); d = sub(h, [1, 0], p)
        fixed.append(4 if not d else len(gcd(f, d, p))-1)
    n1 = fixed[0]; n2 = (fixed[1]-n1)//2; rest = 4-n1-2*n2
    return tuple([1]*n1+[2]*n2+([rest] if rest else []))
def prime(n): return n > 1 and all(n % d for d in range(2, int(n**.5)+1))
seen = {}
for p in range(11, 3000):
    if not prime(p) or any(z.denominator % p == 0 for c in Q for z in c) or kap2.denominator % p == 0: continue
    K = kap2.numerator*pow(kap2.denominator, -1, p) % p
    for y in range(1, p):
        if y*y % p != K: continue
        f = [(a.numerator*pow(a.denominator, -1, p)+b.numerator*pow(b.denominator, -1, p)*y) % p for a, b in Q]
        if f[0] == 0: continue
        pt = pattern(f, p)
        if pt and pt not in seen: seen[pt] = (p, y, f)
    if (4,) in seen and (1, 3) in seen: break
for pt, (p, y, f) in seen.items(): print('degrees', pt, 'mod', p, 'with kappa =', y, 'coefficients', f)
# brute-force confirmation of the two decisive patterns
def value(f, z, p):
    v = 0
    for c in f: v = (v*z+c) % p
    return v
ok = (4,) in seen and (1, 3) in seen
if ok:
    p, y, f = seen[(1, 3)]; ok &= sum(value(f, z, p) == 0 for z in range(p)) == 1
    p, y, f = seen[(4,)]
    mon = [c*pow(f[0], -1, p) % p for c in f]
    ok &= all(value(f, z, p) for z in range(p))
    for b in range(p):            # no factorisation (m^2+bm+c)(m^2+em+g)
        for c in range(p):
            e = (mon[1]-b) % p; g = (mon[2]-c-b*e) % p
            if (b*g+c*e) % p == mon[3] and c*g % p == mon[4]: ok = False
# kappa irrational, and the coefficient formulas match the real quartic
ok &= any(int(round(v**.5))**2 != v for v in (kap2.numerator, kap2.denominator))
r, rho, L = float(r2)**.5, float(rho2)**.5, float(l); kp = r*rho
real = [L*rho*(rho+2*r-r*r*rho)-2, 2*(L*(r*r+2*r*rho-rho**2)-2*r*r), 2*(1-r**4)-L*(rho-r)*(r**3+3*r*r*rho+3*r+rho),
        2*r*r*(2-L*(rho**2+2*r*rho-r*r)), r*r*(2*r*r-L*(r*r+2*r*rho-1))]
ok &= all(abs(float(a)+float(b)*kp-c) < 1e-12 for (a, b), c in zip(Q, real))
print('Galois group is S4:', ok); sys.exit(0 if ok else 1)
