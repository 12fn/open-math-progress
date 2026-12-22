#!/usr/bin/env python3
"""Writes certificates-1.json and certificates-2.json into the current folder: exact rational upper and lower certificates for the
best quadratic bound at many (k, R, sigma). Needs mpmath. The checker does not use this file."""
import json
from fractions import Fraction as F
from mpmath import mp, mpf, sqrt, findroot
mp.dps = 70
EPS = mpf(10)**-13

def fr(z, digits=60):
    z = mpf(z)
    if z == 0: return F(0)
    e = int(mp.floor(mp.log10(abs(z))))
    sc = digits - e
    n = int(mp.nint(z * mpf(10)**sc))
    return F(n, 10**sc) if sc >= 0 else F(n * 10**(-sc))

def optimum(k, R):
    x = k*k; A = x+1; B = x+4
    L1 = A**3/x; L2 = B**3/x
    r = sqrt((5*x-4)/(5*x+11)); rho = sqrt(L2/L1); l = L1/R
    q = lambda m: ((l*rho*(rho+2*r-r*r*rho)-2)*m**4 + 2*(l*(r*r+2*r*rho-rho**2)-2*r*r)*m**3
        + (2*(1-r**4)-l*(rho-r)*(r**3+3*r*r*rho+3*r+rho))*m**2
        + 2*r*r*(2-l*(rho**2+2*r*rho-r*r))*m + r*r*(2*r*r-l*(r*r+2*r*rho-1)))
    lo, hi = mpf(0), mpf(1)
    assert q(lo) > 0 > q(hi)
    for _ in range(240):
        mid = (lo+hi)/2
        if q(mid) > 0: lo = mid
        else: hi = mid
    m = (lo+hi)/2
    v = (r+m*rho)/(rho*(r*r+m)); u = r*rho*v
    a = 2*(1+m)/(1+m*m)
    P = R-L1*(2*u-u*u)
    return dict(m=m, u=u, v=v, a=a, b=m*a, w=(a-1)/(8*R*P), s=A*A/k*u, t=B*B/k*v)

def certificate(kF, RF, sF):
    k, R, sg = [mpf(z.numerator)/z.denominator for z in (kF, RF, sF)]
    o = optimum(k, R); x = k*k; A = x+1; B = x+4
    # upper certificate: V, slightly inside the feasible set
    w = fr(o['w']); c5 = fr(o['t']**2*o['w']/sg); c3 = fr(o['s']**2*o['w']/sg*(1+EPS))
    xF = kF*kF; AF = xF+1; BF = xF+4
    al = 4*(3+xF)/AF*c3-4*xF/BF*c5; be = 4*(xF-5)/AF*c3-4*(xF-8)/BF*c5
    c9 = 9*(al+be)/32
    f2 = lambda z: mpf(z.numerator)/z.denominator
    s = sqrt(sg*f2(c3)/f2(w)); t = o['t']; wm = f2(w)
    c1 = fr(2*(4*A*s*wm/k*(1-EPS)-2*R*wm-2*wm*s*s/A)); c2 = fr(4*B*t*wm/k*(1-EPS)-2*R*wm-2*wm*t*t/B)
    U = 1+((2*c1-1/RF)**2/(16*w)+(8*c2-2/RF)**2/(64*w))*(1+F(1, 10**14))
    V = {'t02': c1, 't04': c2, 'p11*p11': c3, 'p12*p12': c5, 't11*t11': w, 't12*t12': w,
         't02*t02': 2*w, 't04*t04': 2*w, 'p01*p03': c9,
         'p01*p01': (c9+al)/6, 'p03*p03': F(3, 2)*(c9+be)}
    # lower certificate: a linear functional on polynomials of degree <= 3
    sh = 1-EPS
    z2 = fr(sh*o['a']/(16*R*o['w'])); z4 = fr(sh*o['b']/(32*R*o['w']))
    h1 = 8*z2/kF; h2 = -16*z4/kF                         # E p11 t11, E p12 t12
    y1 = fr(f2(h1)/o['s']); x1 = None
    # d = E p03^2, a = E p01^2 = (729-eps) d
    # c3 row: -2 sg A p11^2 + 2 sg k/A h1 + k(x+3)/A T1 - 3k(x-5)/A T3 = 0
    ratio = 729-F(1, 10**11)
    T1c = -F(4, 3)*sF/kF*ratio; T3c = 36*sF/kF
    d = (2*sF*AF*y1-2*sF*kF/AF*h1)/(kF*(xF+3)/AF*T1c-3*kF*(xF-5)/AF*T3c)
    T1 = T1c*d; T3 = T3c*d
    y2 = (-2*sF*kF/BF*h2-kF**3/BF*T1+3*kF*(xF-8)/BF*T3)/(2*sF*BF)
    G22 = z2*z2*(1+F(1, 10**15)); G44 = z4*z4*(1+F(1, 10**15))
    n2 = fr(f2(h2)**2/f2(y2)*(1+EPS/1000))
    n1 = (2*RF*kF*(h1-h2)-2*BF*n2-16*G22-64*G44)/(2*AF)
    E22 = 8*G22/kF; E44 = -16*G44/kF; X24 = z2*z4
    M = {'1': F(1), 't02': z2, 't04': z4, 'p11*p11': y1, 'p11*t11': h1, 't11*t11': n1,
         'p12*p12': y2, 'p12*t12': h2, 't12*t12': n2, 'p01*p01': ratio*d, 'p03*p03': d,
         'p01*p03': -(ratio+81)*d/30, 't02*t02': G22, 't04*t04': G44, 't02*t04': X24,
         'p11*p01*p12': T1, 'p11*p12*p03': T3, 'p11*t11*t02': E22, 'p12*t12*t04': E44,
         'p01*t11*t12': (-2*AF*n1+2*RF*kF*h1-2*kF*E22)/kF,
         'p11*t11*t04': 40*X24/kF,
         'p11*p11*t02': (-(sF*AF+AF)*h1+sF*kF/AF*n1+RF*kF*y1)/kF,
         'p12*p12*t04': ((sF*BF+BF)*h2+sF*kF/BF*n2+RF*kF*y2)/(2*kF)}
    st = lambda D: {a_: f"{b_.numerator}/{b_.denominator}" for a_, b_ in D.items()}
    return {'k': str(kF), 'R': str(RF), 'sigma': str(sF), 'U': f"{U.numerator}/{U.denominator}", 'V': st(V), 'moments': st(M)}

ks = ['10032/10000', '1004/1000', '105/100', '11/10', '3/2', '2', '205/100', '3', '10', '100']
mult = ['1000001/1000000', '21/20', '2', '8', '1000']
sig = ['1/100', '1', '10', '10000']
out = []
for ki in ks:
    k = F(ki); km = mpf(k.numerator)/k.denominator; x = km**2
    L1 = (x+1)**3/x; L2 = (x+4)**3/x
    Rp = -mpf(15)/(2*(5*x-4))*L1+sqrt((11+5*x)/(5*x-4)*L1*L2)
    for mu in mult:
        mf = F(mu); R = fr(Rp*mf.numerator/mf.denominator, 9)
        for sg in sig: out.append(certificate(k, R, F(sg)))
out.append(certificate(F(2), F(147), F(1)))   # the example in README.md
for i, part in enumerate((out[:101], out[101:]), 1):
    with open(f'certificates-{i}.json', 'w') as h: json.dump(part, h, indent=0)
print(len(out), 'certificates')
