#!/usr/bin/env python3
"""Checks for Theorem B of two-sided-and-equality.md: a convex table with one flat point and a
billiard path with infinitely many bounces. Standard library only, floating point: this
illustrates the construction for the first arcs and does not replace the proof.
Work by Anthropic Claude."""
import sys, cmath
from math import exp, sin, cos, tan, atan2, pi, log2

bad = 0
def report(name, ok):
    global bad
    bad += not ok
    print(("ok    " if ok else "FAIL  ") + name)
N = 1500
d = lambda k: 2.0**(-k*k)              # turning of the path at P_k
bump = lambda u: exp(-1/(1 - u*u)) if abs(u) < 1 else 0.0
MASS = sum(bump(-1 + 2*i/4000) for i in range(4001))*2/4000

def arc(k, L, w, amp, centre, eps):
    """Curvature amp*bump/(w*MASS) + eps*g on an arc of length L. Returns turning, end point, least curvature.
    g joins the small constants of neighbouring arcs smoothly; here it is taken constant on the arc."""
    kap = lambda s: amp*bump((s - centre)/w)/(w*MASS) + eps
    cuts = [0.0, centre - w, centre + w, L]
    th = x = y = 0.0; least = min(kap(0), kap(L))
    for a, b in zip(cuts, cuts[1:]):
        h = (b - a)/N
        for i in range(N):
            s = a + i*h
            k0, k1, k2 = kap(s), kap(s + h/2), kap(s + h)
            t1 = th + h*(5*k0 + 8*k1 - k2)/24          # angle at the midpoint
            t2 = th + h*(k0 + 4*k1 + k2)/6
            x += h*(cos(th) + 4*cos(t1) + cos(t2))/6
            y += h*(sin(th) + 4*sin(t1) + sin(t2))/6
            th = t2; least = min(least, k1)
    return th, x, y, least

def solve(k, eps_rel, wrong=0.0):
    """Arc k: the angles with its chord must be d_k/2 and d_(k+1)/2."""
    al, be, l = d(k)/2, d(k + 1)/2, 2.0**-k
    short, long_ = l*sin(be)/sin(al + be), l*sin(al)/sin(al + be)
    w = short/2; L = short + long_                      # fixed length and width
    eps = eps_rel*be/L
    amp, c = al + be, short
    def res(amp, c):
        th, x, y, least = arc(k, L, w, amp, c, eps)
        a = atan2(y, x)
        return (a/al - 1, (th - a)/be - 1), x, y, th, least
    for _ in range(12):
        (f1, f2), x, y, th, least = res(amp, c)
        if abs(f1) + abs(f2) < 1e-10: break
        ha, hc = amp*1e-5, w*1e-4
        (p1, p2), *_r = res(amp + ha, c); (q1, q2), *_r = res(amp, c + hc)
        a11, a21, a12, a22 = (p1 - f1)/ha, (p2 - f2)/ha, (q1 - f1)/hc, (q2 - f2)/hc
        det = a11*a22 - a12*a21
        amp -= (f1*a22 - f2*a12)/det; c -= (a11*f2 - a21*f1)/det
    c += wrong*w
    (f1, f2), x, y, th, least = res(amp, c)
    inside = amp > 0 and c - w > 0 and c + w < L
    return dict(x=x, y=y, th=th, least=least, inside=inside, shift=(c - short)/w)

def table(K, eps_rel=0.05, wrong=0.0, show=False):
    """Joins arcs 1..K. Tests: curvature positive, bump inside, path reflected at P_2..P_K."""
    pos, ang = [0j], [0.0]; good = True
    for k in range(1, K + 1):
        q = solve(k, eps_rel, wrong if k == 2 else 0.0)
        good &= q["inside"] and q["least"] > 0
        pos.append(pos[-1] + cmath.exp(1j*ang[-1])*complex(q["x"], q["y"])); ang.append(ang[-1] + q["th"])
        if show: print("      arc %d: chord %.6f, turning %.3e, least curvature %.2e, bump moved by %.4f widths"
                       % (k, abs(pos[-1] - pos[-2]), q["th"], q["least"], q["shift"]))
    for k in range(2, K + 1):                           # P_k has index k-1
        tangent = cmath.exp(-1j*ang[k - 1])
        into, out = (pos[k - 1] - pos[k - 2])*tangent, (pos[k] - pos[k - 1])*tangent
        i, o = -cmath.phase(into), cmath.phase(out)     # angles with the tangent at P_k
        good &= abs(i/o - 1) < 1e-6 and abs(o/(d(k)/2) - 1) < 1e-6
    return good, pos, ang

K = 5
ok, pos, ang = table(K, show=True)
report("arcs 1 to %d: curvature > 0 and the path is reflected at P_2 to P_%d" % (K, K), ok)
report("altered bump position on arc 2 is rejected", not table(3, wrong=0.02)[0])
report("altered (negative) added curvature is rejected", not table(2, eps_rel=-0.05)[0])

# closing arc, by radius of curvature rho(phi) = 0.05 + two positive bumps
def close(end, start_turning, positive_only=True):
    a, b = start_turning, 2*pi
    m = 4000; h = (b - a)/m
    base = sum(0.05*cmath.exp(1j*(a + (i + .5)*h)) for i in range(m))*h
    W = -end - base
    def lump(c):
        r = .25
        return sum(bump(-1 + 2*(i + .5)/800)*cmath.exp(1j*(c + r*(-1 + 2*(i + .5)/800))) for i in range(800))*2*r/800
    for c1 in [a + .3 + .1*i for i in range(60)]:
        for c2 in [c1 + 2.0, c1 + 1.0]:
            if c2 + .25 >= b: continue
            u, v = lump(c1), lump(c2)
            det = u.real*v.imag - u.imag*v.real
            p, q = (W.real*v.imag - W.imag*v.real)/det, (u.real*W.imag - u.imag*W.real)/det
            if p > 0 and q > 0: return c1, c2, p, q, abs(base + p*u + q*v + end)
    return None
got = close(pos[-1], ang[-1])
report("a closing arc with positive radius of curvature exists", got is not None and got[4] < 1e-12)
if got: print("      bumps at tangent angles %.2f and %.2f with weights %.4f and %.4f" % got[:4])
report("altered end point angle (less than half a turn left) cannot be closed", close(-1j*2 + pos[-1], pi + 0.6) is None)

# sizes: derivative j of the curvature on arc k is at most C_j 2^(-k^2+(3k+1)(j+1))
def exponent(k, j, turn=lambda k: k*k): return -turn(k) + (3*k + 1)*(j + 1)
def flat(turn): return all(exponent(k + 1, j, turn) < exponent(k, j, turn) and exponent(40, j, turn) < -500
                          for j in range(8) for k in range(12, 60))
report("curvature bounds fall to zero for derivatives 0 to 7", flat(lambda k: k*k))
report("altered turning angles 2^-3k are rejected", not flat(lambda k: 3*k))
print("      total length after P_1: %.6f; angle with the layer at P_%d: %.2e" % (sum(abs(q - p) for p, q in zip(pos, pos[1:])), K, d(K)/2))
print("FLAT-TABLE CHECK " + ("PASSED" if not bad else "FAILED")); sys.exit(bool(bad))
