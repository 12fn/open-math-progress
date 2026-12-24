#!/usr/bin/env python3
"""Checks for 'equal spacing gives the smallest gap between the zeros of f' - kf'. Python 3.9, no libraries.
Parts 1 to 3 use exact fractions. Parts 4 to 6 are tests with floating-point numbers and prove nothing."""
from fractions import Fraction as Q
import math, random, sys
random.seed(1995); bad = 0
def ok(name, cond):
    global bad
    bad += not cond
    print(('ok    ' if cond else 'WRONG ') + name, flush=True)

# ---------- 1. three zeros, by hand: f = x(x-1)(x-1-t), k = 0, square of the gap = 4(t^2+t+1)/9
def gap2(t):                      # 3x^2 - 2(2+t)x + (1+t): (difference of the zeros)^2 = discriminant/9
    return ((2*(2+t))**2 - 12*(1+t))/9
ok('1. three zeros, k = 0: gap^2 = 4(t^2+t+1)/9, least at t = 1',
   all(gap2(Q(i,7)) == 4*(Q(i,7)**2+Q(i,7)+1)/9 >= gap2(Q(1)) == Q(4,3) for i in range(7, 200)))

# ---------- 2. the key inequality of Lemma 2, exactly: T'/S' - T/S < r sqrt(S S')
def ST(z, x): return sum(1/(x-a)**2 for a in z), sum(1/(x-a)**3 for a in z)
def key(z, b, c):
    S, T = ST(z, b); S1, T1 = ST(z, c); X = T1/S1 - T/S
    return X < 0 or X*X < (c-b)**2*S*S1
def points(m):                    # m zeros, b < one of them < c
    z = [Q(0)]
    for _ in range(m-1): z.append(z[-1] + Q(random.randint(1, 60), random.choice([1, 3, 10, 30])))
    j = random.randrange(m); lo = z[j-1] if j else z[0]-9; hi = z[j+1] if j < m-1 else z[-1]+9
    f = lambda: Q(random.choice([1, 5, 50, 95, 99]), 100)
    return z, lo+(z[j]-lo)*f(), z[j]+(hi-z[j])*f()
ok('2. key inequality, 20000 random exact cases with 2 to 8 zeros', all(key(*points(random.randint(2, 8))) for _ in range(20000)))
def eq1():
    z, b, c = points(1); S, T = ST(z, b); S1, T1 = ST(z, c)
    return (T1/S1 - T/S)**2 == (c-b)**2*S*S1
ok('   with a single zero it is an equality', all(eq1() for _ in range(200)))

# ---------- 3. second derivative at a critical point, exactly, from the power series of b(a)
# G = sum over the other zeros z; choose b, c and the moving zero e so that the point is critical for some z:
# we check the formula b'' = 2p[-u(1-p)^2 + p^2 T/u^2] with u = 1/(e-b), p = u^2/(S+u^2), for all b, e by implicit differentiation
def bpp(z, e, b):
    A = z+[e]; S = sum(1/(b-a)**2 for a in A); T = sum(1/(b-a)**3 for a in A)
    d = 1/(b-e)**2/S                                    # b'
    # differentiate sum 1/(b-a_i) = const twice: sum -(b'-a_i')/(b-a_i)^2 = 0, sum [-b''/(b-a_i)^2 + 2(b'-a_i')^2/(b-a_i)^3] = 0
    return (sum(2*d*d/(b-a)**3 for a in z) + 2*(d-1)**2/(b-e)**3)/S
def formula(z, e, b):
    S, T = ST(z, b); u = 1/(e-b); p = u*u/(S+u*u)
    return 2*p*(-u*(1-p)**2 + p*p*T/(u*u))
def t3():
    z, b, c = points(random.randint(1, 6)); e = max(z+[c]) + Q(random.randint(1, 50), 7)
    return bpp(z, e, b) == formula(z, e, b) and bpp(z, e, c) == formula(z, e, c)
ok('3. formula for the second derivative of b as a function of the end zero, 2000 exact cases', all(t3() for _ in range(2000)))

# ---------- floating point from here
def zeros(a, k):                  # all zeros of f' - kf for f with the zeros a, by bisection of sum 1/(x-a_i) = k
    a = sorted(a); n = len(a); G = lambda x: sum(1/(x-t) for t in a) - k
    I = [(a[i], a[i+1]) for i in range(n-1)]
    if k < 0: I = [(a[0] + n/k - 1, a[0])] + I
    if k > 0: I = I + [(a[-1], a[-1] + n/k + 1)]
    out = []
    for lo, hi in I:
        for _ in range(60):
            m = (lo+hi)/2
            if m <= lo or m >= hi: break
            if G(m) > 0: lo = m
            else: hi = m
        out.append((lo+hi)/2)
    return out
def least(a, k): b = zeros(a, k); return min(y-x for x, y in zip(b, b[1:]))
c = lambda n, k: least(list(range(1, n+1)), k)
K = [0, .1, .3, .7, 1, 1.7, 3, 6, 15]; K = K + [-k for k in K if k]

worst = 9; tight = 9
for n in range(3, 9):
    for k in K:
        e = c(n, k)
        for _ in range(40):
            s = [1 + random.choice([0, 0, 0, .01, .3, 1, 5, 100])*random.random() for _ in range(n-1)]
            if max(s) < 1.001: continue
            a = [0]
            for x in s: a.append(a[-1]+x)
            worst = min(worst, least(a, k) - e)
ok('4. random unequal gaps >= 1, n = 3..8, 17 values of k: never below equal spacing (smallest excess %.1e)' % worst, worst > 0)

def descend(n, k):                # adversarial: random descent in the gaps
    g = [1 + random.expovariate(1) for _ in range(n-1)]; step = .5
    val = lambda g: least([sum(g[:i]) for i in range(n)], k); v = val(g)
    for _ in range(250):
        h = [max(1, x + random.gauss(0, step)*(random.random() < .5)) for x in g]; w = val(h)
        if w < v: g, v = h, w; step *= 1.3
        else: step *= .95
    return v - c(n, k)
d = [descend(n, k) for n in (3, 4, 5, 6) for k in (0, .4, 1, -2.5, 8)]
ok('   random descent, n = 3..6, 5 values of k: excess between %.1e and %.1e' % (min(d), max(d)), min(d) > -1e-9)

# ---------- 5. one zero travels to the right, through infinity, and comes back from the left: the gap has no interior minimum
def around(z, k, j):              # z fixed; gap around the fixed zero z[j]; w = 1/(position - centre)
    C = (z[0]+z[-1])/2; W = 1/((z[-1]-z[0])/2 + .02); vals = []
    for i in range(1, 160):
        w = W*(1 - i/80)
        a = z + ([C+1/w] if abs(w) > 1e-9 else [])
        b = zeros(a, k); l = [x for x in b if x < z[j]]; r = [x for x in b if x > z[j]]
        if not l or not r: vals.append(None)
        else: vals.append(min(r)-max(l))
    return vals
mins = maxs = 0
for _ in range(120):
    m = random.randint(2, 5); z = [0.]
    for _ in range(m-1): z.append(z[-1] + 1 + random.choice([0, random.expovariate(1)]))
    k = random.choice([0, random.uniform(-3, 3)])
    for j in range(m):
        v = around(z, k, j)
        for p, q, s in zip(v, v[1:], v[2:]):
            if None in (p, q, s): continue
            mins += q < p - 1e-9 and q < s - 1e-9; maxs += q > p + 1e-9 and q > s + 1e-9
ok('5. one zero moved around the circle: %d interior maxima, %d interior minima' % (maxs, mins), mins == 0 and maxs > 0)

# ---------- 6. table, and the note of the paper on fixed j
ok('6. c_n(k) decreases with n', all(c(n+1, k) < c(n, k) - 1e-9 for n in range(3, 12) for k in K if abs(k) < 5))
print('   c_n(k):  n ' + ''.join('%9d' % n for n in (3, 4, 5, 6, 8, 10)))
for k in (0, .5, 1, 2, 5): print('      k = %-4s ' % k + ''.join('%9.5f' % c(n, k) for n in (3, 4, 5, 6, 8, 10)))
r0 = lambda t: (lambda b: b[1]-b[0])(zeros([1, 2, 3, 4+t], -1))
ok('   for a FIXED pair the statement is false: first gap for the zeros 1,2,3,4+t, k = -1: %.5f (t=0) > %.5f (t=50)' % (r0(0), r0(50)), r0(0) > r0(50))

# ---------- planted errors: false statements must be recognised
print('planted errors (each must be found):')
pl = [('gap^2 is least at t = 2', all(gap2(Q(i,7)) >= gap2(Q(2)) for i in range(7, 200))),
      ('key inequality with half of the right side', all((lambda z, b, c: (lambda S, T, S1, T1: (T1/S1-T/S) < 0 or 4*(T1/S1-T/S)**2 < (c-b)**2*S*S1)(*ST(z, b), *ST(z, c)))(*points(2)) for _ in range(500))),
      ('equal spacing gives the LARGEST smallest gap', all(least([0, 1, 2+t], 0) <= c(3, 0) for t in (.5, 1, 2))),
      ('c_n(k) does not depend on k', abs(c(4, 0) - c(4, 1)) < 1e-6)]
for name, val in pl: ok('   found: ' + name, not val)
print('ALL CHECKS PASSED' if not bad else '%d CHECKS FAILED' % bad); sys.exit(bad > 0)
