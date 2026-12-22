"""Tests of the bounds in PROOF.md on extreme sequences of digits (s is the exponent alpha).
Floating point with many digits. Tests, not proofs. Also the numbers printed by Martin."""
from mpmath import mp, mpf, findroot, log, floor, cbrt, sqrt
import random, itertools
random.seed(1222); ok = True
def rep(name, c):
    global ok; ok &= bool(c); print("PASS" if c else "FAIL", name)
def threshold(): return findroot(lambda s: s*log(s) - (s+1)*log(s-1), mpf('4.14'))
def lam(s): return ((s-1)**(s+1)/s**s)**((s-1)/s)
def J(s, w):                                     # T_{a1}...T_{an}([0,1])
    x, y = mpf(0), mpf(1)
    for a in reversed(w): x, y = (a+y)**(-s), (a+x)**(-s)
    return x, y
def length(s, w): x, y = J(s, w); return y - x
def seqs(n):
    big = 10**9
    yield [1]*n
    yield [2]+[1]*(n-1)
    yield [1]*(n-1)+[2]
    yield [1,2]*(n//2)
    yield ([1,1,2]*n)[:n]
    yield ([1,1,1,2]*n)[:n]
    yield [1,big]*(n//2)
    yield [big,1]*(n//2)
    yield ([1,1,big]*n)[:n]
    yield [2 if int(i**.5)**2 == i else 1 for i in range(n)]
    for t in range(6): yield [random.choice([1,1,1,1,2,3,10**random.randint(1,12)]) for _ in range(n)]

print("A. Proposition 3: length against the bound, worst ratio")
mp.dps = 25; s0 = threshold()
def bound(s, n):
    k = n//2
    if s == s0: return (1 + mpf(k)/15)**mpf(-0.5)
    return (s*s/2**(s+1) if s <= 2 else lam(s))**k
for s in [mpf(t) for t in ('0.05', '0.5', '0.99', '1', '1.01', '1.5', '2', '2.01', '3', '4', '4.1', '4.14', '4.14104')] + [s0]:
    m = max(length(s, w)/bound(s, len(w)) for n in (1, 2, 3, 10, 61, 400) for w in seqs(n)
            if len(w) and bound(s, len(w)) > mpf(10)**-18)
    rep("s=%s ratio %s" % (mp.nstr(s, 8), mp.nstr(m, 5)), m <= 1)
for s in (mpf(2), mpf(4), s0):
    print("   s=%s: longest interval among the 4^6 words over 1, 2, 3, 7:" % mp.nstr(s, 6),
          max((length(s, w), w) for w in itertools.product((1,2,3,7), repeat=6))[1])

print("B. The end point, all ones: length times sqrt(n)")
limit = 2*(s0-1)**(1/s0)*sqrt(6/(s0**2-1))
r = [length(s0, [1]*n)*sqrt(mpf(n)) for n in (100, 1000, 10000, 100000)]
print("   n = 10^2, 10^3, 10^4, 10^5:", " ".join(mp.nstr(t, 7) for t in r), "  limit", mp.nstr(limit, 8))
rep("increasing towards the limit", r[0] < r[1] < r[2] < r[3] < limit and limit - r[3] < mpf('0.0001'))

print("C. Proposition 8 and Lemma 6: worst ratio, and the interval after 4000 ones (it contains [1+u, 1+v])")
for s in [mpf('4.1411'), mpf('4.15'), mpf('4.3'), mpf(5), mpf(8), mpf(30)]:
    u = mpf(0)                                   # Newton from 0
    for _ in range(200):
        t = (1+u)**(-s); G = (1+t)**(-s); d = s*s*((1+u)*(1+t))**(-s-1)
        n = u - (G-u)/(d-1); stop = abs(n-u) < mpf(10)**-23; u = n
        if stop: break
    v = (1+u)**(-s); mu = s*s*((1+u)*(1+v))**(-s-1); m = mpf(0)
    for n in (2, 10, 60, 400):
        for w in seqs(n):
            place = max([i+1 for i, a in enumerate(w) if a >= 2], default=0)
            if place and mu**((place-1)//2) > mpf(10)**-18: m = max(m, length(s, w)/mu**((place-1)//2))
    x, y = J(s, [1]*4000); eps = mpf(10)**-18
    rep("s=%s mu=%s ratio %s; ones: [%s, %s]" % (mp.nstr(s,6), mp.nstr(mu,6), mp.nstr(m,5), mp.nstr(1+x,6), mp.nstr(1+y,6)),
        m <= 1 and mu < 1 and x <= u + eps and y >= v - eps)

print("D. Digits to number and back")
mp.dps = 400; s0 = threshold()
def expand(s, x, n):
    out = []
    for _ in range(n):
        a = int(floor(x)); out.append(a); x -= a
        if x < mpf(10)**-60: break
        x = x**(-1/s)
    return out
def value(s, w):
    x = mpf(0)
    for a in reversed(w[1:]): x = (a+x)**(-s)
    return w[0]+x
for s in [mpf('0.5'), mpf('1.5'), mpf(3), mpf('4.14'), s0, mpf(5)]:
    good = 0
    for _ in range(30):
        w = [random.randint(-3,3)] + [random.choice([1,1,1,2,2,3,5,40]) for _ in range(60)]
        good += expand(s, value(s, w + [1,2]*150), 61) == w
    rep("s=%s: 61 digits recovered for 30 random sequences" % mp.nstr(s, 6), good == 30)

print("E. Numbers in Section 4 of Martin's paper")
mp.dps = 60
rep("cube root of 3, s=3/2", expand(mpf(3)/2, cbrt(3), 28) == [1,1,1,2,1,1,1,2,1,1,1,2,1,1,1,3,1,1,1,1,3,1,2,1,1,7,23,1])
rep("periodic value 1.44225029", mp.nstr(value(mpf(3)/2, [1]+[1,1,2,1]*60), 9) == '1.44225029')
rep("fifth root of 7, s=5: 200 ones", expand(mpf(5), mpf(7)**(mpf(1)/5), 200) == [1]*200)
x, y = J(mpf(5), [1]*3000)
rep("interval (1.06377, 1.73411) for s=5", (mp.nstr(1+x,6), mp.nstr(1+y,6)) == ('1.06377', '1.73411'))
print("ALL PASS" if ok else "SOME FAILED"); raise SystemExit(0 if ok else 1)
