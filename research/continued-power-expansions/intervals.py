"""Interval arithmetic for PROOF.md (s is the exponent alpha). Each PASS is a rigorous enclosure,
as far as the interval functions of mpmath are correct."""
from mpmath import iv, mp
iv.dps = 30; mp.dps = 30
I = lambda a, b=None: iv.mpf([a, a if b is None else b])
ok = True
def rep(name, c):
    global ok; ok &= bool(c); print("PASS" if c else "FAIL", name)
def pw(x, y): return iv.exp(y * iv.log(x))
def g(s, y): return y + pw(y, 1 - s)
def D(s, y): return s * s * iv.exp(-(s + 1) * iv.log(g(s, y)))
def logM(s): return (s + 1) * iv.log(s - 1) - s * iv.log(s)

# 1. The threshold s0 (Lemma 0)
lo, hi = '4.14104152541078', '4.14104152541080'
rep("M(lo) < 1 < M(hi): s0 in [%s, %s]" % (lo, hi), logM(I(lo)).b < 0 < logM(I(hi)).a)
rep("M(4) = 243/256 < 1 and M(5) = 4096/3125 > 1 (integers)", 3**5 < 4**4 and 4**6 > 5**5)

# 2. The constants at the end point (Proposition 3), for every s in [4.141, 4.142]
S = I('4.141', '4.142')
rep("4.141 < s0 < 4.142", logM(I('4.141')).b < 0 < logM(I('4.142')).a)
y0 = pw(S - 1, 1 / S)
rep("1.31 < y0 < 1.33", y0.a > 1.31 and y0.b < 1.33)
rep("s(s-1)/2^(s+1) > 0.36", (S * (S - 1) * pw(I(2), -S - 1)).a > 0.36)
rep("s^(2/(s+1)) < 1.75", pw(S, 2 / (S + 1)).b < 1.75)
rep("0.18/1.75 > 1/10, 0.69^2/2 < 0.2381, 0.5/1.2381 > 0.4, 0.4*0.67^2 > 1/6 (integers)",
    1800 > 1750 and 69**2 * 10000 < 2381 * 2 * 10000 and 50000 > 4 * 12381 and 6 * 4 * 67**2 > 100000)

# 3. D(y) < 1 below the threshold, on boxes, without the formula for the maximum (Lemma 2).
# For y >= 3: D <= s^2 y^-(s+1) <= s^2 3^-(s+1).
def cover(s0, s1, a, b, depth=0):
    """True if sup D < 1 is proved on [s0,s1] x [a,b], by bisection."""
    global boxes
    if D(I(s0, s1), I(a, b)).b < 1: boxes += 1; return True
    if depth > 40: return False
    if (s1 - s0) * 0.35 > (b - a):
        m = (s0 + s1) / 2; return cover(s0, m, a, b, depth + 1) and cover(m, s1, a, b, depth + 1)
    m = (a + b) / 2; return cover(s0, s1, a, m, depth + 1) and cover(s0, s1, m, b, depth + 1)
for s0, s1 in [(1.0, 4.0), (4.0, 4.12), (4.12, 4.138), (4.138, 4.1405)]:
    boxes = 0
    r = cover(mp.mpf(s0), mp.mpf(s1), mp.mpf(1), mp.mpf(3))
    rep("D < 1 for s in [%s, %s], 1 <= y <= 3 (%d boxes)" % (s0, s1, boxes), r)
rep("s^2 3^-(s+1) < 1 for s in [1, 4.156]",
    all((I(1 + k / 32, 1 + (k + 1) / 32)**2 * pw(I(3), -(I(1 + k / 32, 1 + (k + 1) / 32) + 1))).b < 1 for k in range(101)))

# 4. 1 - D(y) >= 0.4 (y - y0)^2 on [1,2] at the threshold, on boxes away from y0
S = I(lo, hi); y0 = pw(S - 1, 1 / S); bad = 0
for k in range(4000):
    y = I(1 + mp.mpf(k) / 4000, 1 + mp.mpf(k + 1) / 4000)
    if y.b > y0.a - 0.02 and y.a < y0.b + 0.02: continue
    if not (1 - D(S, y) - iv.mpf('0.4') * (y - y0)**2).a > 0: bad += 1
rep("1 - D >= 0.4 (y - y0)^2 on boxes with distance > 0.02 from y0, s = s0", bad == 0)

# 5. Above the threshold: enclose u, and mu = D(1+u) = D(1+v) < 1 (Lemma 5)
def T(s, x): return pw(1 + x, -s)
def cycle(s):
    u = mp.mpf(0)                       # Newton from 0
    for _ in range(200):
        t = (1 + u)**(-s); G1 = (1 + t)**(-s); d = s * s * ((1 + u) * (1 + t))**(-s - 1)
        n = u - (G1 - u) / (d - 1); done = abs(n - u) < mp.mpf(10)**-26; u = n
        if done: break
    a, b = max(u - mp.mpf(10)**-15, mp.mpf(0)), u + mp.mpf(10)**-15
    G = lambda x: T(I(s), T(I(s), I(x))) - I(x)
    d1 = D(I(s), I(1 + a, 1 + b)); d2 = D(I(s), 1 + T(I(s), I(a, b)))
    return G(a).a > 0 and G(b).b < 0 and d1.b < 1 and d2.b < 1, u, (1 + u)**(-s), mp.mpf(d1.b.a)
for s in ['4.1412', '4.15', '4.2', '4.5', '5', '6', '8', '12', '20', '50', '200']:
    c, u, v, mu = cycle(mp.mpf(s))
    rep("s=%s: u=%s v=%s mu=%s < 1" % (s, mp.nstr(u, 7), mp.nstr(v, 7), mp.nstr(mu, 7)), c)
print("ALL PASS" if ok else "SOME FAILED")
raise SystemExit(0 if ok else 1)
