"""Second reading of the two parts that came from the referee: Theorem A7 (speed for socks) and the fair-coin version B5.
Written by the AI session that built this page. Shares no code with the other programs. Tests, not a proof. Needs mpmath.
usage: second_reading.py              runs all tests
       second_reading.py --altered    three altered statements; each must be caught"""
import sys, random
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import mpmath as mp
mp.mp.dps = 50

class Wrong(Exception): pass
def need(ok, what):
    if not ok: raise Wrong(what)

# ---------- socks: f_n(c) from the finite sum (19) of the paper, l(c) from the complementary error function
def f(n, c):
    r = mp.sqrt(n); x = c/(c+r); y = (1-x)/n
    s = mp.mpf(0); w = mp.mpf(1)                         # w = (k+1)! C(n,k) y^k
    for k in range(n+1):
        s += w
        w *= (k+2)*mp.mpf(n-k)/(k+1)*y
        if w < mp.mpf(10)**-45: break
    return c*c/(1+c*c) - x*x*s
def moments(c, m):                                       # int_0^oo t^k exp(-ct-t^2/2) dt, k = 0..m
    v = [mp.sqrt(mp.pi/2)*mp.exp(c*c/2)*mp.erfc(c/mp.sqrt(2))]
    v.append(1-c*v[0])
    for k in range(1, m): v.append(k*v[k-1]-c*v[k])
    return v
def l(c): return c*c/(1+c*c) - c*c*moments(c, 1)[1]
def top(g, lo, hi, tol=mp.mpf(10)**-20):
    q = (mp.sqrt(5)-1)/2; a, b = mp.mpf(lo), mp.mpf(hi); u, v = b-q*(b-a), a+q*(b-a); gu, gv = g(u), g(v)
    while b-a > tol:
        if gu < gv: a, u, gu = u, v, gv; v = a+q*(b-a); gv = g(v)
        else: b, v, gv = v, u, gu; u = b-q*(b-a); gu = g(u)
    return (a+b)/2, max(gu, gv)

def speed(third):
    cs, l0 = top(l, 1, 2)
    kappa = cs**2*third*moments(cs, 4)[4]
    prev = mp.mpf(0)
    for n in range(1, 41):                               # D_n strictly increases
        d = top(lambda c: f(n, c), .5, 4, mp.mpf(10)**-12)[1]; need(prev < d < l0, "D_n increases, n=%d" % n); prev = d
    gaps = {}
    for n in (400, 1600, 6400, 25600):
        c, d = top(lambda c: f(n, c), 1, 2, mp.mpf(10)**-14); r = mp.sqrt(n)
        need(l(c)-d <= l0-d <= l0-f(n, cs), "sandwich"); gaps[n] = r*(l0-d)
    ext = [2*gaps[4*n]-gaps[n] for n in (400, 1600, 6400)]    # removes a term of order 1/sqrt n
    print("socks: c* =", mp.nstr(cs, 15), " l0 =", mp.nstr(l0, 18), " kappa =", mp.nstr(kappa, 12))
    print("   sqrt(n)(l0-D_n):", [mp.nstr(gaps[n], 8) for n in gaps], " extrapolated:", [mp.nstr(e, 9) for e in ext])
    need(abs(ext[-1]-kappa) < 1e-5 and abs(ext[-1]-kappa) < abs(ext[0]-kappa)/8, "the scaled gap tends to kappa")
    for n in (1, 2, 5, 30, 1000):                        # the two inequalities under the integral
        for i in range(1, 161):
            t = mp.mpf(i)/8; r = mp.sqrt(n)
            H = ((1+t/r)*mp.exp(-t/r))**n; H2 = ((1+t/mp.sqrt(n+1))*mp.exp(-t/mp.sqrt(n+1)))**(n+1); g = r*(H-mp.exp(-t*t/2))
            need(H2 < H and 0 <= g <= t**3/3*H and H <= (1+t)*mp.exp(-t)*(1+mp.mpf(10)**-40), "domination n=%d t=%s" % (n, t))

# ---------- fair coin: exact chain, states = colours held on the left, colours held on the right
def coin(p):
    m = len(p)
    @lru_cache(None)
    def go(L, R):
        stay = F(0); v = [F(0)]*m
        for i in range(m):
            for own, other, nxt in ((L, R, (L | 1 << i, R)), (R, L, (L, R | 1 << i))):
                w = p[i]/2
                if other >> i & 1: v[i] += w
                elif own >> i & 1: stay += w
                else:
                    u = go(*nxt)
                    for k in range(m): v[k] += w*u[k]
        return [z/(1-stay) for z in v]
    return go(0, 0)
def Fcoin(n, c):                                         # X(0)-Y(0) for p(n,x), c = x sqrt n/(1-x); survival chance 2e^-u - e^-2u
    r = mp.sqrt(n); g = lambda u: 2*mp.exp(-u)-mp.exp(-2*u)
    return c*c/(1+c*c) - mp.quad(lambda t: 2*c*(mp.exp(-c*t)-mp.exp(-2*c*t))*g(t/r)**n, [0, 1, 2, 4, 8, 16, 40])

def fair(cut, falls=True):
    mp.mp.dps = 20
    x = F(3, 5); y = coin((x, F(1, 5), F(1, 5))); c = mp.mpf(3)/mp.sqrt(2)
    d = x*x/(x*x+2*F(1, 25))-y[0]
    need(abs(Fcoin(2, c)-mp.mpf(d.numerator)/d.denominator) < 1e-15, "race = draw by draw")
    rnd = random.Random(11); sets = pairs = 0; low = mp.inf
    @lru_cache(None)
    def bound(n, q): return Fcoin(n, mp.sqrt(mp.mpf(q.numerator)/q.denominator))
    laws = [[F(7, 10), F(1, 10), F(1, 10), F(1, 10)], [F(1, 2)]+[F(1, 6)]*3]
    for _ in range(60):
        m = rnd.randint(2, 5); w = [rnd.choice((1, 2, 3, 5, 8, 20, rnd.randint(1, 60))) for _ in range(m)]
        laws.append([F(a, sum(w)) for a in w])
    for p in laws:
        m = len(p); y = coin(tuple(p)); need(sum(y) == 1, "total chance 1"); s2 = sum(a*a for a in p)
        for i in range(m):
            for j in range(m):
                if p[i] > p[j]:
                    pairs += 1; a, b = y[i]/p[i]**2, y[j]/p[j]**2
                    need(a < b if falls else a > b, "Y_i/p_i^2 falls as p_i grows")
        for k in range(1, m):
            for S in combinations(range(m), k):
                A = sum(p[i]**2 for i in S); B = s2-A; d = A/s2-sum(y[i] for i in S)
                g = bound(m-1, A/B)-cut-mp.mpf(d.numerator)/d.denominator; sets += 1; low = min(low, g)
                need(g > -1e-15, "X(S)-Y(S) <= F_n(c)")
    J = lambda a: mp.sqrt(mp.pi)/2*mp.exp(a*a/4)*mp.erfc(a/2)
    ls = top(lambda c: c*c/(1+c*c)-2*c*(J(c)-J(2*c)), 1, 2.5, mp.mpf(10)**-9)[1]
    tops = [top(lambda c: Fcoin(n, c), .8, 4, mp.mpf(10)**-4)[1] for n in (1, 2, 4, 9, 100, 10**4)]
    need(all(a < b for a, b in zip(tops, tops[1:]+[ls])) and ls-tops[-1] < .004, "maxima rise to l*")
    print("fair coin:", len(laws), "laws exact,", pairs, "ratios,", sets, "sets, smallest gap", mp.nstr(low, 3))
    print("   maxima for n = 1, 2, 4, 9, 100, 10000:", [mp.nstr(a, 7) for a in tops], " l* =", mp.nstr(ls, 13))

if __name__ == "__main__":
    if "--altered" in sys.argv:
        for name, run in (("kappa with 1/2 in place of 1/3", lambda: speed(mp.mpf(1)/2)),
                          ("fair-coin bound lowered by 0.001", lambda: fair(mp.mpf("0.001"))),
                          ("Y_i/p_i^2 rises with p_i", lambda: fair(0, False))):
            try: run()
            except Wrong as e: print("caught:", name, "--", e)
            else: sys.exit("NOT CAUGHT: "+name)
        print("all 3 altered statements caught")
    else:
        speed(mp.mpf(1)/3); fair(0); print("second reading: all tests passed")
