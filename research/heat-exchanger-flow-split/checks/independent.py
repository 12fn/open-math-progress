"""Second set of checks, sharing no code with check.py. Needs sympy.

Parts 1-6 are exact. Parts 7-9 are floating point and only support the
sentences on practical size and on the logarithmic mean.
"""
import math
import random
import sympy as sp

R = sp.Rational
w, u = sp.symbols("w u", positive=True)


def ok(condition, text):
    if not condition:
        raise SystemExit("FAILED: " + text)
    print("ok  ", text)


def zero(expr):
    return sp.cancel(sp.together(expr)) == 0


def raw(stages, rate, feed=0):
    """Solve the raw heat balances of one line, symbolically in the flow.
    stages: (hot inlet, hot capacity rate or None if the hot side is
    constant, UA). Returns the lists of duties and cold outlets."""
    Q, T, Y = sp.symbols("Q T Y")
    before, duties, colds = sp.Integer(feed), [], []
    for H, b, K in stages:
        hot = Y - H if b is None else Q - b*(H - Y)
        s = sp.solve([Q - rate*(T - before), hot,
                      Q - K*((H - T) + (Y - before))/2], [Q, T, Y], dict=True)[0]
        duties.append(sp.cancel(s[Q]))
        before = sp.cancel(s[T])
        colds.append(before)
    return duties, colds


def terms(colds, hots, feed, corrected):
    """Printed terms (18), or the corrected ones."""
    out, before = [], 0
    for T, H in zip(colds, hots):
        T, H = T - feed, H - feed
        up = sum(out) if corrected else (out[-1] if out else 0)
        out.append((T - before)*(T + before - up)/(H - before))
        before = T
    return out


print("1. The step from one exchanger to the next, for any upstream line")
c, H = sp.symbols("c H", positive=True)
t = sp.Function("t")(w)                       # cold inlet as a function of w
rise = 2*(H - t)/(1 + c*w)
S = 2*sp.diff(w*t, w)
ok(zero(2*sp.diff(w*rise, w) - rise/(H - t)*(2*t + rise - S)),
   "corrected term = 2 dQ/dw")
q = w*rise
total = w*t + q
r = 2/(1 + c*w)
ok(zero(sp.diff(total, w, 2) - ((1 - r)*sp.diff(w*t, w, 2)
        - c*r**3/2*(H - t) + (2*r - r**2)*sp.diff(t, w))),
   "second derivative of the heat, section 5 of proof.md")

print("2. Whole lines of up to 6 exchangers, random data and prices, exact")
rng = random.Random(20261222)
for n in range(1, 7):
    st = [(R(rng.randint(20, 90)), rng.choice([None, R(rng.randint(1, 9), 2)]),
           R(rng.randint(1, 9), 3)) for _ in range(n)]
    pr = [R(rng.randint(-4, 9), 2) for _ in range(n)]
    Q, T = raw(st, w)
    at = {w: R(rng.randint(1, 9), 4)}
    slope = sum(p*sp.diff(x, w).subs(at) for p, x in zip(pr, Q))
    good = terms([x.subs(at) for x in T], [s[0] for s in st], 0, True)
    ok(2*slope == sum(p*a for p, a in zip(pr, good)), f"{n} exchangers")

print("3. Examples from the raw balances")
F1 = [(R(16), R(1), R(1))]*4, [(R(124), R(1), R(1))]
F2 = [(R(16), None, R(2, 3))]*3, [(R(84), None, R(2, 3))]
for (A, B), printed, slopes, cost in ((F1, (31, 31), (R(12), R(31, 2)), R(7, 2)),
                                      (F2, (21, 21), (R(19, 2), R(21, 2)), 1)):
    got = []
    for line in (A, B):
        Q, T = raw(line, w)
        cold = [x.subs(w, 1) for x in T]
        got.append((sum(terms(cold, [s[0] for s in line], 0, False)),
                    sum(terms(cold, [s[0] for s in line], 0, True)),
                    sp.diff(sum(Q), w).subs(w, 1)))
    ok(tuple(g[0] for g in got) == printed, f"{len(A)} against 1: printed sums {printed}")
    ok(tuple(g[2] for g in got) == slopes, f"{len(A)} against 1: heat derivatives {slopes}")
    ok(tuple(g[1] for g in got) == tuple(2*s for s in slopes), "corrected sums are twice these")
    ok(got[1][2] - got[0][2] == cost, f"cost slope {cost}")

print("4. Three exchangers: the paper, the patent application, the student code")
x, y, z, h, k, l = sp.symbols("x y z h k l")
a1 = x**2/h
a2 = (y - x)*(y + x - a1)/(k - x)
right = (z - y)*(z + y - (a1 + a2))/(l - y)
line2 = (z - y)*(z + y - a2)/(l - y)
line1 = (-x**2*y*h + x**2*y*k + x**2*z*h - x**2*z*k - x**2*y**2 + z**2*h*k
         + x*y**2*h - y**2*h*k - x*z**2*h + x**2*y*z - y**2*z*h + y**3*h) \
        / (h*(-y*k + k*l + x*y - x*l))
ok(zero(line1 - right), "(A.12), first line = corrected third term")
ok(zero(line2 - line1 - (z - y)*x**2/((l - y)*h)), "(A.12), second line minus first line")
patent = (x**2*(y*l - z*y + h*l - k*l + z*k - h*z) + y**2*h*(z - x - l + k)
          + z**2*h*(x - k)) / (h*(x*l + k*y - k*l - x*y))
ok(zero(patent - a1 - a2 - right), "patent application p. 15, closed formula = corrected sum")
ok(zero(a1 + a2 + line2 - patent - (z - y)*x**2/((l - y)*h)),
   "patent application p. 15, general recursion minus closed formula")
T0, T1, T2, T3, Th1, Th2, Th3 = sp.symbols("T0:4 Th1:4")
DJT1 = ((T1-T0)**2*((T2-T0)*(Th3-T0)-(T3-T0)*(T2-T0)+(Th1-T0)*(Th3-T0)-(Th2-T0)*(Th3-T0)
        + (T3-T0)*(Th2-T0)-(Th1-T0)*(T3-T0)) + (((T2-T0)**2)*(Th1-T0)*((T3-T0)-(T1-T0)-(Th3-T0)+(Th2-T0)))
        + ((T3-T0)**2)*(Th1-T0)*((T1-T0)-(Th2-T0))) / ((Th1-T0)*((-(Th2-T0)*(Th3-T0))-(T1-T0)*(T2-T0)
        + (T1-T0)*(Th3-T0)+(Th2-T0)*(T2-T0)))
shift = {T1: x+T0, T2: y+T0, T3: z+T0, Th1: h+T0, Th2: k+T0, Th3: l+T0}
ok(zero(DJT1.subs(shift, simultaneous=True) - patent), "Aaltvedt 2012 p. 95, DJT1 = patent formula")
v = {x: 8, y: 12, z: 14, h: 16, k: 16, l: 16}
ok((patent.subs(v), (a1 + a2 + line2).subs(v)) == (19, 21), "hot 16, cold 8, 12, 14: closed formula 19, recursion 21")

print("5. Table B.6: both roots, from the raw balances and a Sturm count")
BA = [(190, 50, 5, 1), (203, 30, 7, R(6, 5)), (220, 15, 10, R(13, 10)), (235, 25, 12, R(3, 2))]
BB = [(225, 70, 11, R(3, 2))]


def lines(prices=True):
    res = []
    for data, rate in ((BA, 100*u), (BB, 100*(1 - u))):
        Q, T = raw([tuple(map(R, d[:3])) for d in data], rate, 130)
        p = [d[3] if prices else 1 for d in data]
        pa = terms(T, [d[0] for d in data], 130, False)
        ca = terms(T, [d[0] for d in data], 130, True)
        res.append([sum(a*b for a, b in zip(p, s)) for s in (Q, pa, ca)])
    return res


(QA, PA, CA), (QB, PB, CB) = lines()
J = sp.cancel(sp.together(-QA - QB))
for f, name, lo, hi in ((sp.diff(J, u), "derivative of the cost", R(71411946, 10**8), R(71411947, 10**8)),
                        (PB - PA, "printed equality", R(71670621, 10**8), R(71670622, 10**8)),
                        (CB - CA, "corrected equality", R(71411946, 10**8), R(71411947, 10**8))):
    num = sp.Poly(sp.fraction(sp.together(sp.cancel(sp.together(f))))[0], u)
    ok(num.count_roots(R(3, 62), 1) == 1 and num.count_roots(lo, hi) == 1,
       f"{name}: one root in (3/62, 1), between {float(lo)} and {float(hi)}")

print("6. Loss in Table B.6 with the arithmetic mean")
best, prt, pub = (J.subs(u, s) for s in (R("0.714119466"), R("0.716706219"), R("0.7152")))
print("     cost %.4f (optimum) %.4f (printed rule) %.4f (0.7152)" % (best, prt, pub))
ok(round(float(1e6*(prt - best)/-best), 1) == 4.7, "loss 4.7 parts per million")


def ternary(f, lo, hi):
    for _ in range(200):
        m, n = lo + (hi - lo)/3, hi - (hi - lo)/3
        if f(m) < f(n):
            hi = n
        else:
            lo = m
    return (lo + hi)/2


def bisect(f, lo, hi):
    s = f(lo) > 0
    for _ in range(200):
        m = (lo + hi)/2
        if (f(m) > 0) == s:
            lo = m
        else:
            hi = m
    return (lo + hi)/2


def am(X, Y):
    return (X + Y)/2


def lm(X, Y):
    return (X + Y)/2 if abs(X - Y) < 1e-9*(X + Y) else (X - Y)/math.log(X/Y)


def solve(data, rate, feed, mean):
    """Duties and cold outlets in floating point, for any mean."""
    before, Qs, Ts = feed, [], []
    for H, b, K, *_ in data:
        top = min(rate, b)*(H - before)*(1 - 1e-13)
        Q = bisect(lambda q: K*mean(H - before - q/rate, H - before - q/b) - q, 0.0, top)
        before += Q/rate
        Qs.append(Q)
        Ts.append(before)
    return Qs, Ts


def study(A, B, w0, feed, mean, lo, hi):
    """Optimal split, and splits where printed and corrected sums agree."""
    A, B = ([tuple(map(float, d)) for d in s] for s in (A, B))

    def cost(s):
        return -sum(d[3]*q for D, W in ((A, s*w0), (B, (1 - s)*w0))
                    for d, q in zip(D, solve(D, W, feed, mean)[0]))

    def gap(s, corrected):
        v = [sum(d[3]*a for d, a in zip(D, terms(solve(D, W, feed, mean)[1], [d[0] for d in D], feed, corrected)))
             for D, W in ((A, s*w0), (B, (1 - s)*w0))]
        return v[0] - v[1]
    s = [ternary(cost, lo, hi), bisect(lambda s: gap(s, False), lo, hi), bisect(lambda s: gap(s, True), lo, hi)]
    return [(x, cost(x)) for x in s]


print("7. Table B.6 with the logarithmic mean (floating point)")
s = study(BA, BB, 100, 130, lm, .6, .8)
for name, (split, cost) in zip(("optimum", "printed rule", "corrected rule"), s):
    print("     %-15s split %.5f cost %.4f loss %.3f = %.4f %%"
          % (name, split, cost, cost - s[0][1], 100*(cost - s[0][1])/-s[0][1]))
ok(round(s[1][1] - s[0][1], 2) == .60 and round(s[2][1] - s[0][1], 2) == .40, "losses 0.60 and 0.40")

print("8. The four-against-one example, both means (floating point)")
UA, UB = [(16, 1, 1, 1)]*4, [(124, 1, 1, 1)]
for mean, name, split, loss in ((am, "arithmetic", -.1214, .27), (lm, "logarithmic", -.1043, .23)):
    s = study(UA, UB, 2, 0, mean, .35, .65)
    f = lambda e: -sum(solve([tuple(map(float, d)) for d in UA], 1 + e, 0., mean)[0]
                       + solve([tuple(map(float, d)) for d in UB], 1 - e, 0., mean)[0])
    slope = (f(1e-4) - f(-1e-4))/2e-4
    best = s[0]
    lost = 100*(best[1] + 77)/best[1]
    print("     %-12s best u %.4f heat %.4f, loss at u=0 %.3f %%, cost slope %.5f"
          % (name, 2*best[0] - 1, -best[1], lost, slope))
    ok(round(2*best[0] - 1, 4) == split and round(lost, 2) == loss and abs(slope - 3.5) < 1e-4, name)

print("9. Data of Aaltvedt 2013, Tables 6.1 and 6.2 (floating point)")


def und(X, Y):
    return ((X**(1/3) + Y**(1/3))/2)**3


TA, TB = [(190, 50, 5, 1), (203, 30, 7, 1.2), (220, 15, 10, 1.3), (235, 25, 12, 1.5)], [(210, 70, 9, 1.4)]
for mean, name in ((am, "arithmetic"), (und, "Underwood"), (lm, "logarithmic")):
    s = study(TA, TB, 100, 130, mean, .5, .95)
    print("     %-12s optimum %.4f, printed rule %.4f, corrected rule %.4f" % (name, *(p[0] for p in s)))
print("     Table 6.3 there has 0.6415 (optimum) and 0.7066 (rule). We do not reproduce")
print("     these values and do not use them as evidence.")
print("INDEPENDENT CHECKS PASSED")
