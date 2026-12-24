"""The numbers printed in README.md, from the definition: S(t) = sum s_i exp(-(a_i/b_i)(e^(b_i t) - 1)), rate = -S'(t)/S(t).
s_i = shares at the start t = 0, a_i = death rate of group i at the start. (i) Interval arithmetic: the rate really goes up and
down as stated; (ii) the turns, by bisection on the slope at 50 digits; (iii) the thresholds in the README tables, from the
formula and from the rate itself; (iv) the conversion between the shares at the start and the shares at z = 0."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("usage: check_example.py")
from pathlib import Path
from mpmath import mp, iv, mpf, exp, log, sqrt, isfinite
mp.dps = iv.dps = 50
D = mpf
# name: groups (share, rate at the start, factor per time unit), printed turns (time, rate, share alive), points for the intervals
EX = {
 "three groups, same pace": ([("0.1", "0.001", 2), ("0.3", "0.02", 2), ("0.6", "0.4", 2)],
    [("1.586", "0.4271", "0.572"), ("3.414", "0.1804", "0.328"), ("6.006", "0.4871", "0.140"), ("7.665", "0.2480", "0.0756")],
    ["0", "1.586", "3.414", "6.006", "7.665", "9"]),
 "two groups, different paces": ([("0.8", "0.1", 2), ("0.2", "0.0000005", 16)],
    [("3.691", "0.5490", "0.342"), ("4.548", "0.4629", "0.221"), ("6.416", "22.41", "1.78e-5"), ("6.650", "10.23", "4.74e-7")],
    ["0", "3.691", "4.548", "6.416", "6.65", "7"]),
 "two groups, same pace, one stretch": ([("0.5", "0.01", 2), ("0.5", "0.2", 2)],
    [("2.531", "0.2911", "0.593"), ("4.007", "0.2090", "0.409")], ["0", "2.531", "4.007", "6"]),
 "two groups, same pace, no fall": ([("0.5", "0.01", 2), ("0.5", "0.1", 2)], [], ["0", "1", "2", "3", "4", "5", "6"]),
}
def parts(G, t, m=mp):
    f = m.mpf; num = den = f(0)
    for s, a, g in G:
        b = m.log(f(g)); h = f(a)*m.exp(b*f(t)); w = f(s)*m.exp((f(a)-h)/b); num += w*h; den += w
    return num/den, den
def slope(G, t): h = D(10)**-20; return (parts(G, t+h)[0]-parts(G, t-h)[0])/(2*h)
same = lambda x, printed: abs(D(x)-D(printed)) <= D(10)**(int(printed.split('e')[1]) if 'e' in printed else 0)*D(10)**-len(printed.split('e')[0].split('.')[1])*D('0.5')
certified = 0
for name, (G, want, pts) in EX.items():
    assert sum(D(s) for s, _, _ in G) == 1
    v = [parts(G, t, iv)[0] for t in pts]
    signs = [1 if x.b < y.a else -1 if x.a > y.b else 0 for x, y in zip(v, v[1:])]
    assert signs == ([1, -1]*(len(want)//2)+[1] if want else [1]*6), "rises and falls of the example: "+name; certified += 1
    # all turns on a grid, then bisection
    ts = [D(pts[-1])*i/700 for i in range(701)]; s = [slope(G, t) for t in ts]; assert all(isfinite(x) for x in s), "a value is not a number"
    got = []
    for i in range(700):
        if (s[i] > 0) != (s[i+1] > 0):
            lo, hi = ts[i], ts[i+1]
            for _ in range(60):
                mid = (lo+hi)/2
                if (slope(G, mid) > 0) == (s[i] > 0): lo = mid
                else: hi = mid
            got.append((lo,)+parts(G, lo))
    assert len(got) == len(want), "number of turns of the example: "+name
    for g, w in zip(got, want): assert all(same(x, y) for x, y in zip(g, w)), "printed turns of the example: "+name
    print(name, "| turns (time, rate, share alive):", [tuple(mp.nstr(x, 5) for x in g) for g in got])
assert certified == 4
# (iii) README table of 4.1 and 4.2: ratio of the rates, critical share x rate ratio, critical share ratio, least rate at a fall over b
TABLE = [("2", "403", "202", "8.00"), ("5", "20.1", "4.02", "1.25"), ("20", "9.12", "0.456", "0.222"), ("100", "7.69", "0.0769", "0.0408")]
fmt = lambda x, w: mp.nstr(x, len(w.replace('.', '').lstrip('0')), strip_zeros=False).rstrip('.') == w
for rho, c, p, low in TABLE:
    r = D(rho); crit = exp(2*(r+1)/(r-1))
    assert fmt(crit, c) and fmt(crit/r, p) and fmt(4*r/(r-1)**2, low), "README table of thresholds"
    z0 = (log(crit/r)+log(r))/(r-1)             # where the rate is flat at the critical share
    for f, want in (("0.99", False), ("1.01", True)):
        R = lambda z: z*(exp(-z)+r*D(f)*crit/r*exp(-r*z))/(exp(-z)+D(f)*crit/r*exp(-r*z))
        x = [R(z0*exp(D(i)/400)) for i in range(-400, 401)]
        assert any(u > w for u, w in zip(x, x[1:])) == want, "threshold of the README table"
assert D("7.38") < exp(D(2)) < D("7.39")
# the two examples with shares 50 % and 50 %: both sides of condition 1, shares converted
for a1, a2, left, right in (("0.01", "0.1", "11.39", "11.52"), ("0.01", "0.2", "26.31", "9.12")):
    r = D(a2)/D(a1); assert same(r*exp((D(a2)-D(a1))/log(D(2))), left) and same(exp(2*(r+1)/(r-1)), right), "both sides of condition 1"
    assert (r*exp((D(a2)-D(a1))/log(D(2))) > exp(2*(r+1)/(r-1))) == (a2 == "0.2")
# (iv) conversion p_i = s_i exp(a_i/b): the three-group example against the turns of z -> z E(z)
G = EX["three groups, same pace"][0]; b = log(D(2)); th = [D(a)/b for _, a, _ in G]; p = [D(s)*exp(x) for (s, _, _), x in zip(G, th)]
for t in ("0.5", "3", "7"):
    z = exp(b*D(t)); q = b*z*sum(u*x*exp(-x*z) for u, x in zip(p, th))/sum(u*exp(-x*z) for u, x in zip(p, th))
    assert abs(q-parts(G, t)[0]) < D(10)**-40, "conversion of the shares"
    q = b*z*sum(D(g[0])*x*exp(-x*z) for g, x in zip(G, th))/sum(D(g[0])*exp(-x*z) for g, x in zip(G, th))
    assert abs(q/parts(G, t)[0]-1) > D("0.001"), "the conversion should matter"
# the README prints these numbers
text = (Path(__file__).resolve().parent.parent/"README.md").read_text(encoding="utf-8")
rows = [f"| {a} | {b} | {mp.nstr(100*D(c), 3)}% |" for a, b, c in EX["three groups, same pace"][1]]+[f"| {r} | {p} | {low} b |" for r, _, p, low in TABLE]
rows += ["3.691 to 4.548", "6.416 to 6.650", "2.531 to 4.007", "11.39", "11.52", "26.31", "9.12"]
for x in rows: assert x.replace("7.56%", "7.6%") in text, "not in README.md: "+x
print("thresholds of the README table and the conversion of the shares: right"); print("check_example: PASSED")
