"""Checks the bounds, both tables and the worked example. Python standard library only.
Written by the page builder; shares no code with interval_check.py or the referee's programs.
Stimulus models are exact fractions. Logarithms are 60-digit decimals. A strict inequality counts only with a margin of 1e-40.
This is a high-precision test, not a proof.
usage: own_check.py [--alter lower|upper|bounded|table]   an altered statement; the program must then stop with exit code 1"""
import os, random, re, sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 60
MARGIN = D(10) ** -40
alter = sys.argv[2] if len(sys.argv) == 3 and sys.argv[1] == "--alter" else None
if len(sys.argv) > 1 and alter not in ("lower", "upper", "bounded", "table"):
    sys.exit("usage: own_check.py [--alter lower|upper|bounded|table]")
UP, DOWN = 1 + D(10) ** -6, 1 - D(10) ** -6
here = os.path.dirname(os.path.abspath(__file__))

def need(ok, text):
    if not ok:
        print("VIOLATED:", text)
        sys.exit(1)

def dec(q): return D(q.numerator) / D(q.denominator)
def ln(q): return dec(q).ln()
def less(a, b): return b - a > MARGIN
def lower(rho): return (1 + dec(rho) / ln(1 - rho)) * (UP if alter == "lower" else 1)
def upper(rho): return -dec(1 - rho) / ln(rho) * (DOWN if alter == "upper" else 1)

def split(weights, spikes):
    """Stimulus probabilities and P(spike | stimulus) -> rho, silence and spike information per bin,
    summed over the cells of the joint table: joint * ln(joint / product of marginals)."""
    rho = sum(w * f for w, f in zip(weights, spikes))
    silence = spike = D(0)
    for w, f in zip(weights, spikes):
        if w and f < 1: silence += dec(w * (1 - f)) * ln((1 - f) / (1 - rho))
        if w and f: spike += dec(w * f) * ln(f / rho)
    return rho, silence, spike

def share(weights, spikes):
    rho, a, b = split(weights, spikes)
    return rho, a / (a + b)

def r(f, rho):
    """Silence share of a stimulus with spike probability f (bounded-rates.md)."""
    if f == rho: return dec(rho)
    a = dec(f - rho) + (dec(1 - f) * ln((1 - f) / (1 - rho)) if f < 1 else 0)
    b = dec(rho - f) + (dec(f) * ln(f / rho) if f else 0)
    return a / (a + b)

# 1. near-extremal families with two stimuli: the bounds hold and cannot be moved by one part in a million
for rho in [F(1, 1000), F(1, 100), F(1, 20), F(1, 5), F(1, 2), F(4, 5), F(99, 100)]:
    need(less(dec(rho) / 2, lower(rho)), "rho/2 < lower constant")
    for k in (1, 3, 6, 12):
        e = F(1, 10 ** k)
        never, w = (1 - rho) * e, 1 - (1 - rho) * e            # a rare stimulus that never elicits a spike
        q, s = share([never, w], [F(0), rho / w])
        need(q == rho and less(lower(rho), s), "lower constant < share, rho = %s" % rho)
        need(s < lower(rho) + dec(e), "share within delta of the lower constant")
        always, w = rho * e, 1 - rho * e                       # a rare stimulus that always elicits a spike
        q, s = share([always, w], [F(1), (rho - always) / w])
        need(q == rho and less(s, upper(rho)), "share < upper constant, rho = %s" % rho)
        need(s > upper(rho) - dec(e), "share within delta of the upper constant")
print("both bounds hold and are approached (two stimuli, down to delta = 1e-12)")

# 2. random models with 2 to 9 stimuli
rng = random.Random(1223)
def model(lo=F(0), hi=F(1)):
    n = rng.randint(2, 9)
    w = [F(rng.randint(1, 50) ** rng.choice([1, 5])) for _ in range(n)]
    f = [lo + (hi - lo) * F(rng.choice([0, 1000, rng.randint(0, 1000), rng.randint(0, 30)]), 1000) for _ in range(n)]
    t = sum(w)
    return [x / t for x in w], f
count = 0
while count < 5000:
    w, f = model()
    if min(f) == max(f): continue
    rho, s = share(w, f)
    need(less(lower(rho), s) and less(s, upper(rho)) and less(dec(rho) / 2, s), "the theorem, model %s %s" % (w, f))
    m, M = r(min(f), rho), r(max(f), rho)
    need(less(m, s) and less(s, M), "bounded rates, model %s %s" % (w, f))
    need(m >= lower(rho) - MARGIN and M <= upper(rho) + MARGIN, "bounded rates lie inside the general bounds")
    count += 1
print("random models passed:", count)

# 3. bounded-rates.md: r increases; its ends are approached with smallest and largest probability exactly m and M
for _ in range(300):
    rho = F(rng.randint(1, 999), 1000)
    v = [r(f, rho) for f in sorted({F(0), F(1), rho, *(F(rng.randint(0, 10 ** 5), 10 ** 5) for _ in range(40))})]
    need(all(less(x, y) for x, y in zip(v, v[1:])), "r is increasing, rho = %s" % rho)
    need(abs(v[0] - lower(rho)) < MARGIN and abs(v[-1] - upper(rho)) < MARGIN, "r(0) and r(1)")
def three(end, other, rho, t):
    """Weights for the probabilities end, a value at distance t from rho on the other side, and other (weight t^2)."""
    mid = rho + t if end < rho else rho - t
    w = (rho - mid + t * t * (mid - other)) / (end - mid)
    return [w, 1 - w - t * t, t * t], [end, mid, other]
bump = {"bounded": UP}.get(alter, 1)
for rho, m, M in [(F(1, 5), F(1, 10), F(2, 5)), (F(1, 5), F(3, 20), F(1, 4)), (F(1, 20), F(1, 50), F(1, 5)), (F(1, 2), F(0), F(1))]:
    for k in (4, 8, 12):
        t = F(1, 10 ** k)
        w, f = three(m, M, rho, t); q, s = share(w, f)
        need(min(w) > 0 and q == rho and less(r(m, rho) * bump, s), "r(m) < share, rho = %s, m = %s" % (rho, m))
        need(s - r(m, rho) < 100 * dec(t), "share approaches r(m)")
        w, f = three(M, m, rho, t); q, s = share(w, f)
        need(min(w) > 0 and q == rho and less(s, r(M, rho)), "share < r(M), rho = %s, M = %s" % (rho, M))
        need(r(M, rho) - s < 100 * dec(t), "share approaches r(M)")
print("bounded rates: r increases, both ends are approached (three stimuli)")

# 4. the printed tables
def rows(name, columns):
    for line in open(os.path.join(here, "..", name), encoding="utf-8"):
        c = [x.strip() for x in line.strip().strip("|").split("|")]
        if len(c) == columns and re.fullmatch(r"0\.\d+", c[0]): yield c
def agrees(text, value):
    places = len(text.split(".")[1])
    return abs(D(text) - value) <= D(5) * D(10) ** -(places + 1)
def outward(text, value, up):   # the printed limit must be true as printed, and the closest such number
    step = D(10) ** -len(text.split(".")[1])
    return 0 <= (D(text) - value if up else value - D(text)) < step
n = 0
for x, half, a, b in rows("README.md", 4):
    rho = F(x)
    if alter == "table" and x == "0.5": a = "27.88%"
    need(half.endswith("%") and D(half[:-1]) == 50 * dec(rho), "README table, rho = %s: %s" % (x, half))
    for text, value, up in ((a, lower(rho), False), (b, upper(rho), True)):
        need(text.endswith("%") and outward(text[:-1], 100 * value, up), "README table, rho = %s: %s" % (x, text))
    print("rho %-5s conjectured %s  lower %.4f%%  upper %.4f%%" % (x, half, 100 * lower(rho), 100 * upper(rho)))
    n += 1
need(n == 6, "README table has 6 rows")
n = 0
for x, mM, a, b, wide in rows("bounded-rates.md", 5):
    rho = F(x); m, M = (F(y.strip()) for y in mM.split(",")); c, C = wide.split(" to ")
    for text, value in ((a, r(m, rho)), (b, r(M, rho)), (c, lower(rho)), (C, upper(rho))):
        need(agrees(text, value), "bounded-rates table: %s" % text)
    print("rho %s, m = %s, M = %s: %.4f to %.4f" % (x, m, M, r(m, rho), r(M, rho)))
    n += 1
need(n == 3, "bounded-rates table has 3 rows")

# 5. the worked example, and the value at rho = 1/2 quoted in PRIOR_WORK.md
rho, a, b = split([F(1, 2), F(1, 2)], [F(0), F(2, 5)])
two = D(2).ln()
print("example: rho %s, total %.4f bit, spikes %.4f bit, silence %.4f bit, share %.1f%%"
      % (rho, (a + b) / two, b / two, a / two, 100 * a / (a + b)))
need(rho == F(1, 5) and agrees("0.2365", (a + b) / two) and agrees("0.2000", b / two)
     and agrees("0.0365", a / two) and agrees("15.4", 100 * a / (a + b)), "worked example")
need(agrees("0.2787", 1 - 1 / (2 * two)) and abs(lower(F(1, 2)) - 1 + 1 / (2 * two)) < MARGIN, "value at 1/2")
print("ALL OWN CHECKS PASSED")
