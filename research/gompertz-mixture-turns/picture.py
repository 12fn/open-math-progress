"""Draws picture.svg: the death rate of two mixtures and where it falls. Standard Python only.
python3 picture.py > picture.svg      draws
python3 picture.py --check FILE       compares FILE with a new drawing; numbers may differ by one unit in the last digit printed"""
import re
import sys
from math import exp, log

if not __debug__:
    sys.exit("do not run with -O")
# groups: share at the start, death rate at the start, factor per time unit
LEFT = [(0.1, 0.001, 2), (0.3, 0.02, 2), (0.6, 0.4, 2)]
RIGHT = [(0.8, 0.1, 2), (0.2, 5e-7, 16)]


def rate(groups, t):
    x = []
    for s, a, g in groups:
        b = log(g)
        h = a * exp(b * t)
        x.append((h, log(s) - (h - a) / b))
    m = max(l for _, l in x)
    return sum(h * exp(l - m) for h, l in x) / sum(exp(l - m) for _, l in x)


def turns(groups, end, n=4000):
    """times at which the rate changes between rising and falling"""
    d = lambda t: rate(groups, t + 1e-6) - rate(groups, t - 1e-6)
    out = []
    for i in range(1, n):
        lo, hi = end * i / n, end * (i + 1) / n
        up = d(lo) > 0
        if (d(hi) > 0) != up:
            for _ in range(30):
                mid = (lo + hi) / 2
                if (d(mid) > 0) == up:
                    lo = mid
                else:
                    hi = mid
            out.append(lo)
    return out


L, R = turns(LEFT, 9), turns(RIGHT, 7.2)
for got, want in ((L, (1.586, 3.414, 6.006, 7.665)), (R, (3.691, 4.548, 6.416, 6.650))):
    assert len(got) == 4 and all(abs(x - y) < 0.001 for x, y in zip(got, want)), "turns of the examples"

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 430" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The death rate of a mixture falls twice although it rises in every group</title>
<desc id="d">Two panels, time across, death rate upwards on a logarithmic scale. Left: three groups whose rates all double in every time
unit, drawn as three parallel straight lines. The rate of the whole population rises, falls from time 1.59 to 3.41, rises, falls from 6.01 to
7.66 and rises again. Right: two groups; the rate of one doubles and that of the other grows sixteenfold in every time unit, so the
two straight lines cross. The rate of the whole falls from 3.69 to 4.55 and from 6.42 to 6.65.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.hot{fill:#b8430a}.band{fill:#c2570c;fill-opacity:.13}
.c{fill:none;stroke-linejoin:round}.all{stroke:#257de0;stroke-width:3}.fall{stroke:#c2570c;stroke-width:4.5}.grp{stroke:#8a8a8a;stroke-width:1.3;stroke-dasharray:5 4}
.rule{stroke:#e2e2e2}.axis{stroke:#666;stroke-width:1.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.hot{fill:#f08a45}.band{fill:#ea7a2f;fill-opacity:.2}
.all{stroke:#4a9bf0}.fall{stroke:#ea7a2f}.grp{stroke:#8f8f8f}.rule{stroke:#383838}.axis{stroke:#a5a5a5}}
</style>
<rect class="bg" width="900" height="430"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD, MID, END = ' font-size="16" font-weight="600"', ' text-anchor="middle"', ' text-anchor="end"'


def panel(x0, title, sub, groups, tt, tmax, lo, hi, ticks, tstep, names):
    """x0 = left border; the rate runs from 10^lo to 10^hi"""
    left, right, top, bottom = x0 + 50, x0 + 410, 84, 376
    X = lambda t: left + (right - left) * t / tmax
    Y = lambda v: bottom - (bottom - top) * (log(v, 10) - lo) / (hi - lo)
    text(x0, 32, title, "ink", BOLD)
    text(x0, 54, sub, "sub")
    for v, name in ticks:
        add(f'<path class="rule" d="M{left} {Y(v):.1f}H{right}"/>')
        text(left - 8, Y(v) + 5, name, "sub", END)
    for a, b in ((tt[0], tt[1]), (tt[2], tt[3])):
        add(f'<rect class="band" x="{X(a):.1f}" y="{top}" width="{X(b) - X(a):.1f}" height="{bottom - top}"/>')
        text((X(a) + X(b)) / 2, top - 6, "falls", "hot", MID)
    for (s, a, g), (t, dx, dy, name) in zip(groups, names):
        f = lambda v: (log(v) - log(a)) / log(g)
        t1, t2 = max(0, f(10 ** lo)), min(tmax, f(10 ** hi))
        add(f'<path class="c grp" d="M{X(t1):.1f} {Y(a * g ** t1):.1f}L{X(t2):.1f} {Y(a * g ** t2):.1f}"/>')
        text(X(t) + dx, Y(a * g ** t) + dy, name, "sub", ' font-size="13"')
    curve = lambda a, b, n: "M" + "L".join(f"{X(t):.1f} {Y(rate(groups, t)):.1f}" for t in (a + (b - a) * i / n for i in range(n + 1)))
    add(f'<path class="c all" d="{curve(0, tmax, 300)}"/>')
    for a, b in ((tt[0], tt[1]), (tt[2], tt[3])):
        add(f'<path class="c fall" d="{curve(a, b, 50)}"/>')
    add(f'<path class="axis" d="M{left} {bottom}H{right}"/>')
    for i in range(int(tmax / tstep + 1e-9) + 1):
        text(X(i * tstep), bottom + 19, str(i * tstep), "sub", MID)
    text((left + right) / 2, bottom + 40, "time", "sub", MID)


panel(20, "Three groups, same pace: two falls", "death rate; every group doubles per time unit", LEFT, L, 9, -3, 1,
      [(0.001, "0.001"), (0.01, "0.01"), (0.1, "0.1"), (1, "1"), (10, "10")], 1,
      [(4.1, 8, 14, "group 1"), (0.45, 8, 16, "group 2"), (3.7, 8, 16, "group 3")])
panel(470, "Two groups, different paces: two falls", "death rate; one doubles, one grows 16-fold per time unit", RIGHT, R, 7.2, -2, 3,
      [(0.01, "0.01"), (0.1, "0.1"), (1, "1"), (10, "10"), (100, "100"), (1000, "1000")], 1,
      [(1.1, -28, -16, "group A"), (3.9, 10, 10, "group B")])
add("</svg>")
svg = "\n".join(out) + "\n"
if sys.argv[1:2] == ["--check"] and len(sys.argv) == 3:
    num = r"-?\d+(?:\.\d+)?"
    old = open(sys.argv[2], encoding="utf-8").read()
    assert re.sub(num, "#", old) == re.sub(num, "#", svg), "picture.svg: text or shape differs from a new drawing"
    a, b = ([float(x) for x in re.findall(num, s)] for s in (old, svg))
    assert len(a) == len(b) > 1000 and all(abs(x - y) <= 0.11 for x, y in zip(a, b)), "picture.svg: a number differs"
    print("picture.svg agrees with a new drawing,", len(a), "numbers")
elif len(sys.argv) == 1:
    sys.stdout.write(svg)
else:
    sys.exit("usage: picture.py [--check FILE]")
