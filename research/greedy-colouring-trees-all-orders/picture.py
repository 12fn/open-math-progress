"""Draws picture.svg: all trees with up to 13 vertices, and the bound of the theorem.
Standard Python only. Run: python3 picture.py > picture.svg
For every tree T the height is E2(T) - (1 - 1/e^2) n. The values come from exact polynomials."""
from fractions import Fraction as F
from functools import lru_cache
from math import exp

NMAX, TOP = 13, .62
L = exp(-2)
V0 = 6 * L - 13 / 24


def mul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else F(0)) - (b[i] if i < len(b) else F(0)) for i in range(n)]


def prod(factors):
    r = [F(1)]
    for f in factors:
        r = mul(r, f)
    return r


def primitive(a):
    return [F(0)] + [x / (i + 1) for i, x in enumerate(a)]


@lru_cache(None)
def arm(t):
    """1 - A, 1 - B, 1 - A - B for the arm t (a sorted tuple of arms): A, B = chance of colour 1, 2 before time t"""
    x, y, z = products(t)
    a, b = primitive(x), primitive(sub(y, z))
    return sub([F(1)], a), sub([F(1)], b), sub(sub([F(1)], a), b)


def products(arms):
    c = [arm(s) for s in arms]
    return [prod(q[i] for q in c) for i in range(3)]


def lost(t, up=()):
    """expected number of vertices with colour 3 or more in the part below the root of t; up: the arm above the root"""
    arms = t + up
    x, y, z = products(arms)
    q = 1 - sum(primitive(x)) - sum(primitive(y)) + sum(primitive(z))
    for i, c in enumerate(t):
        q += lost(c, (tuple(sorted(t[:i] + t[i + 1:] + up)),))
    return q


def plus_leaf(t):
    yield tuple(sorted(t + ((),)))
    for i, c in enumerate(t):
        for d in plus_leaf(c):
            yield tuple(sorted(t[:i] + (d,) + t[i + 1:]))


def free_trees():
    level = {()}
    for n in range(2, NMAX + 1):
        level = {min(forms(t)) for s in level for t in plus_leaf(s)}
        yield n, level


def forms(t):
    """rooted forms, by moving the root to a neighbour"""
    seen, stack = {t}, [t]
    while stack:
        s = stack.pop()
        for i, c in enumerate(s):
            u = tuple(sorted(c + (s[:i] + s[i + 1:],)))
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return seen


def path(n):
    t = ()
    for _ in range(n - 1):
        t = (t,)
    return t


out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 520" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">No tree lies below the line</title>
<desc id="d">For every tree with 2 to 13 vertices, the expected number of vertices with the first two colours, minus 0.86466 times the
number of vertices. All points lie on or above the line 0.27035. Only one point lies on the line: the tree with six vertices and the
legs 1, 2, 2. The path is close to 0.33 from six vertices on. Trees with values above 0.62 are left out.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.dot{fill:#9a9a9a;fill-opacity:.55}.p{fill:#257de0}.q{fill:#c2570c}.rule{stroke:#dcdcdc}
.bound{stroke:#c2570c;stroke-width:2}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.dot{fill:#8c8c8c}.p{fill:#4a9bf0}
.q{fill:#ea7a2f}.rule{stroke:#383838}.bound{stroke:#ea7a2f}}
</style>
<rect class="bg" width="900" height="520"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def at(n, v):
    return 110 + 58 * (n - 2), 440 - 1000 * (v - .25)


text(40, 32, "First two colours: expected number of vertices, minus 0.86466 n", "ink", ' font-size="16" font-weight="600"')
for v in (.3, .4, .5, .6):
    y = at(2, v)[1]
    add(f'<path class="rule" d="M80 {y:.0f}H780"/>')
    text(70, y + 5, f"{v:.1f}", "sub", ' text-anchor="end"')
y = at(2, V0)[1]
low = {}
for n, trees in free_trees():
    x = at(n, 0)[0]
    text(x, 480, n, "sub", ' text-anchor="middle"')
    values = sorted((n * L - float(lost(t)), t) for t in trees)
    assert values[0][0] > V0 - 1e-12
    p = n * L - float(lost(path(n)))
    dots = sorted({round(at(n, v)[1]) for v, _ in values if v < TOP})
    add('<g class="dot">' + "".join(f'<circle cx="{x}" cy="{h}" r="4"/>' for h in dots) + "</g>")
    low[n] = values[0][0]
    if p < TOP:
        add(f'<circle class="p" cx="{x}" cy="{at(n, p)[1]:.1f}" r="5.5"/>')
add(f'<path class="bound" d="M80 {y:.1f}H780"/>')
add(f'<circle class="q" cx="{at(6, 0)[0]}" cy="{at(6, low[6])[1]:.1f}" r="6.5"/>')
text(790, y - 4, "proved bound", "ink", ' font-weight="600"')
text(790, y + 14, "0.27035", "sub")
text(at(6, 0)[0], y + 26, "legs 1, 2, 2", "ink", ' text-anchor="middle"')
text(790, 480, "vertices", "sub")
add('<circle class="p" cx="655" cy="27" r="5.5"/>')
text(666, 32, "path")
add('<circle class="dot" cx="720" cy="27" r="4"/>')
text(730, 32, "all other trees")
add("</svg>")
print("\n".join(out))
