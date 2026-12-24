"""The hand example and the table of the README: chances of a route in the town, for p = 1 and n = 3, and for p = 1/2.
The numbers for p = 1/2 are polynomials of exact.py at u = 1/4, in fractions, for n <= 16."""
from fractions import Fraction as Q
from itertools import product

from exact import oriented, value

print("three places a, s, b and all three streets: the 8 ways to choose the directions")
rows = []
for d in product((0, 1), repeat=3):
    arcs = [e if z == 0 else e[::-1] for e, z in zip(("as", "sb", "ab"), d)]
    A = "as" in arcs or ("ab" in arcs and "bs" in arcs)
    B = "sb" in arcs or ("sa" in arcs and "ab" in arcs)
    rows.append((A, B))
    print("  ", "  ".join(z[0] + "->" + z[1] for z in arcs), "   a to s:", "yes" if A else "no ", "  s to b:", "yes" if B else "no")
a, b, both = (Q(sum(f(r) for r in rows), 8) for f in (lambda r: r[0], lambda r: r[1], lambda r: r[0] and r[1]))
print("   chance of a to s: %s, of s to b: %s, product %s, chance of both: %s, difference %s" % (a, b, a * b, both, both - a * b))

N = 16
G, F = oriented(N)
print("\np = 1/2: chance of a route from s to b, without and with the knowledge that there is one from a to s")
for n in range(3, N + 1):
    g, f = value(G[n], Q(1, 4)), value(F[n], Q(1, 4))
    route, given = 1 - f, (1 - 2 * f + g) / (1 - f)
    print("n=%-2d  %.4f  %.4f  %s;  relative covariance %.6f" % (n, route, given, "less likely" if given < route else "more likely", (g - f * f) / g))
    if (given > route) != (n >= 6):
        raise SystemExit("sign")
