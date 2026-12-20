"""Independent exact v_1(k) via the allocation formula (11) with v_0(s)=(s-1)!!,
computed for a SPECIFIC marked set T (not via the generating polynomial), two-type
load states. Then exact integer checks of (1) and (2)."""
import sys, json
from functools import lru_cache
from math import comb
from fractions import Fraction
from itertools import product
def pair(s):
    if s % 2: return 0
    r = 1
    for x in range(s - 1, 0, -2): r *= x
    return r
@lru_cache(maxsize=None)
def count(un, mk):
    # un, mk: sorted tuples of loads of remaining unmarked / marked cliques
    if not un and not mk: return 1
    if un: p, t, un2, mk2 = un[0], 0, un[1:], mk
    else:  p, t, un2, mk2 = mk[0], 1, un, mk[1:]
    R = len(un2) + len(mk2)
    groups = []
    for typ, tup in ((0, un2), (1, mk2)):
        vals = sorted(set(tup))
        for v in vals: groups.append((typ, v, tup.count(v)))
    tot = 0
    for us in product(*[range(g + 1) for _, _, g in groups]):
        mult = 1; U = 0; nu = []; nm = []
        for (typ, v, g), u in zip(groups, us):
            mult *= comb(g, u); U += u
            lst = nu if typ == 0 else nm
            lst += [v + 1] * u + [v] * (g - u)
        free = R - U
        loc = sum(comb(free, s) * pair(p + s + t) for s in range(free + 1))
        if loc == 0: continue
        tot += mult * loc * count(tuple(sorted(nu)), tuple(sorted(nm)))
    return tot
def row(N):
    return [count((0,) * (N - k), (0,) * k) for k in range(N + 1)]
cert = json.load(open("../certificate.json"))
for N in range(3, int(sys.argv[1]) + 1):
    r = row(N)
    ok = cert.get(str(N - 1)) == r
    lc = all(r[k] * r[k + 2] < r[k + 1] ** 2 for k in range(N - 1))
    spread = (N - 1) * r[1] * r[N - 1] <= N * r[0] * r[N]
    g = [Fraction(N * N * (r[k + 1] ** 2 - r[k] * r[k + 2]), r[k + 1] ** 2) for k in range(N - 1)]
    print(N, "cert", ok, "strictLC", lc, "spread(1)", spread,
          "N^2gap min/max %.5f %.5f" % (float(min(g)), float(max(g))),
          "(2)" , all(x < 1 for x in g), flush=True)
    count.cache_clear()
