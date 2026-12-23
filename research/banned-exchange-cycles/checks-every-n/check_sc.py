"""Checks rule SC on the core definition. For all pairs D (through a->b), E (through b->a), not swaps, on n agents
(up to renaming: a=0, b=1), and every set of legal cycles inside D u E that contains D and E and no cycle avoiding both
a->b and b->a: the two markets of the proof are built, their cores are computed by brute force over all allocations,
and RI-worst must fail for a. Usage: python3 check_sc.py 6"""
import sys, itertools
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
n = int(sys.argv[1])
def cycles(arcs):
    out = []
    def go(s, p):
        for y in arcs.get(p[-1], ()):
            if y == s and len(p) > 1: out.append(tuple(p))
            elif y > s and y not in p: go(s, p + [y])
    for s in range(n): go(s, [s])
    return out
def nx(c): return {c[i - 1]: c[i] for i in range(len(c))}
def core(legal, pref):
    """pref[i] = list best to worst; allocations = disjoint unions of legal acceptable cycles"""
    L = [nx(c) for c in legal if all(b in pref[a] for a, b in nx(c).items())]
    al = [{}]
    for c in L: al += [{**z, **c} for z in al if not set(z) & set(c)]
    rk = lambda i, o: pref[i].index(o) if o in pref[i] else len(pref[i])
    res = []
    for z in al:
        if not any(all(rk(i, o) <= rk(i, z.get(i, i)) for i, o in K.items()) and
                   any(rk(i, o) < rk(i, z.get(i, i)) for i, o in K.items()) for K in L): res.append(z)
    return res, rk
A = [(0, 1) + p for k in range(1, n - 1) for p in itertools.permutations(range(2, n), k)]           # a->b->...
B = [(1, 0) + p for k in range(1, n - 1) for p in itertools.permutations(range(2, n), k)]           # b->a->...
pairs = fam = 0
for D in A:
    if D[2:] and [x for x in D[2:]] != sorted(D[2:]): continue                                       # renaming
    if set(D[2:]) != set(range(2, len(D))): continue
    for E in B:
        d, e = nx(D), nx(E)
        arcs = {i: sorted({m[i] for m in (d, e) if i in m}) for i in range(n)}
        cy = cycles(arcs); no = [c for c in cy if nx(c).get(0) != 1 and nx(c).get(1) != 0]
        De, Ee = [next(c for c in cy if nx(c) == m) for m in (d, e)]
        if De in no or Ee in no: raise SystemExit("error")
        opt = [c for c in cy if c not in no and c not in (De, Ee)]
        pairs += 1
        pref = {i: ([e[i]] if i in e else []) + ([d[i]] if i in d and d[i] != e.get(i) else []) for i in range(n)}
        pref[1] = [d[1], 0]
        p = next(i for i in d if d[i] == 0)
        small = {i: [o for o in pref[i] if (i, o) != (p, 0)] for i in pref}
        for r in range(len(opt) + 1):
            for X in itertools.combinations(opt, r):
                fam += 1; F = [De, Ee, *X]
                big, rk = core(F, pref); sm, _ = core(F, small)
                assert big and sm, (D, E, X)
                w = lambda c: max(rk(0, z.get(0, 0)) for z in c)
                assert w(big) > w(sm), (D, E, X)
assert (pairs, fam) == {4: (8, 16), 5: (45, 114), 6: (256, 1002)}[n], (pairs, fam)
print("n", n, "pairs", pairs, "families", fam, "RI-worst fails in all of them")
