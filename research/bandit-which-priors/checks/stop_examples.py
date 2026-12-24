"""Optional stopping (Theorem G and the failures outside it). Exact fractions, from the definition: a hypothesis is (weight, set of good arms). phi is a function of the fund; laws are {pay-off: chance}.
value(...) returns (optimal value, value of the best strategy that in every state either stops or plays an arm most likely to be good). Second program: tree().
No arguments. Every number and count is compared with the one printed in proof.md or recorded here."""
import sys, itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
from functools import lru_cache
def prior_indep(p): return {K: __import__("math").prod([p[i] if i in K else 1-p[i] for i in range(len(p))], start=F(1)) for r in range(len(p)+1) for K in itertools.combinations(range(len(p)), r)}
def prior_one(q): return {(i,): F(x, sum(q)) for i, x in enumerate(q)}
def value(prior, m, good, bad, phi, n, u=0):
    xs = sorted(good); hyp = list(prior.items())
    @lru_cache(None)
    def V(st, left, u, rule):
        w = []
        for K, a in hyp:
            for i in range(m):
                law = good if i in K else bad
                for x, k in zip(xs, st[i]): a *= law[x]**k
            w.append(a)
        stop = sum(w)*phi(u)
        if not left: return stop
        p = [sum(a for (K, _), a in zip(hyp, w) if i in K) for i in range(m)]; best = stop
        for i in range(m):
            if rule and p[i] != max(p): continue
            v = F(0)
            for j, x in enumerate(xs):
                s = list(st); c = list(s[i]); c[j] += 1; s[i] = tuple(c); v += V(tuple(s), left-1, u+x, rule)
            best = max(best, v)
        return best
    s0 = ((0,)*len(xs),)*m
    return V(s0, n, u, False), V(s0, n, u, True)
def tree(prior, m, good, bad, phi, n, u=0):
    """normalised posteriors along every history, no memory"""
    def go(post, left, u, rule):
        if not left: return phi(u)
        p = [sum(a for K, a in post.items() if i in K) for i in range(m)]; vals = [phi(u)]
        for i in range(m):
            if rule and p[i] < max(p): continue
            v = F(0)
            for x in good:
                c = p[i]*good[x] + (1-p[i])*bad[x]
                if c: v += c*go({K: a*(good[x] if i in K else bad[x])/c for K, a in post.items()}, left-1, u+x, rule)
            vals.append(v)
        return max(vals)
    return go(prior, n, u, False), go(prior, n, u, True)
def both(*a):
    x, y = value(*a), tree(*a); assert x == y; return x
def one_good_exp():
    """phi = -exp(-u). Good arm: always gains log 20. Bad arm: gains log 20 or loses log 6, chance 1/2 each. Exactly one good arm, weights 2:1:1, three plays.
    Costs exp(-u) are products of 1/20 and 6; two recursions, by posterior weights and by listing the hypotheses with results in all orders"""
    W, L, h = F(1, 20), F(6), F(1, 2)
    def V(w, left, rule):
        b = sum(w)
        if left:
            for i in range(3):
                if rule and w[i] < max(w): continue
                y = [x*h for x in w]; y[i] = w[i]; z = [x*h for x in w]; z[i] = F(0)
                b = min(b, W*V(y, left-1, rule) + L*V(z, left-1, rule))
        return b
    good, bad = {0: F(1), 1: F(0)}, {0: h, 1: h}; pr = prior_one((2, 1, 1))
    def go(post, left, u, rule):                       # u = (number of gains, number of losses)
        cost = W**u[0]*L**u[1]
        if not left: return cost
        p = [post[(i,)] for i in range(3)]; vals = [cost]
        for i in range(3):
            if rule and p[i] < max(p): continue
            v = F(0)
            for x in (0, 1):
                c = p[i]*good[x] + (1-p[i])*bad[x]
                if c: v += c*go({K: a*(good[x] if K == (i,) else bad[x])/c for K, a in post.items()}, left-1, (u[0]+1-x, u[1]+x), rule)
            vals.append(v)
        return min(vals)
    a = tuple(V([F(1, 2), F(1, 4), F(1, 4)], 3, r) for r in (False, True)); assert a == tuple(go(pr, 3, (0, 0), r) for r in (False, True)); return a
THREE = 93; ANCHORS = {"independent": (F("83571/40000"), F("300958931/69120000"), F("-4888471/5832000")), "one good": (F("213/125"), F("21171673/5529600"), F("-11021959/11664000")), "three pay-offs": (F("97179/80000"), F("7789699/2880000"), F("-55211491/58320000"))}
CONVEX, CONCAVE = (lambda u: F(max(u+2, 0))), (lambda u: F(min(u, 1)))
def expect(name, a, want):
    print(name + ": best", a[0], "rule", a[1]); assert a == want, f"{name}: best {a[0]}, rule {a[1]}"
if __name__ == "__main__":
    if len(sys.argv) != 1: sys.exit("usage: stop_examples.py (no arguments)")
    import random
    pm = lambda q: {1: q, -1: 1-q}
    expect("convex phi = max(u+2,0)", both(prior_indep((F(2, 9), F(1, 3))), 2, pm(F(2, 3)), pm(F(1, 3)), CONVEX, 5), (F(1489, 729), F(4466, 2187)))
    expect("concave phi = min(u,1)", both(prior_indep((F(1, 3), F(1, 2))), 2, pm(F(4, 5)), pm(F(2, 5)), CONCAVE, 5), (F(2837, 9375), F(2804, 9375)))
    expect("one good arm, expected cost E exp(-fund)", one_good_exp(), (F(1307, 6400), F(33, 160)))
    # exact values used as anchors in stop_claims.cpp: phi = u, (3/2)^u, -(3/2)^(-u)
    T = F(3, 2); two = ({-1: F(1, 4), 2: F(3, 4)}, {-1: F(4, 5), 2: F(1, 5)}); three = ({-1: F(1, 4), 0: F(1, 4), 2: F(1, 2)}, {-1: F(3, 5), 0: F(1, 5), 2: F(1, 5)})
    for name, pr, m, (fg, gg), n in (("independent", prior_indep((F(3, 5), F(1, 2), F(1, 3))), 3, two, 3), ("one good", prior_one((2, 1, 1)), 3, two, 3), ("three pay-offs", prior_indep((F(3, 5), F(1, 2))), 2, three, 3)):
        a = tuple(both(pr, m, fg, gg, phi, n)[0] for phi in (lambda u: F(u), lambda u: T**u, lambda u: -T**(-u))); print("anchors,", name, *a); assert a == ANCHORS.get(name), "anchors"
    r = random.Random(3); cnt = [0, 0, 0]; stops = plays = three_ = 0
    phis = [lambda u: F(u), lambda u: T**u, lambda u: -T**(-u)]
    while min(cnt) < 60:
        k = r.randrange(3); phi = phis[k]; m = r.choice((2, 2, 3)); n = r.randint(1, 4 if m == 2 else 3); xs = r.sample((-3, -2, -1, 0, 1, 2, 3), r.choice((2, 2, 3)))
        def law():
            v = [r.randint(0, 5) for _ in xs]; v[r.randrange(len(xs))] += 1; return {x: F(y, sum(v)) for x, y in zip(xs, v)}
        f, g = law(), law(); hf, hg = (sum(q[x]*(phi(x)-phi(0)) for x in xs) for q in (f, g))
        if not hf > 0 > hg: continue
        t = -hg/(hf-hg); p = [min(F(1), max(F(0), t + F(r.randint(-12, 12), 40))) for _ in range(m)]
        a = value(prior_indep(p), m, f, g, phi, n); assert a[0] == a[1], "the rule is not best: "+str((k, p, f, g, n)); three_ += len(xs) == 3; plays += a[0] > phi(0)
        single = max(value(prior_indep((q,)), 1, f, g, phi, n)[0] for q in p); assert (a[0] == phi(0)) == (single == phi(0))    # stopping is best only if it is best for the likeliest arm alone
        stops += a[0] == phi(0); cnt[k] += 1
    print("independent arms, linear / exponential phi: cases", cnt, "of these stop at once", stops, "with three pay-offs", three_)
    assert (cnt, stops, plays, three_) == ([71, 60, 60], 25, 166, THREE), "counts"; print("pass")
