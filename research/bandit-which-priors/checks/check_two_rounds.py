"""Theorem D (two rounds, r1 and r2 plays), exact, from the definition: value of every strategy by complete enumeration of the first round's results.
Random type (P) priors (zero constants allowed), laws on 2 or 3 pay-offs, phi solved from (C) with random nonnegative c (so phi need not be monotone), or monotone win/lose goals.
Usage: check_two_rounds.py seed cases. For seed 1 and 800 cases (verify.sh) the counts are compared with the recorded ones."""
import sys, random, itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
if len(sys.argv) != 3 or not all(z.isdigit() for z in sys.argv[1:]): sys.exit("usage: check_two_rounds.py seed cases")
rnd = random.Random(int(sys.argv[1])); cases = int(sys.argv[2])
EXPECT = (399, 465, 140, 278, 699)
def law(k):
    v = [rnd.choice((0, 1, 1, 2, 3, 5, 9)) for _ in range(k)]
    return [F(x, sum(v)) for x in v] if sum(v) else law(k)
done = nonmono = strict = three = equal = zero = 0
while done < cases:
    m = rnd.choice((2, 3, 3, 4)); r1, r2 = rnd.randint(1, m), rnd.randint(1, m)
    vals = rnd.choice(([0, 1], [0, 1], [-1, 2], [0, 1, 2])); L = len(vals)
    if m == 4 and L == 3 and r1 + r2 > 5: continue
    f, g = law(L), law(L)
    if f == g: continue
    n = r1 + r2
    # phi on n-fold sums with (C) at all sums of n-1 pay-offs: rejection for L=2 and 3 through a direct solve on the sums when possible
    sums = sorted({sum(t) for t in itertools.combinations_with_replacement(vals, n)}); need = sorted({sum(t) for t in itertools.combinations_with_replacement(vals, n-1)})
    phi = {}
    if L == 2:
        d = vals[1]-vals[0]; s = -1 if f[1] < g[1] else 1
        base = n*vals[0]; phi[base] = F(rnd.randint(-5, 5))
        for i in range(n): phi[base+(i+1)*d] = phi[base+i*d] + s*rnd.choice((0, 0, 1, 1, 2, 7))   # c(u) = |f1-g1| * step
    else:
        i = max(range(3), key=lambda j: abs(f[j]-g[j])); 
        if i == 1: continue                                  # solve from one end of the line 0..2n
        order = sums if i == 2 else sums[::-1]
        for q in order[:2]: phi[q] = F(rnd.randint(-5, 5))
        us = need if i == 2 else need[::-1]
        for u in us:
            c = F(rnd.choice((0, 0, 1, 2, 9)), 10)
            phi[u+vals[i]] = (c - sum((f[j]-g[j])*phi[u+vals[j]] for j in range(3) if j != i))/(f[i]-g[i])
    assert all(sum((f[j]-g[j])*phi[u+vals[j]] for j in range(L)) >= 0 for u in need)
    nonmono += any(phi[p] > phi[q] for p, q in zip(sums, sums[1:]))
    w = [F(rnd.choice((0, 1, 1, 2, 3, 5, 8, 30)), rnd.choice((1, 2, 7))) for _ in range(m)]
    c = [rnd.choice((0, 0, 1, 1, 3, 20)) for _ in range(m+1)]
    W = {}
    for K in itertools.product((0, 1), repeat=m):
        t = F(c[sum(K)])
        for i in range(m): t *= w[i] if K[i] else 1
        if t: W[K] = t
    if not W: continue
    def last(post, u, R):                                    # one round, unnormalised
        v = F(0)
        for res in itertools.product(range(L), repeat=len(R)):
            t = sum(q*_prod((f if K[i] else g)[x] for i, x in zip(R, res)) for K, q in post.items())
            if t: v += t*phi[u+sum(vals[x] for x in res)]
        return v
    def _prod(it):
        t = F(1)
        for y in it: t *= y
        return t
    val = {}
    for S in itertools.combinations(range(m), r1):
        tot = F(0)
        for res in itertools.product(range(L), repeat=r1):
            post = {K: q*_prod((f if K[i] else g)[x] for i, x in zip(S, res)) for K, q in W.items()}
            post = {K: q for K, q in post.items() if q}
            if not post: continue
            u = sum(vals[x] for x in res)
            opts = {R: last(post, u, R) for R in itertools.combinations(range(m), r2)}
            # posterior odds order: w_i f/g; compare w_i f(x) / g(x) with zeros handled as fractions num/den
            num = {i: w[i] for i in range(m)}; den = {i: F(1) for i in range(m)}
            for i, x in zip(S, res): num[i] *= f[x]; den[i] *= g[x]
            best = max(opts.values())
            for R in opts:
                if all(num[i]*den[j] >= num[j]*den[i] for i in R for j in range(m) if j not in R): assert opts[R] == best, "last round: the rule is not best"
            tot += best
        val[S] = tot
    M = max(val.values()); strict += len(set(val.values())) > 1
    for S in val:
        if min(w[i] for i in S) >= max([w[j] for j in range(m) if j not in S], default=-1): assert val[S] == M, "first round: the rule is not best " + str((w, c, f, g, phi, r1, r2, val))
    done += 1; three += L == 3; equal += r1 == r2; zero += 0 in w or 0 in c
print("two rounds:", done, "cases optimal,", strict, "with different values,", nonmono, "with non-monotone phi,", three, "with three pay-offs,", equal, "with equal rounds,", zero, "with a zero weight")
assert min(strict, nonmono, three, equal, done-equal, zero) > 0
if sys.argv[1:] == ["1", "800"]: assert (strict, nonmono, three, equal, zero) == EXPECT, "counts"
print("pass")
