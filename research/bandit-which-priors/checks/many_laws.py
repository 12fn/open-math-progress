"""Win/lose arms with several possible chances (Theorem F). A hypothesis is (weight, (p_1, ..., p_m)). Value: P(at least k wins in n plays).
The rule plays an arm with the largest chance to win now. Two programs, exact fractions, from the definition:
  solve : by counts of results per arm; the rule makes the luckiest choice in ties.
  solve2: full tree of histories with normalised posteriors; the rule makes the worst choice in ties.
Usage: many_laws.py          examples of proof.md, 60 random exchangeable priors, scan
       many_laws.py full     the same with 300 random priors
The second program runs on the random priors with (2m)^n <= 2000 only; its trees are larger otherwise."""
import sys, itertools, random
SHORT, FULL = 430, 2110
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
from functools import lru_cache
def solve(hyps, n, k):
    m = len(hyps[0][1]); hyps = [(F(w), tuple(map(F, p))) for w, p in hyps if w]
    @lru_cache(None)
    def V(state, left, need, rule):
        ws = []
        for w, p in hyps:
            for (s, f), q in zip(state, p): w = w*q**s*(1-q)**f
            ws.append(w)
        if need <= 0: return sum(ws)
        if left < need: return F(0)
        now = [sum(w*p[i] for w, (_, p) in zip(ws, hyps)) for i in range(m)]; top = max(now); best = F(-1)
        for i in range(m):
            if rule and now[i] != top: continue
            v = F(0)
            for x in (0, 1):
                s = list(state); s[i] = (s[i][0]+x, s[i][1]+1-x); v += V(tuple(s), left-1, need-x, rule)
            best = max(best, v)
        return best
    s0 = ((0, 0),)*m; t = sum(w for w, _ in hyps)
    return V(s0, n, k, False)/t, V(s0, n, k, True)/t
def solve2(hyps, n, k):
    t = sum(F(w) for w, _ in hyps); post = [F(w)/t for w, _ in hyps]; P = [p for _, p in hyps]; m = len(P[0])
    def go(post, left, wins, rule):
        if left == 0: return F(wins >= k)
        chance = [sum(a*p[i] for a, p in zip(post, P)) for i in range(m)]; vals = []
        for i in range(m):
            if rule and chance[i] < max(chance): continue
            v = F(0)
            for x, c in ((1, chance[i]), (0, 1-chance[i])):
                if c: v += c*go([a*(p[i] if x else 1-p[i])/c for a, p in zip(post, P)], left-1, wins+x, rule)
            vals.append(v)
        return min(vals) if rule else max(vals)
    return go(post, n, 0, False), go(post, n, 0, True)
def perm(p): return [(1, q) for q in itertools.permutations(p)]
def two_arms(laws, weights, common, first):               # arm 1 or 2 is special with weights first; its law is laws[j] with weight weights[j]
    return [(F(a)*F(b), (l, common) if i == 0 else (common, l)) for i, a in enumerate(first) for l, b in zip(laws, weights)]
def same(name, h, n, k, best, rule):
    a, b = solve(h, n, k), solve2(h, n, k); print(name, *a); assert a == b == (best, rule), f"{name}: best {a[0]}, rule {a[1]}"
def examples():
    h = perm((1, F(2, 3), 0))
    same("chances 1, 2/3, 0 in random order, n=4, k=2: best, rule", h, 4, 2, 1, F(241, 243))
    same("the same, k=3: best, rule", h, 4, 3, F(188, 243), F(187, 243))
    same("special arm wins always or never, n=2, k=2: best, rule", two_arms((0, 1), (1, 1), F(3, 5), (1, 2)), 2, 2, F(68, 150), F(61, 150))
    same("special arm better for sure, n=3, k=2: best, rule", two_arms((F(4, 5), F(1, 5)), (1, 5), 0, (1, 2)), 3, 2, F(43, 250), F(59, 375))
    # ties matter here: good arms win with chance 1/2, bad ones never; weights 1, 1, 1, 1 for the sets with at most one good arm, 1, 3, 3 for the pairs, 1 for all
    h = [(w, tuple(F(i in K, 2) for i in (1, 2, 3))) for K, w in {(): 1, (1,): 1, (2,): 1, (3,): 1, (1, 2): 1, (1, 3): 3, (2, 3): 3, (1, 2, 3): 1}.items()]
    a, b = solve(h, 3, 1), solve2(h, 3, 1); print("a prior with a tie: best, rule with luck, rule without luck", *a, b[1])
    assert a == (F(61, 96), F(61, 96)) and b == (F(61, 96), F(5, 8)), "ties"
def mixtures(COUNT, large):
    r = random.Random(4); one = two = strict = 0
    for _ in range(COUNT):                                 # exchangeable arms: a mixture of several multisets of chances
        m = r.randint(2, 4); h = []
        for _ in range(r.randint(1, 3)):
            p = [F(r.randint(0, 6), 6) for _ in range(m)]; w = r.randint(1, 5); h += [(w, q) for q in itertools.permutations(p)]
        for n, k in ((2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 4), (5, 1), (5, 5)):
            a, b = solve(h, n, k); assert a == b, "the rule is not best: "+str((h, n, k)); one += 1
            if m**n * 2**n <= 2000: assert solve2(h, n, k) == (a, a), "second program: "+str((h, n, k)); two += 1
    print(COUNT, "random exchangeable priors:", one, "goals by the first program,", two, "of them also by the second"); assert (one, two) == (9*COUNT, large), "counts"
def scan(DEN, expect):
    for n, k in expect:
        cases = fails = 0; distinct = set(); triples = set()
        for d in range(1, DEN+1):
            for t in itertools.combinations(range(d, -1, -1), 3):
                p = tuple(F(x, d) for x in t); a, b = solve(perm(p), n, k); assert a >= b; cases += 1; triples.add(p)
                if a > b: fails += 1; distinct.add(p)
        print(f"three chances x/{DEN} or smaller denominators in random order, n={n}, k={k}: {cases} cases, {len(triples)} triples, {fails} failures, {len(distinct)} different")
        assert (cases, len(triples), fails, len(distinct)) == (70, 64) + expect[n, k], "counts"
if __name__ == "__main__":
    if len(sys.argv) > 2 or sys.argv[1:] not in ([], ["full"]): sys.exit("usage: many_laws.py [full]")
    examples(); full = len(sys.argv) == 2
    mixtures(300 if full else 60, FULL if full else SHORT)
    scan(6, {(2, 1): (0, 0), (2, 2): (0, 0), (3, 1): (0, 0), (3, 2): (0, 0), (3, 3): (0, 0), (4, 1): (0, 0), (4, 2): (8, 7), (4, 3): (3, 2), (4, 4): (0, 0)})
    print("pass")
