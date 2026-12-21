"""Independent checks for finite lists and the grid. No external packages."""
from fractions import Fraction as Q
from itertools import product
from math import comb, exp, factorial, lcm
from pathlib import Path
from check_four import check as check_tree
from random import Random
from formula import evaluate, offers, grid, solve, law, choices, lists


def bellman(k, rows):
    """One trial at a time. Prices must be nondecreasing."""
    assert all(x[0] <= y[0] for x, y in zip(rows, rows[1:]))
    scale = lcm(*(w.denominator for w, n, p in rows))
    mass = 1
    on = [0]*(k+1)
    counts = [1]+[0]*(k-1)
    prophet = 0
    for w, n, p in reversed(rows):
        a, b = p.numerator, p.denominator
        value = int(scale*w)
        for _ in range(n):
            # Common denominator is scale times mass. Offline accepts a
            # success exactly if fewer than k later successes exist.
            prophet = b*prophet + a*value*sum(counts)
            for j in range(k, 0, -1):
                on[j] = (b-a)*on[j] + a*max(on[j], value*mass + on[j-1])
            counts = [(b-a)*counts[j] + (a*counts[j-1] if j else 0)
                      for j in range(k)]
            mass *= b
    return Q(on[k], mass*scale), Q(prophet, mass*scale)


def check(blocks, J):
    k = len(blocks)+1
    m = evaluate(blocks)
    v, p = bellman(k, list(offers(blocks, J)))
    assert v == m.online and v/p == m.finite_ratio(J)
    assert 0 <= v/p - m.ratio() <= Q(1, J)
    return v/p


def two_copy(blocks):
    k = len(blocks)+1
    # Sum over complete count histories without the marginal recursion.
    weights = [law(k, x) for x in blocks]
    ends = [Q(0)]*(k+1)
    layers = [Q(0)]*(k+1)
    for path in product(range(k+1), repeat=k-1):
        prob = Q(1)
        for row, x in zip(weights, path):
            prob *= row[x]
        t, s = k, 0
        for j, x in enumerate(path, 1):
            s += x
            layers[j] += min(k, s)*prob
            if s < j:
                t = min(t, j)
        ends[t] += prob
    layers[k] = k
    m = evaluate(blocks)
    assert m.online == sum(j*p for j,p in enumerate(ends))
    assert m.offline_limit == 1 + sum(x*y for x,y in zip(ends, layers))


def tests():
    rng = Random(3411)
    assert solve(1, Q(1, 1000)).grid_min == Q(1, 2)
    assert grid(2, 3, 2, 100).grid_min == Q(226535292, 359318563)
    for k in range(1, 10):
        for it in range(24):
            blocks = tuple((rng.choice((0,0,0,1,k)),
                            tuple((rng.randrange(1,7), Q(rng.randrange(10),9))
                                  for _ in range(rng.randrange(4))))
                           for j in range(1,k))
            check(blocks, rng.randrange(2,200))
            if k <= 4:
                two_copy(blocks)
    for k, n, h in [(2,3,2), (3,2,2), (4,1,2), (5,1,1)]:
        size = h*n*(n+1)//2-n
        expected = 1 + k*comb(k+size,k)
        pool = list(choices(k,n,h))
        assert len(set(pool)) == len(pool) == expected
        assert sum(1 for _ in lists(k,n,h)) == expected**(k-1)
    print("passed 216 finite checks, 96 path checks, grid tests")


def controls():
    tree = b"".join(Path("four.tree").read_bytes().split())
    for damaged, expected in [(b"0","unproved leaf"),
                               (tree[:1],"incomplete tree"),
                               (b"7"+tree[1:],"malformed tree"),
                               (tree[:2]+b"0"+tree[3:],"unproved leaf")]:
        try:
            check_tree(damaged)
        except ValueError as e:
            assert str(e).startswith(expected)
        else:
            raise AssertionError("bad tree accepted")
    print("rejected four malformed or false trees")


def four():
    xs = tuple((0, ((2048, Q(t,1024*2048)),)) for t in [1194,1125,1511])
    r = check(xs,10**6)
    assert Q(721595546676,10**12) < r < Q(721595546677,10**12)
    print("6149 offers passed, 0.721595546676 < V/P < 0.721595546677")



def poisson_guess(k):
    # Floating-point search only chooses candidate rational parameters.
    def score(rates):
        a = [1.0]+[0.]*(k-1)
        val, s = 1., 0.
        for j,r in enumerate(rates):
            s += r
            b = [exp(-r)*r**i/factorial(i) for i in range(k)]
            z = [sum(b[:i+1]) for i in range(k)]
            a = a[:j+1] + [a[j]*(1-z[l-j-1]) +
                            sum(b[t]*a[l-t] for t in range(l-j))
                            for l in range(j+1,k)]
            val += (a[j]-a[j+1])*(k-sum(
                (k-i)*exp(-s)*s**i/factorial(i) for i in range(k)))
        return sum(a)/(val + k*a[-1])
    rates = [1.25]*(k-1)
    for level in range(13):
        for _ in range(4*k):
            best = score(rates)
            saved = rates
            for j in range(k-1):
                for sign in [1,-1]:
                    r = rates[:]
                    r[j] += sign * .25 / 2**level
                    if r[j] >= 0 and score(r) < best:
                        best, saved = score(r), r
            if saved is rates:
                break
            rates = saved
    return [round(1024*x) for x in rates]


def examples():
    for k in range(2, 7):
        a = poisson_guess(k)
        # n = 512, p = a/2^19, J = 10^6
        blocks = tuple((0, ((512, Q(x, 2**19)),)) for x in a)
        ratio = check(blocks, 10**6)
        out = int(ratio * 10**10)
        assert Q(out, 10**10) < ratio < Q(out+1, 10**10)
        print(k, a, out, "< ratio * 10^10 <", out+1)


if __name__ == "__main__":
    tests()
    controls()
    examples()
    four()
