"""Check (32) from arbitrary observed arrays, with exact tests for every sign."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import fsum, log2
from random import Random


def require(test):
    if not test:
        raise ArithmeticError("comparison or identity failed")


def margin(table, *axes):
    out = Counter()
    for key, mass in table.items():
        out[tuple(key[i] for i in axes)] += mass
    return out


def lift(pair):
    left, right = margin(pair, 0), margin(pair, 1)
    return {(i, j): m / (left[i,] * right[j,]) for (i, j), m in pair.items() if m}


def bits(terms):
    return fsum(m * log2(r) for m, r in terms.values())


def positive(pair):
    return bits({k: (pair[k], r) for k, r in lift(pair).items() if r > 1})


def inspect(observed):
    n = sum(observed.values())
    p = {k: F(m, n) for k, m in observed.items() if m}
    sa, sb, ps = margin(p, 0, 1), margin(p, 0, 2), margin(p, 0)
    # Reconstruct the fit from its two constraints, including new support.
    fit = {(s, a, b): u*v/ps[s,] for (s, a), u in sa.items()
           for (t, b), v in sb.items() if s == t}
    require(margin(fit, 0, 1) == sa and margin(fit, 0, 2) == sb)
    ab = margin(fit, 1, 2)
    x, y, source_lift = map(lift, (sa, sb, ab))
    plus, minus = {}, {}
    for key, m in fit.items():
        s, a, b = key
        joint = m / (ps[s,]*ab[a, b])
        u, v = x[s, a], y[s, b]
        overlap = u*v/joint
        require(overlap == source_lift[a, b])
        if min(u, v, joint, overlap) > 1:
            plus[key] = m, overlap
        if max(u, v, joint, overlap) < 1:
            minus[key] = m, 1/overlap
        if len(ps) == 2:
            require(overlap-1 == ps[s,]*(1-u)*(1-v)/(1-ps[s,]))
    require(len(ps) > 2 or not minus)
    # Exact sign selection above. Check the two Jensen bounds numerically.
    full = {(s, (a, b)): m for (s, a, b), m in p.items()}
    chain = [bits(plus), positive(ab), min(positive(sa), positive(sb)),
             max(positive(sa), positive(sb)), positive(full)]
    require(all(u <= v+1e-13 for u, v in zip(chain, chain[1:])))
    return chain[0], minus, {k: (sb[k], 1/r) for k, r in y.items() if r < 1}


def example(a, b):
    return {(s, i, j): F((1, 1, 2)[s], 4) * (a[s] if i else 1-a[s])
            * (b[s] if j else 1-b[s]) for s, i, j in product(range(3), range(2), range(2))}


if __name__ == "__main__":
    cells = list(product(range(2), repeat=3))
    count = 0
    for sample in combinations_with_replacement(cells, 7):
        inspect(Counter(sample))
        count += 1
    rng = Random(32)
    for dims in [(2, 3, 4), (3, 2, 2), (4, 3, 3)]:
        for _ in range(100):
            inspect({k: rng.randrange(9) for k in product(*map(range, dims))})
    print(f"Jensen checks passed for {count} binary tables of total 7 and 300 larger tables")
    pos, neg, _ = inspect(dict(zip(cells, (1, 2, 4, 2, 3, 4, 3, 1))))
    require(round(pos, 5) == 0.00143 and not neg)
    _, common, single = inspect(example([F(1, 2), 0, F(3, 4)], [1, 0, F(9, 20)]))
    require(common == {(2, 0, 1): (F(9, 160), F(38, 29))})
    require(single == {(2, 1): (F(9, 40), F(19, 18))})
    require(F(38, 29) > F(19, 18)**4)
    print(f"Sparse example, negative bits (common, B) {bits(common):.8f}, {bits(single):.8f}")
    dense = example([F(i, 2000) for i in (1000, 2, 1500)],
                    [F(i, 2000) for i in (1999, 1, 980)])
    require(min(dense.values()) > 0)
    _, common, single = inspect(dense)
    print(f"Full support, negative bits (common, B) {bits(common):.8f}, {bits(single):.8f}")

    def power(terms):
        result = F(1)
        for mass, r in terms.values():
            exponent = 16000 * mass
            require(exponent.denominator == 1)
            result *= r**int(exponent)
        return result

    require(power(common) == F(673670, 510833) * F(219890, 165611)**980)
    require(power(single) == 1010**2 * 990**2 * F(99, 98)**3920)
    require(power(common) > power(single) > 1)
    require((round(bits(common), 5), round(bits(single), 5)) == (0.02508, 0.00608))
    print("Equation (32) examples passed, including exact powers")
