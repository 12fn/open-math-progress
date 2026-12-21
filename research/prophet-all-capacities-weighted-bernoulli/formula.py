"""Rational implementation of proof.md §§1, 4, 7. Python 3.10+, stdlib.

A block is (sure_count, ((n, p), ...)) with p a Fraction.
Run with --help. Full grids grow rapidly, see proof.md before choosing sizes.
"""
from fractions import Fraction as Q
from math import comb, ceil
from typing import NamedTuple
import argparse

Block = tuple[int, tuple[tuple[int, Q], ...]]


def point(k, x):
    return tuple(Q(i == min(k, x)) for i in range(k + 1))


def convolve(a, b):
    k = len(a) - 1
    c = [Q(0)] * (k + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[min(k, i + j)] += x * y
    return tuple(c)


def law(k, block):
    s, groups = block
    if s < 0:
        raise ValueError("negative shift")
    a = point(k, s)
    for n, p in groups:
        if n < 1 or not isinstance(p, (Q, int)) or not 0 <= p <= 1:
            raise ValueError("invalid binomial")
        u, v = p.numerator, p.denominator
        den = v**n
        b = [Q(comb(n, i) * u**i * (v-u)**(n-i), den) if i <= n else Q(0)
             for i in range(k)]
        a = convolve(a, b + [1-sum(b)])
    return a


class Model(NamedTuple):
    prices: tuple[Q, ...]
    online: Q
    offline_limit: Q
    displacement: Q

    def ratio(self):
        return self.online / self.offline_limit

    def finite_ratio(self, J):
        if J <= 1:
            raise ValueError("J must exceed one")
        return self.online / (self.offline_limit - self.displacement / J)


def evaluate(blocks):
    k = len(blocks) + 1
    a = [Q(1)] + [Q(0)] * (k-1)
    prefix = point(k, 0)
    layers = last = Q(0)
    for j, block in enumerate(blocks):
        x = law(k, block)
        prefix = convolve(prefix, x)
        # zero-based j, all entries through j are fixed
        a = a[:j+1] + [sum(p*a[max(j, r-i)] for i, p in enumerate(x))
                       for r in range(j+1, k)]
        drop = a[j] - a[j+1]
        layers += drop * sum(i*p for i, p in enumerate(prefix))
        last += drop * prefix[k]
    return Model(tuple(a), sum(a), 1 + k*a[-1] + layers, a[-1] + last)


def offers(blocks, J):
    """Yield chronological (price, multiplicity, probability) triples."""
    if J <= 1:
        raise ValueError("J must exceed one")
    a = evaluate(blocks).prices
    yield a[-1], len(a), Q(1)
    for j in reversed(range(len(blocks))):
        s, groups = blocks[j]
        if s:
            yield a[j], s, Q(1)
        for n, p in groups:
            yield a[j], n, p
    yield Q(J), 1, Q(1, J)


def choices(k, N, H):
    # Permuting components within a block is immaterial. Delete probabilities
    # zero and absorb probabilities one into the shift, capped at k.
    yield k, ()
    # Stream weakly ordered component sequences. An eager pool of all
    # (n,a) pairs would require order H*N^2 memory before the first hit.
    def components(start):
        m, u = start
        for n in range(m, N+1):
            for a in range(u if n == m else 1, n*H):
                yield n, a

    for s in range(k):
        yield s, ()
    stack = [components((1, 1))]
    prefix = []
    while stack:
        item = next(stack[-1], None)
        if item is None:
            stack.pop()
            if prefix:
                prefix.pop()
            continue
        n, a = item
        prefix.append((n, Q(a, n*H)))
        for s in range(k):
            yield s, tuple(prefix)
        if len(prefix) < k:
            stack.append(components(item))
        else:
            prefix.pop()


def lists(k, N, H):
    if k == 1:
        yield ()
        return
    stack = [iter(choices(k, N, H))]
    prefix = []
    while stack:
        block = next(stack[-1], None)
        if block is None:
            stack.pop()
            if prefix:
                prefix.pop()
        elif len(stack) == k-1:
            yield tuple(prefix) + (block,)
        else:
            prefix.append(block)
            stack.append(iter(choices(k, N, H)))


class Certificate(NamedTuple):
    lower: Q
    grid_min: Q
    upper: Q
    blocks: tuple[Block, ...]
    J: int


def grid(k, N, H, J):
    if min(k, N, H) < 1 or J < 2:
        raise ValueError("positive sizes and J >= 2 required")
    blocks = min(lists(k, N, H), key=lambda xs: evaluate(xs).ratio())
    model = evaluate(blocks)
    g = model.ratio()
    err = (3*k-1)*k*(k-1)*(Q(1, N) + Q(1, H))
    # Also B >= 1 and D <= k+1.
    return Certificate(max(Q(1, k+1), g-err), g,
                       model.finite_ratio(J), blocks, J)


def solve(k, eps):
    eps = Q(eps)
    if eps <= 0 or k < 1:
        raise ValueError("positive epsilon and k required")
    size = max(1, ceil(4*(3*k-1)*k*(k-1)/eps))
    return grid(k, size, size, max(2, ceil(2/eps)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    opt = parser.add_mutually_exclusive_group(required=True)
    opt.add_argument("--grid", nargs=3, type=int, metavar=("N", "H", "J"))
    opt.add_argument("--eps", type=Q, help="exhaustive, potentially very large")
    args = parser.parse_args()
    c = grid(args.k, *args.grid) if args.grid else solve(args.k, args.eps)
    # The exact fractions can exceed Python's default decimal digit limit.
    import sys
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print("lower, grid minimum, finite upper", c.lower, c.grid_min, c.upper)
    print("price, multiplicity, probability")
    for row in offers(c.blocks, c.J):
        print(*row)
