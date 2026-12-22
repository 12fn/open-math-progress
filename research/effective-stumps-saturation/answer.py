"""Q_T calculator. Use proved formulas before the exponential search."""
import argparse
from itertools import islice
from math import comb
from construct import odd, even, sparse_even, interleave, rotate, mixed, radius
from recurrence import solve


def answer(m, d):
    """Give Q, positive class size, and a delayed witness constructor."""
    assert m >= 2 and d >= 1
    n = m//2
    if m % 2:
        threshold = comb(n, n//2)*comb(n+1, (n+1)//2)//2
        if d >= threshold:
            return comb(m, n)-1, n, lambda: odd(n)
        if 2*d <= n+1:
            def disjoint_ends():
                for i in range(d):
                    yield interleave(rotate(list(range(n, m)), 2*i+1), list(range(n)))
            return 2*n*d, n, disjoint_ends
        if n >= 8 and d <= 2*n-2-radius(n-2):
            excess = max([min(2*d, n+1)] + [
                c + min(2*(d-c), n-radius(c)) for c in range(1, min(n-2, d)+1)])
            return (2*n-2)*d+excess, n, lambda: mixed(n, d)[1]
    else:
        threshold = comb(n, (n-1)//2)*comb(n, (n+1)//2)
        if d >= threshold:
            return comb(m, n-1), n, lambda: even(n)
        if d <= n-1 and (n, d) != (3, 2):
            return (m-1)*d, n, lambda: islice(sparse_even(n), d)
    q, p, data = solve(m, d)
    return q, p, lambda: data


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("d", type=int)
    parser.add_argument("--orders", action="store_true")
    args = parser.parse_args()
    if args.m < 2 or args.d < 1:
        parser.error("m >= 2 and d >= 1 required")
    q, p, build = answer(args.m, args.d)
    print(q)
    if args.orders:
        print("Positive indices 0 through", p-1)
        for order in build():
            print(*order)
        print("Repeat the first order to fill any unused budget.")
