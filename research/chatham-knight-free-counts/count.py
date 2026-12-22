"""Exact integer formulas in PROOF.md. Rows first. No external packages."""
from math import comb
from argparse import ArgumentParser


def one_colour(m, n):
    assert min(m, n) >= 1
    return max(n * ((m+1)//2), m * ((n+1)//2))


def missing_sets(m, d):
    # In each parity list choose indices at least three apart.
    def ways(length, k):
        if k == 0:
            return 1
        return comb(max(0, length-2*(k-1)), k)
    even = max(0, (m-2)//2 - 2)  # 6,8,... up to m-2 except m-3
    odd = max(0, (m-1)//2 - 1)
    # Remove m-3 when in range.
    if m % 2 and m >= 9:
        even -= 1
    if m % 2 == 0 and m >= 6:
        odd -= 1
    return sum(ways(even, k) * ways(odd, d-k) for k in range(d+1))


def even_side(a, r, b):
    """One checkerboard colour. Return pawn-only count and extra count."""
    if r == 2:
        return 1, 0
    if r == 1:
        return (a*b+1)*2**b, (a+1 if b == 1 else 0)
    w = 4**b
    # sum_{j=1}^{b-1} 4^j and sum_{j=1}^{b-1} (j-1)4^j
    g = (w-4)//3
    h = ((3*b-7)*w+16)//9
    separated = a + comb(a, 2)*b*b - (a-1)*((b-1)*(b-2)//2)
    p = w*separated + (a+1) + 2*a*g + (a-1)*h
    if b == 1:
        extra = 5*comb(a+1, 2)
    else:
        extra = 4 if a == 1 or b == 2 else 0
    return p, extra


def counts(m, n):
    """Return capacity, all arrangements and arrangements with a non-pawn."""
    assert min(m, n) >= 1
    if m == n == 1:
        return 1, 6, 4
    if min(m, n) == 1:
        s = max(m, n)
        return s, 3**s, 3**s-2**s
    a, r = divmod(m, 3)
    b = n//2
    cap = (2*a+r)*n
    if n % 2 == 0:
        p, extra = even_side(a, r, b)
        total = (p+extra)**2
        return cap, total, total-p*p
    if m == 2:
        return cap, 1, 0
    if m == 3:
        return cap+1, 2*4**(b+1), 0
    cap += 2-r
    ds = range((m-2)//3+1) if n == 3 else [m-2*a-2]
    total = sum(missing_sets(m, d) * 2**((b+1)*(m-2-3*d)) for d in ds)
    return cap, total, 0


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('rows', type=int)
    parser.add_argument('columns', type=int)
    args = parser.parse_args()
    m, n = args.rows, args.columns
    c, t, other = counts(m, n)
    print('One-colour capacity', one_colour(m, n))
    print('Two-colour capacity', c)
    print('Arrangements', t)
    print('With non-pawns', other)
