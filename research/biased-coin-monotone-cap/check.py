"""Exact integer path aggregation with two independent recursions.
Run with python3 -B check.py. No nonstandard imports or data files.
"""
from fractions import Fraction


def forward(weights, up, denom):
    # state -> sums of path mass times (1, score, score^2)
    states = {0: (1, 0, 0)}
    for x in weights:
        nxt = {}
        for s, (mass, first, second) in states.items():
            p = up(s)
            assert 0 <= p <= denom
            for sign, num in [(1, p), (-1, denom-p)]:
                d = s + sign
                v = x * sign
                a, b, c = nxt.get(d, (0, 0, 0))
                nxt[d] = (a + num*mass, b + num*(first+v*mass),
                          c + num*(second+2*v*first+v*v*mass))
        states = nxt
    z, m, w = map(sum, zip(*states.values()))
    assert z == denom**len(weights) and m == 0
    return w


def backward(n, barrier, half, weight):
    # H adds |weight| if the chosen sign agrees with the weight.
    # Each table entry is for a suffix starting after k positives in t trials.
    row = [(0, 0)]*(n+1)
    z = 1
    for t in reversed(range(n)):
        x = weight(t)
        lo, hi = max(0, -x), max(0, x)
        new = []
        for k in range(t+1):
            p = half + (1 if 2*k+barrier <= t else -1 if 2*k >= t+barrier else 0)
            q = 2*half-p
            a, b = row[k]
            c, d = row[k+1]
            new.append((q*(a+lo*z)+p*(c+hi*z),
                        q*(b+2*lo*a+lo*lo*z)+p*(d+2*hi*c+hi*hi*z)))
        row, z = new, z*2*half
    u, v = row[0]
    mass_weight = sum(abs(weight(i)) for i in range(n))
    assert 2*u == mass_weight*z
    return 4*v - mass_weight**2*z


def verify(x, k, d, f, digits):
    w = forward(x, lambda s: d-1 if s >= k else d+1 if s <= -k else d, 2*d)
    assert w == backward(len(x), k, d, f)
    norm = sum(a*a for a in x)
    den = norm*(2*d)**len(x)
    assert w*d > den*(d+1)
    assert digits*den < w*10**12 < (digits+1)*den
    print('n =', len(x), 'threshold =', k, 'M =', Fraction(1,d))
    print('10^12 times the Rayleigh quotient lies strictly between', digits, 'and', digits+1)


if __name__ == '__main__':
    verify([4]*40+[2]*20+[0]*20+[-1]*160, 14, 100,
           lambda t: 4 if t < 40 else 2 if t < 60 else 0 if t < 80 else -1, 1010121909524)
    verify([1]*400+[-1]*400, 30, 100, lambda t: 1 if t < 400 else -1, 1011304491543)
