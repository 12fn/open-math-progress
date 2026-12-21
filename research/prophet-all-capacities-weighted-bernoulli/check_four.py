"""Independent proof checker for §8. Exact integers apart from rational Taylor sums.
The search program supplies only coordinate choices. No imported solver code.
"""
from functools import lru_cache
from fractions import Fraction
from math import factorial, comb
from pathlib import Path
import sys

Q = 2**55
INF = 16384
RES = 1024


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def cdf(m, i):
    """Lower and upper integers bounding Q times the Poisson CDF through i."""
    if m == INF:
        return 0, 0
    t = Fraction(m, RES)
    v = -t/32
    s = sum(v**j/factorial(j) for j in range(18))
    u = s + v**18/factorial(18)
    require(0 < s <= u, "bad series bracket")
    # Enclose exp(-t/32), then square five times with directed rounding.
    lo = int(s*Q)
    hi = int(u*Q)+1
    for _ in range(5):
        lo, hi = lo*lo//Q, (hi*hi+Q-1)//Q
    poly = sum(t**j/factorial(j) for j in range(i+1))
    return int(poly*lo), min(Q, int(poly*hi)+1)


@lru_cache(65536)
def masses(v, upper_law):
    """First four masses of a stochastic endpoint, with denominator Q."""
    out = []
    prev = 0
    for i in range(4):
        m = v[min(i,len(v)-1)]
        lower, upper = cdf(m, i)
        value = max(prev, lower if upper_law else upper)
        out.append(value-prev)
        prev = value
    require(prev <= Q, "bad CDF")
    return tuple(out)


def survival(x, y, z):
    """t_2, t_3, t_4 with common denominator Q cubed."""
    t2 = (Q-x[0])*Q*Q
    t3 = t2 - x[1]*y[0]*Q
    return t2, t3, t3 - (x[1]*y[1]+x[2]*y[0])*z[0]


def deficits(x, y, z):
    """Expected empty places after each prefix, denominator Q cubed."""
    def combine(w, v):
        return tuple(sum(w[r]*v[i-r] for r in range(i+1)) for i in range(4))

    def empty(w):
        return 4*w[0]+3*w[1]+2*w[2]+w[3]

    xy = combine(x, y)
    return empty(x)*Q*Q, empty(xy)*Q, empty(combine(xy, z)), 0


def laws(v, upper_law):
    return (masses(v[:3], upper_law), masses(v[3:5], upper_law),
            masses(v[5:], upper_law))


def leaf(low, high):
    small = laws(low, False)
    large = laws(high, True)
    left = survival(*small)
    right = survival(*large)
    d = deficits(*large)
    # 25 B - 18 D. Use the large law in the second copy.
    q = Q**3
    bound = (25*q - 18*(5*q-d[0]))*q
    for i in range(3):
        coeff = 25*q - 18*(d[i]-d[i+1])
        bound += min(coeff*left[i], coeff*right[i])
    return bound


def check(data):
    # 0 is a leaf. 1..6 choose a mean, in block order.
    raw = b''.join(data.split())
    groups = [(0,3)]*3 + [(3,5)]*2 + [(5,6)]
    stack = [((0,)*6,(INF,)*6)]
    count = 0
    for pos, char in enumerate(raw):
        require(stack and 48 <= char <= 54, f"malformed tree at {pos}")
        low, high = stack.pop()
        if char == 48:
            require(leaf(low, high) >= 0, f"unproved leaf at {pos}")
            count += 1
            continue
        i = char-49
        cut = (low[i]+high[i])//2
        require(low[i] < cut < high[i], "empty split")
        start, stop = groups[i]
        lower, upper = list(low), list(high)
        for j in range(start,i+1):
            lower[j] = max(lower[j],cut)
        for j in range(i,stop):
            upper[j] = min(upper[j],cut)
        stack.append((tuple(lower), high))
        stack.append((low, tuple(upper)))
    require(not stack, "incomplete tree")
    return count


def finite():
    n = 2048
    M = n*1024
    J = 10**6
    x,y,z = [[comb(n,i)*w**i*(M-w)**(n-i) for i in range(4)]
             for w in (1194,1125,1511)]
    q = M**n
    r = q**3
    # First-failure probabilities, scaled by r.
    p = [x[0]*q*q, x[1]*y[0]*q, (x[2]*y[0]+x[1]*y[1])*z[0]]
    B = 4*r - 3*p[0] - 2*p[1] - p[2]
    D = 5*r*r
    dist = [1,0,0,0]
    for w,drop,scale in zip((x,y,z),p,(q*q,q,1)):
        dist = [sum(w[i]*dist[j-i] for i in range(j+1)) for j in range(4)]
        D -= drop*scale*sum((4-i)*dist[i] for i in range(4))
    # The finite denominator is at least D/r^2 - 1/J.
    require(J*B*r*10**6 < 721596*(J*D-r*r), "upper comparison failed")


if __name__ == '__main__':
    finite()
    print("finite upper < 0.721596")
    leaves = check(Path(sys.argv[1] if len(sys.argv)>1 else "four.tree").read_bytes())
    print("lower >= 0.72 verified on", leaves, "leaves")
