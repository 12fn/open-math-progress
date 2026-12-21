"""Integer verification for the two ordered-offset certificates."""
from fractions import Fraction
from collections import defaultdict
from itertools import product


def require(ok):
    if not ok:
        raise ValueError("certificate failed")


def load(filename):
    with open(filename, encoding="ascii") as f:
        m, k, a, b, scale, floor = map(int, f.readline().split())
        weights = list(map(int, f.read().split()))
    require(m >= 2*k+3 and k > 0 and a > 0 and b > 0)
    sizes = [a if i % k < m % k else b for i in range(m)]
    ratio = Fraction(sum(sizes[:k]), sum(sizes))
    print(filename, "m", m, "k", k, "bound", ratio, "=", float(ratio))
    return m, k, sizes, scale, floor, weights, ratio


def legal(i, j, l, k):
    # Labels are in order of increasing within-bin offsets.
    return (j-i >= k or l-i >= k or l-j >= k or
            i-j > k or i-l > k or j-l > k)


def upper(filename):
    m, k, sizes, scale, floor, w, ratio = load(filename)
    require(scale == 1 and floor == 0 and len(w) == m*m)
    total = sum(w[i*m+j]*sizes[i]*sizes[j] for i,j in product(range(m), repeat=2))
    require(total < 0)
    n = 0
    least = None
    for i,j,l in product(range(m), repeat=3):
        if legal(i,j,l,k):
            value = w[i*m+j]+w[i*m+l]+w[j*m+l]
            if least is None or value < least:
                least = value
            n += 1
    require(least is not None and least >= 0)
    print("legal words", n, "minimum weight", least, "weighted sum", total)
    return ratio


def lower(filename):
    m, k, sizes, scale, floor, w, ratio = load(filename)
    d = m*m
    require(len(w) == 3*d and scale > 0 and floor > 0)
    target = [scale*sizes[i]*sizes[j] for i,j in product(range(m), repeat=2)]
    residual = target*3

    def rows(i,j,l):
        return i*m+j, d+i*m+l, 2*d+j*m+l

    def amount(a,b,c):
        return (floor + max(0, w[a]+w[b]+w[c])) * sizes_den**2

    # The numerical seed uses bin widths divided by b.
    sizes_den = sizes[k-1]
    n = 0
    for i,j,l in product(range(m), repeat=3):
        if legal(i,j,l,k):
            a,b,c = rows(i,j,l)
            x = amount(a,b,c)
            residual[a] -= x
            residual[b] -= x
            residual[c] -= x
            n += 1
    error = sum(map(abs, residual))
    print("legal words", n, "L1 error", error, "minimum reserve", floor*sizes_den**2)

    # Correct using signed words.  In the end we explicitly recheck
    # legality, nonnegativity and all three integer pair projections.
    delta = defaultdict(int)

    def add(i,j,l,x):
        if x == 0:
            return
        if legal(i,j,l,k):
            delta[i,j,l] += x
            return
        # Replace a forbidden word via an odd walk of long steps.
        end = m-1
        u = 0 if j > k else end
        v = 0 if l > k else end
        path = [j,u,v,l] if u != v else [j,u,k+1,end-u,v,l]
        delta[u,j,l] += x
        for h,(s,t) in enumerate(zip(path,path[1:])):
            if h%2:
                s,t = t,s
                sign = -1
            else:
                sign = 1
            delta[i,s,t] += sign*x
            delta[u,s,t] -= sign*x

    for i,j in product(range(m),repeat=2):
        add(i,j,0,residual[i*m+j])
        add(i,0,j,residual[d+i*m+j])
        add(0,i,j,residual[2*d+i*m+j])
    for i in range(m):
        add(i,0,0,-sum(residual[i*m:i*m+m]))
        add(0,i,0,-sum(residual[i:d:m]))
        add(0,0,i,-sum(residual[d+i:2*d:m]))
    add(0,0,0,sum(residual[:d]))

    smallest = floor*sizes_den**2
    for (i,j,l),x in delta.items():
        require(0 <= i < m and 0 <= j < m and 0 <= l < m and legal(i,j,l,k))
        a,b,c = rows(i,j,l)
        smallest = min(smallest, amount(a,b,c)+x)
        residual[a] -= x
        residual[b] -= x
        residual[c] -= x
    require(smallest > 0 and not any(residual))
    print("correction locations", len(delta), "certified minimum at least", smallest,
          "all", 3*d, "residuals zero")
    return ratio


if __name__ == "__main__":
    lo = lower("lower.txt")
    hi = upper("upper.txt")
    require(Fraction(5,18) < lo < hi < Fraction(75,251))
    print("width", hi-lo, "improvement over 5/18 at least", lo-Fraction(5,18))
