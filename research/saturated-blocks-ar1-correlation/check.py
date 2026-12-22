"""Independent integer verification. No solver or linear algebra package."""
import json
import sys
from fractions import Fraction

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def check_record(row, k, p):
    n, q, z, others = row
    require(type(n) is int and type(q) is int and (n,q) == (k,p), "wrong grid point")
    c = (k+1)//2 - 1
    require(type(others) is list and len(others) == c, "wrong position count")
    # Scaled correlation matrix by diagonal recurrence.
    R = [[0]*k for _ in range(k)]
    for i in range(k):
        R[i][i] = 100**(k-1)
        for j in range(i+1,k):
            R[j][i] = R[i][j] = R[i][j-1]*p//100

    def apply(w):
        require(type(w) is list and len(w) == k and all(type(t) is int for t in w),
                "invalid vector")
        require(sum(w) == 0, "nonzero block sum")
        return [sum(R[i][j]*w[j] for j in range(k)) for i in range(k)]

    a = apply(z)
    require(all(z[i] > 0 for i in range(k) if i != c), "nonpositive free entry")
    upper = max(Fraction(a[i]-a[c],z[i]) for i in range(k) if i != c)
    for s,w in enumerate(others):
        y = apply(w)
        den = sum(w[i]**2 for i in range(k) if i != s)
        num = sum(w[i]*y[i] for i in range(k))
        require(den > 0 and num*upper.denominator > den*upper.numerator,
                f"strict comparison failed at {k=}, {p=}, {s=}")
    return len(others)

def verify(lines):
    count = 0
    rows = iter(lines)
    for n in [5,6,9,12,20,31]:
        for q in range(1,100):
            line = next(rows, None)
            require(line is not None, "incomplete grid")
            count += check_record(json.loads(line), n, q)
    require(next(rows, None) is None, "extra record")
    require(count == 3663, "wrong comparison count")
    return count

if __name__ == '__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'grid.jsonl') as f:
        print(verify(f), "strict inequalities verified exactly")
