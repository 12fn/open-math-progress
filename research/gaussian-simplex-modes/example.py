"""The example on the page: four bell curves at the corners of a regular
tetrahedron with side 1 in ordinary space, weights 200 : 199 : 198 : 197.
Climbs on the real sum of the four curves and compares with scalar.py.
Standard library only, ordinary floating point (an illustration, not a proof).
"""
from math import exp, sqrt, log
from random import Random
from scalar import Branch, bisect, lower, solve

r = 1/sqrt(8)
CORNERS = [(r,r,r), (r,-r,-r), (-r,r,-r), (-r,-r,r)]
WEIGHTS = [1., .995, .99, .985]

def parts(x, s):
    return [w*exp(-sum((a-b)**2 for a,b in zip(x,c))/(2*s*s))
            for w,c in zip(WEIGHTS, CORNERS)]

def height(x, s):
    return sum(parts(x, s))

def climb(x, s):
    # Move to the weighted mean of the corners. The height never goes down.
    for _ in range(20000):
        p = parts(x, s)
        y = [sum(a*c[k] for a,c in zip(p, CORNERS))/sum(p) for k in range(3)]
        if max(abs(a-b) for a,b in zip(x, y)) < 1e-14:
            break
        x = y
    return y

def is_peak(x, s):
    # Minus the second derivative, scaled, must be positive definite.
    p = parts(x, s)
    h = [[(i == j) - sum(a*(c[i]-x[i])*(c[j]-x[j]) for a,c in zip(p, CORNERS))/(sum(p)*s*s)
          for j in range(3)] for i in range(3)]
    d2 = h[0][0]*h[1][1]-h[0][1]**2
    d3 = (h[0][0]*(h[1][1]*h[2][2]-h[1][2]**2) - h[0][1]*(h[0][1]*h[2][2]-h[1][2]*h[0][2])
          + h[0][2]*(h[0][1]*h[1][2]-h[1][1]*h[0][2]))
    return min(h[0][0], d2, d3) > 1e-9

def peaks(s):
    rng = Random(1222)
    starts = [(0.,0.,0.)] + CORNERS
    starts += [tuple((a+b)/2 for a,b in zip(c,d)) for i,c in enumerate(CORNERS) for d in CORNERS[:i]]
    starts += [tuple(-a/3 for a in c) for c in CORNERS]
    starts += [tuple(rng.uniform(-r, r) for _ in range(3)) for _ in range(15)]
    out = []
    for x in starts:
        y = climb(x, s)
        if is_peak(y, s) and all(max(abs(a-b) for a,b in zip(y, z)) > 1e-6 for z in out):
            out.append(y)
    return out

if __name__ == '__main__':
    s = 1/sqrt(2*3.55)
    print('width %.6f, B = 71/20' % s)
    found = peaks(s)
    assert len(found) == 5
    mid = found[0]
    print('peak in the middle   height %.4f' % height(mid, s))
    for k, x in enumerate(found[1:]):
        line = [height([a+(b-a)*t/1000 for a,b in zip(mid, x)], s) for t in range(1001)]
        print('peak near corner %d   height %.4f   lowest point on the straight way from the middle %.4f'
              % (k+1, height(x, s), min(line)))
    print()
    print('width  B       peaks found by climbing  peaks by the scalar test')
    for s in (.5, .395, .3945, .393, .39, .38, .375, .372, .37, .36, .3, .2):
        B = 1/(2*s*s)
        n, m = len(peaks(s)), len(solve(WEIGHTS, B)[0])
        assert n == m
        print('%-6g %-7.4f %d %d' % (s, B, n, m))
    print()
    print('Values of B where the number of peaks changes, and the width')
    g = Branch(WEIGHTS, 0)
    top = bisect(lambda t: g.value(t, True), 0., 1., False)
    first = bisect(lambda t: g.value(t)-1, 0., top)
    levels = [('D%d' % (i+1), (lambda b: b.S(b.trough(b.a if i else top)))(Branch(WEIGHTS, i)))
              for i in range(4)] + [('U', g.S(first))]
    for name, B in levels:
        print('%-3s %.7f  %.6f' % (name, B, 1/sqrt(2*B)))
    print('C   %.7f  (no change here)' % sum(lower(-log(w)) for w in WEIGHTS))
    lo, hi = solve([1.]*4, 3.55)[1]
    print('Equal weights: five peaks for B between %.7f and %.7f, widths between %.6f and %.6f'
          % (lo, hi, 1/sqrt(2*hi), 1/sqrt(2*lo)))
