"""Second reading. Intersect planes directly in (c2,c3,c4) over the rationals."""
from fractions import Fraction as F
from itertools import combinations
import math
from check import mass


def det(x, y, z):
    return sum(x[i]*(y[i-2]*z[i-1] - y[i-1]*z[i-2]) for i in range(3))


def volume(*planes):
    # Each row represents a.x <= k. All regions here are bounded by the
    # endpoint slope and cost bounds, with a fixed sign of c3.
    vertices = set()
    for rows in combinations(planes, 3):
        x, y, z, rhs = zip(*rows)
        d = det(x, y, z)
        if d:
            v = (F(det(rhs,y,z), d), F(det(x,rhs,z), d), F(det(x,y,rhs), d))
            if all(a*v[0]+b*v[1]+c*v[2] <= k for a,b,c,k in planes):
                vertices.add(v)
    assert len(vertices) == 4
    base = vertices.pop()
    return abs(det(*(tuple(a-b for a,b in zip(v,base)) for v in vertices)))/6


common = [(1,1,1,1), (-1,0,0,0), (-2,-3,-4,0)]  # cost and endpoint slopes
extra = common + [(0,-1,0,0)]
assert volume(*extra) == F(4,3)
assert volume(*common, (0,1,0,0), (0,0,1,0)) == F(1,3)
# Cut the extra tetrahedron at 8 c4 + 3 c3 = 0 and 4 c4 + 3 c3 = 0.
assert volume(*extra, (0,-3,-8,0)) == F(4,15)
assert volume(*extra, (0,3,8,0), (0,-3,-4,0)) == F(2,5)
assert volume(*extra, (0,3,4,0)) == F(2,3)

# Rational enclosures from the main numerical proof. Bound the printed
# percentages at every corner, since each ratio is monotone in each mass.
for inside in mass(F(1)):
    for outside in mass(F(1), True):
        D, A = 12+inside, inside+outside
        assert round((D+12)*10**9/9) == 15275583661
        ratios = [3/D, (D-A-3)/D, (D-3)/D, (A+3)/D, D/(D+12), A/(D+12)]
        assert [round(10**6*x) for x in ratios] == [23908,27882,976092,972118,912715,865445]
        phi = math.atan(math.sqrt(2))
        assert abs(float(D)-42-27*math.sqrt(2)*(math.pi-phi)) < 1e-12
        assert abs(float(A)-12-27*math.sqrt(2)*(1.5*math.pi-2*phi)) < 1e-12
print("Extension passed five exact tetrahedron volumes, six percentages and closed-form comparisons.")
