"""Independent checks of the finite modular data in proof.md (Python 3)."""
from collections import Counter
from fractions import Fraction as Fr
from itertools import permutations
from math import gcd, prod
from pathlib import Path
import json

from counts import product

ROOT = Path(__file__).resolve().parent.parent
D = (1, 2, 4, 8, 7, 14, 28, 56)
# Transcribed from proof.md, not read from a checker or a certificate.
F = (-2, 1, 1, -1, 2, -1, -1, 1)
FORMS = ((4,-2,0,0), (-4,10,-4,0), (0,-4,10,-4), (0,0,-2,4))
Z = (-4,2,0,0,4,-2,0,0)
ROWS = (
    (-5,2,0,0,-1,4,0,0),
    (-7,4,1,-1,1,0,-1,3),
    (-7,5,-2,1,1,-3,8,-3),
    (-9,8,-2,0,3,-2,2,0),
    (-8,3,4,-2,0,3,-2,2),
    (-10,8,-1,0,2,-2,3,0),
)
NORMAL = (3,5,4,3,5,5)
ORDERS = (
    (-9,0,0,0,1,4,2,2),
    (-11,1,1,0,1,1,1,6),
    (-11,1,0,1,1,1,6,1),
    (-12,3,0,0,4,1,2,2),
    (-13,1,3,0,1,3,1,4),
    (-14,3,1,1,2,1,3,3),
)


def width(N, c):
    return N // gcd(N, c*c)


def projective_check(N):
    # Right action on bottom rows modulo unit scaling. Enumerate all T cycles.
    units = [u for u in range(N) if gcd(u, N) == 1]
    points = {}
    for c in range(N):
        for d in range(N):
            if gcd(c, d, N) == 1 and (c,d) not in points:
                for u in units:
                    points[c*u % N, d*u % N] = (c,d)
    todo = set(points.values())
    index = len(todo)
    for c, d in todo:
        assert points[d, -c % N] != (c,d)           # S
        assert points[d, (d-c) % N] != (c,d)      # S*T
    cycles = Counter()
    while todo:
        c, d = todo.pop()
        length = 1
        while points[c, (d+c*length) % N] != (c,d):
            todo.remove(points[c, (d+c*length) % N])
            length += 1
        label = gcd(c, N)
        assert length == width(N, label)
        assert label * length % (4 if N == 8 else 28) == 0
        cycles[label] += 1
    genus = 1 + Fr(index, 12) - Fr(sum(cycles.values()), 2)
    print(f"N={N}  index={index}  genus={genus}  cusp label:multiplicity {dict(sorted(cycles.items()))}")
    if N in (8,56):
        assert (index, genus) == {8:(12,0),56:(96,5)}[N]
        assert sorted(cycles.elements()) == sorted(d for d in D if N%d == 0)
    return cycles


def steps(N, c, indices):
    return [Fr(width(N,c)*gcd(c,d)**2, d) for d in indices]


def order(N, c, row):
    return sum(e*s for e,s in zip(row, steps(N,c,D[:len(row)]))) / 24


def eta_check(name, N, row, weight, required):
    ds = D[:len(row)]
    assert all(N%d == 0 for d in ds)
    assert sum(row) == 2*weight
    a = sum(d*e for d,e in zip(ds,row))
    b = sum(N//d*e for d,e in zip(ds,row))
    assert a % 24 == b % 24 == 0
    mult = prod(Fr(d)**e for d,e in zip(ds,row))
    assert mult == required
    print(f"{name:4} w={weight}  sums=({a:4},{b:4})  unsigned product={mult}")


def cusps():
    projective_check(8)
    projective_check(56)
    labels = projective_check(224)
    eta_check("F",224,F,0,7)
    for j, form in zip(D,FORMS):
        unsigned = prod(Fr(d)**e for d,e in zip(D,form))
        # For indices dividing 8 the unsigned product is a power of two.
        assert (unsigned.numerator.bit_length()-unsigned.denominator.bit_length()) % 2 == 0
        eta_check(f"T{j}",8,form,1,unsigned)
        assert all(order(8,c,form) == int(c==j) for c in D[:4])
    eta_check("Z",56,Z,0,49)
    assert tuple(order(56,c,Z) for c in D) == (-6,0,0,0,6,0,0,0)
    for i,row in enumerate(ROWS):
        eta_check(f"B{i+1}",56,row,0,4**NORMAL[i]*7**3)
        assert tuple(order(56,c,row) for c in D) == ORDERS[i]
        assert all(order(56,c,row[::-1]) == order(56,56//c,row) for c in D)
    cs = (1,2,4,8,16,32,7,14,28,56,112,224)
    assert set(cs) == set(labels)
    oc = {c:order(224,c,F) for c in cs}
    assert tuple(oc.values()) == (-11,1,1,-1,-1,-1,11,-1,-1,1,1,1)
    assert sum(labels[c]*oc[c] for c in cs) == 0
    print("F orders", " ".join(f"{c}:{oc[c]}" for c in cs))

    def branches(m, c, numerator=1):
        N = 224 if m == 4 else 56
        for j in range(m):
            g = gcd(numerator+j*c,m*c)
            d = m*c//g
            yield gcd(N,d), Fr(width(56,c)*g*g,m*width(N,d))

    minimum = []
    for c in D:
        vals = [oc[d]*r for d,r in branches(4,c)]
        minimum.append(min(vals))
        print(f"U4 at 1/{c}, j=0..3:", *map(str,vals))
        if c == 7:
            for d,r in branches(4,c):
                assert oc[d] > 0 or (oc[d] == -1 and min(steps(224,d,D)) >= 2)
        expected = [(c,Fr(1,7))]*7 if c%7 == 0 else [(c,7)]+[(7*c,1)]*6
        assert sorted(branches(7,c)) == sorted(expected)
    assert minimum == [-11, Fr(-1,2), Fr(-1,4), Fr(-1,4), -1, Fr(1,2), Fr(1,4), Fr(1,4)]
    for c in (14,28):
        print(f"F steps at denominator {c}:", *map(str,steps(224,c,D)))
    for m in (4,7):
        print(f"U{m} at zero, (label,scale)", *[f"({d},{r})" for d,r in branches(m,1,0)])


def combine(v, forms):
    return tuple(sum(a*x for a,x in zip(v,col)) for col in zip(*forms))


def series(row, precision):
    shift, rem = divmod(sum(e*d for e,d in zip(row,D)), 24)
    assert rem == 0 and 0 <= shift <= precision
    return [0]*shift + product(zip(D,row), precision-shift)


def level_eight():
    n = 40
    T, T2, T4, L = (series(r,n) for r in FORMS)
    assert T2 == [t+8*l for t,l in zip(T,L)]
    assert T4 == [t+4*l for t,l in zip(T,L)]
    # Dx=T^2 S(x) multiplied by T^2 gives T*DL-L*DT=T*L*T2*T4.
    lhs = [sum((2*j-i)*L[j]*T[i-j] for j in range(i+1)) for i in range(n+1)]
    assert lhs == series(combine((1,1,1,1),FORMS),n)
    residue = [1] + [-504*sum(d**5 for d in range(1,i+1) if i%d == 0) for i in range(1,n+1)]
    expansion = []
    for j in range(7):
        col = series(combine((6-j,0,0,j),FORMS),n)
        assert col[j] == 1
        expansion.append(residue[j])
        residue = [x-expansion[-1]*y for x,y in zip(residue,col)]
    assert not any(residue)
    assert [v%7 for v in expansion] == [1,3,6,0,4,1,6]
    print("E6/T^6 ascending coefficients:", expansion)


def determinant(a):
    size = len(a)
    return sum((-1)**sum(p[i]>p[j] for i in range(size) for j in range(i+1,size))
               * prod(a[i][p[i]] for i in range(size)) for p in permutations(range(size)))


def polynomials():
    def collapse(row):
        return tuple(x+7*y for x,y in zip(row,row[4:]))
    assert collapse(Z) == combine((6,0,0,0),FORMS)
    assert collapse(Z[::-1]) == combine((0,0,0,-6),FORMS)
    p, q = [], []
    for row, orders in zip(ROWS,ORDERS):
        c, a = orders[:4], orders[4:]
        assert sum(a) == 9 and sum(c) == -9
        assert collapse(row) == combine(a,FORMS)
        assert collapse(row[::-1]) == combine(c[::-1],FORMS)
        assert min(a) >= 1 and min(c[1:]) >= 0
        assert sum(a[1:])-3 <= 5 and sum(c[1:]) <= 5
        p.append([(1+8*t)**(a[1]-1)*(1+4*t)**(a[2]-1)*t**(a[3]-1) for t in range(6)])
        q.append([(t+4)**c[1]*(t+8)**c[2]*t**c[3] for t in range(6)])
    vand = prod(j-i for j in range(6) for i in range(j))
    results = [Fr(determinant(mat),vand) for mat in (p,q)]
    print("Coefficient determinants by evaluation at 0..5:", *results)
    assert results == [640,8]


def compare_data():
    cert = json.loads((ROOT / "certificate.json").read_text())
    assert F == tuple(cert["source"]) and Z == tuple(cert["step"])
    assert FORMS == tuple(map(tuple,cert["tame"]))
    assert len(cert["basis"]) == 6
    for i,r in enumerate(cert["basis"]):
        assert (tuple(r["r"]),r["e"],tuple(r["C"]+r["A"])) == (ROWS[i],NORMAL[i],ORDERS[i])
    print("Proof input data agree with certificate.json. The witness is checked separately.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    cusps()
    level_eight()
    polynomials()
    compare_data()
