"""Validate the Hermite data by either of the two supplied integrators."""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as Q
from pathlib import Path

NODES = range(829, 872, 6)  # h = j/2000
SCALE = 10**19
TABLE = Path("samples.txt")


def require(cond, why):
    if not cond:
        raise ValueError(why)


def ascending(j):
    import base.verify as b
    h = b.interval(j, den=2000)
    g = b.sub(b.divide(b.interval(2), h), b.square(h))
    gh = b.minus(b.add(b.divide(b.interval(2), b.square(h)), b.scale(2, h)))
    # First turn before 50/64 is unique, as in base/proof.md §7.2.
    require(2/Q(436,1000) > 4 and
            2/Q(414,1000) + 2*Q(436,1000)**2 < Q(23,10)**2, "phase speed")
    G, Gg = b.apex(g)
    H = b.inverse(G)
    F = b.reverse(H)
    Fg = b.negative(b.reverse(b.product(b.product(H, Gg), H)))
    Fh = [[b.times(x, gh) for x in row] for row in Fg]
    return b.D, [x for A in (F, Fh) for row in A for x in row]


def descending(j):
    import base.check as b
    # Recheck the disk constants of base/check.py on the larger height range.
    low, high = Q(414,1000), Q(436,1000)
    d, p, z, D = Q(7,8), Q(166,100), Q(725,1000), Q(19,10)
    require((Q(9,8)/d)**2 < p and high*p < z, "geometry")
    require(2/high - high**2*(p+p**2) > D**2, "complex phase speed")
    g, gh = 2/low-low**2, 2/low**2+2*high
    Dh = 2/low**2 + 2*high*(p+p**2)
    require(2*(2*z+g+9*z*z)/(d*D) < 14, "row sum")
    require(2*(2*p+gh+18*z*p)/(d*D)+14*Dh/(2*D**2) < 100, "row derivative")
    require(3**4*(16+100) < 65536 and b.N == b.K == 32, "tail")
    F = b.solve(b.Jet(b.O.times(j).div(2000), b.O))
    return b.U, [(x.l,x.u) for attr in ("v","d") for row in F
                 for cell in row for x in [getattr(cell,attr)]]


def read_table(path=TABLE):
    rows = [list(map(int,line.split())) for line in path.read_text().splitlines()]
    require([row[0] for row in rows] == list(NODES), "height grid")
    require(all(len(row) == 33 for row in rows), "table width")
    return [row[1:] for row in rows]


def verify(method, table):
    for j, row in zip(NODES, table, strict=True):
        unit, data = method(j)
        for i, ((l,u), n) in enumerate(zip(data, row, strict=True)):
            require((n-1)*unit < SCALE*l <= SCALE*u < (n+1)*unit,
                    f"sample {j}, entry {i}")
        print(method.__name__, j, "ok", flush=True)
    print("PASS", method.__name__)


if __name__ == "__main__":
    if sys.argv[1:] == ["generate"]:
        for j in NODES:
            unit, data = ascending(j)
            print(j, *((SCALE*(l+u)+unit)//(2*unit) for l,u in data), flush=True)
    else:
        verify({"ascending":ascending, "descending":descending}[sys.argv[1]], read_table())
