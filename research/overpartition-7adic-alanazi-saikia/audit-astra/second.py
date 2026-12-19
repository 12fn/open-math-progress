"""All 72 starting columns, solved from the other cusp and tested at infinity."""
import csv
from collections import Counter
from fractions import Fraction as Fr

from branches import principal_part
from counts import HERE
from infinity import (at_infinity, check_bounds, check_linear, counts_on_progression,
                      dilate, principal_columns, val, verify_witness)

H = 11
NEXT = 14+7*H
M = 14+6*NEXT


def polar_solve(rhs, cols, h):
    """Descending elimination on six pole orders at a time, including the
    double pole-order 11+6b where two unknowns have to be separated.
    """
    residual = list(rhs)
    scale = 1
    sol = [Fr(0)]*(6*h+6)
    assert not any(residual[15+6*h:])
    for b in reversed(range(h+1)):
        base = 6*b
        high = base+14

        def remove(i, numerator):
            idx = base+i-1
            sol[idx] = Fr(numerator,scale)
            if numerator:
                for j in range(1,high+1):
                    residual[j] -= numerator*cols[idx][j]

        for i in (6,5,4):
            p = base+8+i
            assert cols[base+i-1][p] == 1
            remove(i,residual[p])
        assert [col[base+10:base+12] for col in cols[base+1:base+3]] == [[-3,1],[3,1]]
        s = residual[base+11]
        y = Fr(3*s+residual[base+10],6)
        if y.denominator > 1:
            scale *= y.denominator
            s *= y.denominator
            residual = [v*y.denominator for v in residual]
        remove(3,y.numerator)
        remove(2,s-y.numerator)
        remove(1,residual[base+9])
        assert not any(residual[base+9:base+15])
    assert not any(residual)  # Also require equality for poles 1 through 8.
    check_linear(sol,cols,rhs)
    return sol


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    with (HERE/"sample.csv").open() as inp:
        sample = {(int(t["a"]),int(t["i"]),int(t["b"]),int(t["j"])):Fr(t["u"])
                  for t in csv.DictReader(inp)}
    print(f"Computing {M-8} columns, pole bound {M}, largest input q index {7*M}.")
    pp = list(principal_columns(NEXT))
    pos = list(at_infinity(NEXT,M))
    residual,_,_ = principal_part()
    c = polar_solve(residual,pp,H)
    weights = [v*7**(t//6)/8 for t,v in enumerate(c)]
    verify_witness(weights)
    check_linear(weights,pos,counts_on_progression(1))
    second = [Fr(0)]*(M-8)
    total = nz = tight = hit = 0
    den = Counter()
    for t,series in enumerate(at_infinity(H,7*M)):
        a,i = divmod(t,6)
        scaled = polar_solve(dilate(pp[t]),pp,14+7*a)
        sol = [v*Fr(7)**(j//6-a-1) for j,v in enumerate(scaled)]
        check_bounds(a,sol)
        check_linear(sol,pos,series[::7])
        if not i:
            minima = [float("inf")]*5
            stats = Counter()
        for j,u in enumerate(sol):
            b,r = divmod(j,6)
            if a <= 2:
                assert sample.pop((a,i+1,b,r+1)) == u
            total += 1
            if u:
                nz += 1
                den[u.denominator] += 1
                tight += int(2*val(u) == b-a+1)
                hit += int(b==a+2 and val(u)==2)
                if -1 <= b-a <= 3:
                    minima[b-a+1] = min(minima[b-a+1],val(u))
                stats[b] += int(val(u) == 0)
                second[j] += weights[t]*u
        if i == 5:
            if a == 0:
                minima[0] = "NA"
            print(f"a={a:2}  min v at b-a=-1..3:", *minima,
                  " unit counts by b", {b:v for b,v in stats.items() if v})
    assert not sample
    print(f"{total} transition slots, {nz} nonzero, {tight} attain equality in (15).")
    print(f"At b=a+2, {hit} attain v=2. Nonzero denominators",dict(sorted(den.items())))
    assert all(2*val(x) >= 3+j//6 for j,x in enumerate(second))
    check_linear(second,pos,counts_on_progression(2))
    print("Second extraction satisfies (17). All 42 positive coefficients available from counts agree.")
    print("First two output blocks at k=2:", *second[:12])
    print("Highest occupied output block at k=2:", max(j//6 for j,x in enumerate(second) if x))
    print(f"All 72 columns checked through q^{M} and through pole order {M}.")


if __name__ == "__main__":
    main()
