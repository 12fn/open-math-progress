"""Solve for (16) and sample transitions using only positive q-coefficients.
No Fricke identities or proposed witness enter the solve. Python 3, stdlib.
"""
import csv
import json
from fractions import Fraction as Fr
from math import lcm

from counts import HERE, LIMIT, euler_factor, product, v7
from tables import D, F, NORMAL, ROOT, ROWS, Z

TOP_INPUT = 2
POLE = 7*(14+6*TOP_INPUT)
DIM = POLE-8


def columns(h, degree, reverse=False):
    """Produce unshifted Euler series for six rows, extending each by Z."""
    indices = tuple(56//d for d in D) if reverse else D
    previous = []
    for a in range(h+1):
        for i,row in enumerate(ROWS):
            if a == 0:
                data = product(zip(indices,row), degree)
                previous.append(data)
            else:
                data = previous[i]
                for d,r in zip(indices,Z):
                    for _ in range(abs(r)):
                        data = euler_factor(data, d, r < 0)
                previous[i] = data
            offset, rem = divmod(sum(d*(r+a*z) for d,r,z in zip(indices,row,Z)), 24)
            assert not rem
            yield offset, data


def at_infinity(h, degree):
    for index,(offset,data) in enumerate(columns(h,degree)):
        assert 0 < offset <= degree
        yield [0]*offset + [x << NORMAL[index%6] for x in data[:degree+1-offset]]


def solve(matrix, rhs):
    """Bareiss elimination with RHS columns augmented. Return rational vectors."""
    dim = len(matrix)
    assert all(len(c) == dim for c in matrix+rhs)
    aug = [list(row) for row in zip(*matrix,*rhs)]
    sign = prev = 1
    for k in range(dim):
        p = next(i for i in range(k,dim) if aug[i][k] % 7)
        if p != k:
            aug[p],aug[k] = aug[k],aug[p]
            sign *= -1
        lead = aug[k]
        v = lead[k]
        for i in range(k+1,dim):
            row = aug[i]
            t = row[k]
            for j in range(k+1,len(row)):
                row[j], rem = divmod(v*row[j]-t*lead[j],prev)
                assert rem == 0
            row[k] = 0
        prev = v
    print(f"B matrix, first {dim} positive coefficients, determinant mod 7 = {sign*prev % 7}")
    answers = []
    for t in range(len(rhs)):
        sol = [Fr(0)]*dim
        for i in range(dim-1,-1,-1):
            row = aug[i]
            sol[i] = (Fr(row[dim+t])-sum(row[j]*sol[j] for j in range(i+1,dim))) / row[i]
        answers.append(sol)
    return answers


def check_linear(sol, cols, target):
    """Check *all* coefficients including any beyond those used for solving."""
    assert len(sol) <= len(cols)
    assert all(len(c) >= len(target) for c in cols[:len(sol)])
    multiple = lcm(*(s.denominator for s in sol))
    pairs = [(int(s*multiple),c) for s,c in zip(sol,cols) if s]
    for n,t in enumerate(target):
        actual = sum(s*c[n] for s,c in pairs)
        assert actual == t*multiple, (n, actual, t*multiple)


def counts_on_progression(k):
    with (HERE/"counts.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == LIMIT+1 and all(int(v["N"]) == i for i,v in enumerate(rows))
    step = 4*7**k
    return [0]+[int(r["P"]) for r in rows[step-1::step]]


def verify_witness(weights):
    assert not any(weights[72:])
    recovered = [8*w/7**(j//6) for j,w in enumerate(weights[:72])]
    assert all(t.denominator == 1 for t in recovered)
    witness = [list(map(int,recovered[j:j+6])) for j in range(0,72,6)]
    # Compare only after the solve.
    text = (ROOT/"proof.md").read_text().split("## 7. Integer witness")[1]
    printed = text.split("```text")[1].split("```")[0].strip().splitlines()
    assert witness == [list(map(int,line.split())) for line in printed]
    assert witness == json.loads((ROOT/"certificate.json").read_text())["twice"]
    assert all(2*val(w) >= 2+j//6 for j,w in enumerate(weights))
    print("Solved c's agree with all 72 entries of proof.md and certificate.json.")
    print("Minima of v7(d^(1)) by block:", *[min(map(val,weights[j:j+6])) for j in range(0,72,6)])
    return witness


def val(x):
    return v7(x.numerator) - v7(x.denominator)


def check_bounds(a, sol):
    for n,v in enumerate(sol):
        b = n//6
        u = val(v)
        assert u >= 0 and (b < (a+6)//7 or u >= 1)
        assert u >= b-a-1 + int(b < 9+7*a)
        assert 2*u >= b-a+1, (a,b,n%6+1,v)
        assert b <= 14+7*a or v == 0


def principal_columns(h):
    # Entry m indexes the coefficient of q^(-m). Omit the constant.
    size = 14+6*h
    for offset,seq in columns(h,size,True):
        assert -size <= offset < 0
        yield [0]+seq[-offset-1::-1]+[0]*(size+offset)


def dilate(col):
    return [col[m//7] if m%7 == 0 else 0 for m in range(len(col))]


def source_at_zero():
    args = [(7*224//d,e) for d,e in zip(D,F)]
    offset,rem = divmod(sum(i*r for i,r in args),24)
    assert rem == 0
    data = product(args, -offset)
    terms = {-(offset+t):2*c for t,c in enumerate(data) if c and offset+t <= -2}
    print("Source poles of order >=2 (order:coefficient):", terms)
    assert terms == {77:2,49:-2}
    return [terms.get(t,0) for t in range(81)]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    ug = counts_on_progression(1)
    n = len(ug)-1
    basis = list(at_infinity(DIM//6-1,n))
    src = [seq[::7] for seq in at_infinity(TOP_INPUT,7*n)]
    data = [ug]+src
    assert len(basis) == DIM and n >= POLE
    cols = [seq[1:DIM+1] for seq in basis]
    rhs = [seq[1:DIM+1] for seq in data]
    weights,*transitions = solve(cols,rhs)
    for vector,target in zip([weights]+transitions,data):
        check_linear(vector,basis,target)
    print(f"All {len(data)} solutions checked exactly through q^{n} ({n-DIM} extra rows).")
    witness = verify_witness(weights)
    polar = list(principal_columns(DIM//6-1))
    zero = source_at_zero()
    # Test the witness starting at order 2, seven orders below the stated cutoff.
    combined = [sum(c*col[m] for c,col in zip(sum(witness,[]),polar)) for m in range(81)]
    assert combined[2:] == zero[2:]
    print("Witness verified at all orders 2..80. Order 1 coefficient:",combined[1])
    with (HERE/"sample.csv").open("w",newline="") as stream:
        writer = csv.writer(stream,lineterminator="\n")
        writer.writerow(("a","i","b","j","u","v7"))
        for t,sol in enumerate(transitions):
            a,i = divmod(t,6)
            check_bounds(a,sol)
            scaled = [v * Fr(7)**(a+1-j//6) for j,v in enumerate(sol)]
            check_linear(scaled,polar,dilate(polar[t]))
            for j,u in enumerate(sol[:90+42*a]):
                writer.writerow((a,i+1,j//6,j%6+1,u,val(u)))
            if i == 0:
                for b in sorted(set((0,a,a+1,a+2,a+3,9+7*a))):
                    print(f"({a},1) -> block {b}:", " ".join(map(str,sol[6*b:6*b+6])))
    print(f"All {len(transitions)} transitions satisfy (12) through pole order {POLE} and the valuation bounds.")


if __name__ == "__main__":
    main()
