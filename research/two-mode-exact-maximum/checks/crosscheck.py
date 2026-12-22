"""Cross-check path formulas with matrix powers, using dyadic bounds."""
from candidates import S, iv, degree_tuple, path_score
from exhaustive import matrix, square, enclose


def check(test, detail):
    if not test:
        raise ArithmeticError(detail)


def by_powers(d, count):
    m = len(d)
    cols = [3 << i for i in range(m-1)]
    for i, di in enumerate(d):
        leaves = di - (i > 0) - (i < m-1)
        check(leaves >= 0, d)
        cols.extend([1 << i]*leaves)
    J = matrix(m, cols)
    P = J
    for _ in range(count):
        P = square(P)
    return enclose(J, len(cols), P)


for m in range(2, 7):
    for size in (27, 46):
        gaps = tuple(4 + ((i*7 + size) % 11) for i in range(m-1))
        n = m*size-sum(gaps)-m+1
        degrees = degree_tuple(m, n, gaps)
        score = path_score(m, n, gaps)
        via_powers = by_powers(degrees, 10)
        check(via_powers.hi-via_powers.lo < S//10**12, degrees)
        check(max(score.lo, via_powers.lo) <= min(score.hi, via_powers.hi), degrees)
        check(score.hi-score.lo < S//10**30, degrees)
print("The path recurrence and matrix powers agree on 10 trees.")

for d in (10, 15, 27):
    length = 16
    degrees = (d,)+(2,)*(length//2-1)+(1,)
    N = d+length
    finite = by_powers(degrees, 8)
    x = iv(d-2).sqrt()
    reference = (N-1-x-1/(x-1))*(1-iv(1)/((d-2)**2)).sqrt()
    error = finite-reference
    check(max(-error.lo, error.hi)*(d-2)**(length//2) < N*N*S, d)
    print("Finite minus infinite reference for d", d, "length", length, error.bounds(16))

