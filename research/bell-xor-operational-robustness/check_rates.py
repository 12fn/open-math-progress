"""Exact checks for proof §§5–6, using integer Laurent coefficients."""
from collections import defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Exponent vectors for y_j=exp(i h_j/2).
zero = (0, 0, 0, 0)
axes = [tuple(int(i == j) for j in range(4)) for i in range(4)]
ones = (1, 1, 1, 1)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(k, a):
    return tuple(k * x for x in a)


def combine(*terms):
    result = defaultdict(int)
    for weight, poly in terms:
        for e, value in poly.items():
            result[e] += weight * value
    return {e: v for e, v in result.items() if v}


def product(a, b):
    result = defaultdict(int)
    for e, x in a.items():
        for f, y in b.items():
            result[add(e, f)] += x * y
    return {e: v for e, v in result.items() if v}


def star(a):
    # All Laurent coefficients used here are real.
    return {scale(-1, e): v for e, v in a.items()}


def double_cos(e):
    return {e: 1, scale(-1, e): 1}


def square(a):
    return product(a, a)


def cube(a):
    return product(square(a), a)


def diagonal(a):
    result = defaultdict(int)
    for e, v in a.items():
        result[(sum(e),)] += v
    return {e: v for e, v in result.items() if v}


def walsh_chart(sign):
    # rho=sign*i. Compute 4*rho*P with z_j=rho*y_j^(+2 or -2).
    L = {}
    for s in range(16):
        numerator = sum((-1)**(((383 >> u) & 1) + (s & u).bit_count())
                        for u in range(16))
        if numerator == 0:
            continue
        degree = 1 + s.bit_count()
        assert degree % 2 == 0 and numerator % 4 == 0
        coeff = (numerator // 4) * sign**degree * (-1)**(degree // 2)
        e = tuple((2 if j < 3 else -2) * ((s >> j) & 1) for j in range(4))
        assert e not in L
        L[e] = coeff
    assert sum(L.values()) == 8
    return L


def check_chart(sign):
    L = walsh_chart(sign)
    # Twice the mean and the three deviations x_k.
    rows = [ones] + [tuple(1 if j in (0, k) else -1 for j in range(4))
                     for k in range(1, 4)]
    for i in range(4):
        for j in range(4):
            assert sum(x*y for x, y in zip(rows[i], rows[j])) == 4*(i == j)
    C2 = combine(*[(1, double_cos(row)) for row in rows[1:]])
    c2 = double_cos(ones)
    prefactor = {add(ones, scale(-2, axes[3])): 1}
    # Formula (10), using 2cos(2H)-4i sin(2H)=-E+3/E, E=exp(2iH).
    assert L == product(prefactor, combine((1, C2), (-1, {ones: 1}),
                                          (3, {scale(-1, ones): 1})))
    # Formula (11) multiplied by 16.
    unit = {zero: 1}
    deficit = combine((64, unit), (-1, product(L, star(L))))
    along = square(combine((2, unit), (-1, c2)))
    across = product(combine((6, unit), (-1, C2)),
                     combine((6, unit), (1, C2), (2, c2)))
    assert deficit == combine((3, along), (1, across))
    # Formula (12), fixed-state deficit, diagonal squared deficit and Phi.
    R = diagonal(L)
    one = {(0,): 1}
    c = double_cos((2,))                 # 2cos(h)
    d = {(2,): 1, (-2,): -1}             # 2i sin(h)
    assert combine((1, R), (1, star(R))) == combine((12, c), (-1, cube(c)))
    assert combine((1, R), (-1, star(R))) == combine((-1, cube(d)))
    loss = combine((16, one), (-1, R), (-1, star(R)))
    assert loss == product(square(combine((2, one), (-1, c))),
                           combine((4, one), (1, c)))
    s0 = combine((8, one), (-4, c))
    # 256*16*Phi(s0)=3*(16*s0-s0^2)^2.
    assert combine((256, diagonal(deficit))) == combine(
        (3, square(combine((16, s0), (-1, square(s0))))))
    # Check the phase of each term in U R(z) g(a) / R(a) g(a).
    # For each output basis coefficient track the exponent in the y_j.
    for basis_bit in (0, 1):
        for party, choice in [(None, 0)] + [(j, x) for j in range(4) for x in (0, 1)]:
            term = zero
            if choice:
                signed = 2 if party < 3 else -2
                term = scale(signed * (-1)**basis_bit, axes[party])
            fourth_out = basis_bit ^ (party == 3)
            term = add(term, scale(2*fourth_out-1, axes[3]))
            expected = scale(-1, axes[3])
            if party == 3 and choice == 0:
                expected = axes[3]
            elif choice and party < 3:
                expected = add(expected, scale(2, axes[party]))
            assert term == scale((-1)**basis_bit, expected)
            assert abs(sum(term)) == 1    # diagonal relative angle is +/- h/2


def check_rates():
    # Cross-check the printed exponents against the separately verified
    # A/B and full-rank columns in the inherited Walsh computation.
    inherited = {}
    for line in Path("base/README.md").read_text().splitlines():
        if not line.startswith("|"):
            continue
        cells = [s.strip() for s in line.strip("|").split("|")]
        if not cells[0][0].isdigit() or cells[1:3] != ["Yes", "2 points"]:
            continue
        for N in map(int, cells[0].split(",")):
            assert N not in inherited
            rank = int(cells[3])
            assert rank == 5 or (N, rank) == (383, 4)
            inherited[N] = "1/2" if rank == 5 else "1/4"
    sizes = {int(line.split()[0]): int(line.split()[1])
             for line in Path("base/base/printed_appendix2.txt").read_text().splitlines()
             if line and not line.startswith("#")}
    printed = {}
    for line in Path("README.md").read_text().splitlines():
        if not line.startswith("|"):
            continue
        rate, words, indices = [s.strip() for s in line.strip("|").split("|")]
        if rate in ("1/2", "1/4"):
            rows = list(map(int, indices.split(",")))
            for N in rows:
                assert N not in printed
                printed[N] = rate
            assert sum(sizes[N] for N in rows) == int(words.replace(",", ""))
    assert printed == inherited and len(printed) == 15 and printed[383] == "1/4"


if __name__ == "__main__":
    for sign in (-1, 1):
        check_chart(sign)
    print("383: both Walsh charts, deficits, radius polynomial and action phases verified.")
    check_rates()
    print("15 orbit rates and word counts agree with the inherited classification.")
