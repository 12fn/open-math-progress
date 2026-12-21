"""Exact stopping widths for the bound D_w/8 in proof.md. Standard library only."""

from argparse import ArgumentParser
from fractions import Fraction as F

LIMIT = F(1822500, 389017)
SCALE = 10**6


def parameters(ceiling):
    """Return the least positive admissible millionth beta and the resulting Q."""
    if not 0 <= ceiling <= LIMIT:
        raise ValueError(f"activity ceiling must be between 0 and {LIMIT}")
    lo, hi = 0, 54 * SCALE // 100
    while hi - lo > 1:
        mid = (lo + hi) // 2
        b = F(mid, SCALE)
        if ceiling * (2 - b)**3 <= 27 * b:
            hi = mid
        else:
            lo = mid
    b = F(hi, SCALE)
    straight = 2*b**3
    turn = 2*b**2 + b**4
    q = straight + turn**2 / (1 - straight)
    if not (0 < b <= F(27, 50) and ceiling*(2 - b)**3 <= 27*b and 0 < q < 1):
        raise ArithmeticError("invalid bound parameters")
    return b, q


def stopping_width(ceiling, tolerance):
    """Inputs are Fractions. Output is w for the pair w and w+2."""
    if tolerance <= 0:
        raise ValueError("tolerance must be positive")
    b, q = parameters(ceiling)
    ratio = 6*ceiling*(b + q) / (64*tolerance**2)

    def enough(half):
        power = 2*half - 2
        return (ratio.numerator * q.numerator**power <=
                ratio.denominator * q.denominator**power)

    lo, hi = 1, 2
    while not enough(hi):
        lo, hi = hi, 2*hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    w = 2*hi
    # Independently evaluate the inequality as a rational at the returned width.
    bound_sq = 6*ceiling*(b+q)*q**(w-2) / 64
    if bound_sq > tolerance**2 or (w > 4 and bound_sq <= tolerance**2*q**2):
        raise ArithmeticError("width check failed")
    return w


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ceiling", type=F, help="maximum activity, e.g. 1 or 7/2")
    parser.add_argument("tolerance", type=F, help="target bracket width, e.g. 1e-12")
    args = parser.parse_args()
    try:
        w = stopping_width(args.ceiling, args.tolerance)
    except ValueError as e:
        parser.error(str(e))
    b, q = parameters(args.ceiling)
    print(f"Lambda = {args.ceiling}, beta = {b}, Q = {q}")
    print(f"Use widths {w} and {w+2} for bracket width <= {args.tolerance}.")


if __name__ == "__main__":
    main()
