"""Separate certificate for the specialization of the parallel-pathway equations.

Use univariate polynomial identities and an exact remainder, without solving.
The polynomial routines and file reader are shared with the main checker.
"""
from check import add, sub, mul, value, require, polynomial, fraction, load
from fractions import Fraction


def check_parallel(c):
    require(set(c) == {"first","second","scaled_numerator","remainder"}, "keys")
    m = list(map(polynomial, c["first"]))    # denominator x
    u = list(map(polynomial, c["second"]))   # denominator x^2 (3x+4)
    x, h = (0,1), (4,3)
    # Twice the negative transient generator, in order E1,E2,ES1,ES2.
    def rows(f):
        a,b,g,k = f
        return [add(sub(a,b), mul((0,3), sub(a,g))),
                add(sub(b,a), mul(x, sub(b,k))), mul((2,),g), k]
    require(rows(m) == [(0,2)]*4 and m[0] == (1,1), "mean")
    require(rows(u) == [mul(mul((0,4),h), i) for i in m], "second")
    n = polynomial(c["scaled_numerator"])
    require(n == sub(u[0], mul(h, mul(m[0],m[0]))), "scaling")
    root = Fraction(-4,3)
    require(value(h,root) == 0 and value(n,root) == fraction(c["remainder"]) != 0,
            "remainder")
    return "PASS: parallel-pathway moments and nonzero remainder 40/9"


if __name__ == "__main__":
    print(check_parallel(load("parallel.json")))
