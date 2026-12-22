"""Exact scalar checks for Sections 3–6 of proof.md, standard library only."""
from fractions import Fraction as F

L0 = 10000
checks = []


def require(ok):
    if not ok:
        raise ArithmeticError("bound failed")


def below(name, bound, *terms):
    """Sum c L^j N^a < bound for L = log N >= L0, using positive terms."""
    # Require each term to pay an equal share of the allowed bound.
    for c, j, a in terms:
        c, a = F(c), F(a)
        require(c > 0 and j >= 0 and a < 0 and j <= -L0*a)
        # L^j exp(a L) is decreasing.  exp(1) > 27/10 by Taylor.
        n = int(-a*L0)
        require(c*L0**j*len(terms)*10**n < bound*27**n)
    checks.append(name)


def main():
    p, b, d = F(1, 16), F(1, 10), F(11, 50)  # P <= N^p, B=N^b, delta=N^-d
    H, S = -F(1, 3), -F(1, 2)             # upper exponents for h, sigma
    c = F(1, 100)
    require(4-F(8, L0) >= F(39, 10))
    require((F(39, 10)-3)/(F(39, 10)+1) >= F(1, 10))
    require(F(1, 27) >= c)
    below("formula (9)", 1, (10**15, 6, -F(1, 100)))
    below("inner chord change", F(1, 2), (60, 0, b-F(1, 2)))
    below("spacing inside a chain", F(1, 2), (4, 0, b+H/2))
    below("radial separation", F(1, 20), (3, 1, H), (60, 1, b-1))
    below("angular separation", F(1, 2), (8, 0, S+b+d))
    below("uniform gaps feasible", 1, (1, 0, p-d))
    below("pair at boundary", 1, (4, 0, H+d))
    below("variation of W''/T", 1, (3*10**8, 4, H))
    below("total G/B", c/100,
          (10**9, 4, p-F(1, 6)-b),
          (10**9, 3, p+S-b),
          (30*20**2, 2, p-b),
          (20, 0, 2*p+S+2*d-b))
    below("total J", c/100,
          (10**6, 0, b-F(1, 2)),
          (10**10, 4, H), (10**5, 0, b+H/2),
          (10**9, 4, p+2*S),
          (10**10, 4, p-1), (10**10, 4, p+S),
          (10**10, 4, p+b+2*S),
          (300, 0, 2*p+2*S+3*d))
    below("gap exclusion", F(1, 3),
          (1, 0, 3*p-d), (2*10**9, 2, p-d), (c/10, 0, 2*b-d))
    print("Proved scalar bounds for log N >= 10000")
    print("\n".join(checks))


if __name__ == "__main__":
    main()

