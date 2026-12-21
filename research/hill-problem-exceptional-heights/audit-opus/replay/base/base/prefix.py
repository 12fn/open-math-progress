"""Independent short proof of the finite range. See proof.md §8."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod


# q runs over ±r modulo 16 if even, ±r modulo 8 if odd.
# For +r, each a is 8p-q. For -r replace a by -a-16.
offsets = {
    0: (-8,),
    8: (-32,),
    2: (-10, 22, -74, -122, 118, 166),
    4: (-12, 4, -44, 52, -92, 148, -188),
    6: (-14, 2, 34, -62, -158, 178),
    1: (-9, -17, -41, 31, -89, -113),
    3: (-11, -3, 37, -59, -83, 133),
}


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def direct(q):
    # Strict Taylor bounds. Compute all corners with rational arithmetic.
    for p in range((3*q)//25 + 1, q):
        x = Q(p, q)
        if x >= Q(13, 100):
            break
        if gcd(q, p) != 1:
            continue
        r = x - Q(1, 8)
        vals = [q * (Q(u) + Q(v)*r + Q(w)*r**2/2)
                for u, v, w in product((".06904", ".06905"), (".258", ".259"),
                                       ("-3.6", "-2.8"))]
        if len({v // 1 for v in vals}) == 1:
            return p
    raise ArithmeticError(f"Taylor check failed at {q}")


def odd_part(n):
    require(n > 0, "zero")
    while n % 2 == 0:
        n //= 2
    return n


def rows():
    for r in range(16):
        m = 8 if r % 2 else 16
        s = min(r % m, (-r) % m)
        row = offsets[s]
        if r % m != s:
            row = tuple(-a-16 for a in row)
        divisors = []
        for a in row:
            require(max(abs(a), abs(a+16)) <= 194, "window")
            require((r+a) % 8 == 0, "integrality")
            require(r % 2 == 1 or (r+a) % 16 == 8, "parity")
            divisors.append(odd_part(abs(a*(a+16))))
        require(all(gcd(i,j) == 1 for i,j in combinations(divisors,2)), "overlap")
        if 1 in divisors:
            result = "unconditional pair"
        else:
            lower = prod(next(i for i in range(3,n+1,2) if n % i == 0)
                         for n in divisors)
            require(lower >= 8_000_000, "divisor product")
            result = str(lower)
        if s == r:
            print("row", s, result)


if __name__ == "__main__":
    for q in range(511, 4851):
        direct(q)
    print("PASS direct rational witnesses 511 through 4850")
    rows()
    print("PASS residue classes 4851 through 7999999")
