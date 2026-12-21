"""Integer proof of the finite denominator range, using Y' and the center jet."""
from math import gcd

LIMIT = 8_000_000


def off(q, p):
    # 100000 * 64q times the strict Taylor bounds at 1/8.
    a = 8*p-q
    d = 100000*64*q
    lo = 6904*64*q*q + 8*q*min(25800*a, 25900*a) - 180000*a*a
    hi = 6905*64*q*q + 8*q*max(25800*a, 25900*a) - 140000*a*a
    if not lo < hi:
        raise ArithmeticError("bounds reversed")
    return lo//d == hi//d


def certify(q):
    # The exact integers in the open interval qI, regardless of parity.
    start, stop = 12*q//100 + 1, (13*q+99)//100
    for p in range(start, stop-2):
        if gcd(p*(p+2), q) == 1:
            return "pair"
    for p in range(start, stop):
        if gcd(p, q) == 1 and off(q, p):
            return "Taylor"
    raise ArithmeticError(f"no witness for {q}")


def check():
    tally = {"pair": 0, "Taylor": 0}
    for q in range(511, LIMIT):
        tally[certify(q)] += 1
    print("511 through", LIMIT-1, tally)
    candidates = [(p, gcd(510, p)) for p in range(511) if 12*510 < 100*p < 13*510]
    if any(d == 1 for _, d in candidates):
        raise ArithmeticError("unexpected candidate for 510")
    print("510 (numerator, gcd)", candidates)
    print("PASS finite prefix")


if __name__ == "__main__":
    check()
