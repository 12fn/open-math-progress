"""Check the finite prefix for I = (12/100,13/100). No real arithmetic."""
from math import gcd


def test(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def off(q,p):
    # d = p - q/8. Center expansion of q*y with rational endpoints.
    # y(1/8) in (.06904,.06905), y'(1/8) in (.258,.259),
    # y''/2 in (-1.8,-1.4). Scale by 100000*64*q.
    a = 8*p - q
    unit = 100000*64*q
    u,v = sorted([25800*a,25900*a])
    lo = 6904*64*q*q + 8*q*u - 180000*a*a
    hi = 6905*64*q*q + 8*q*v - 140000*a*a
    test(lo < hi, "Taylor order")
    return lo//unit == hi//unit


def certify(q):
    l,r = 12*q//100+1,(13*q-1)//100
    odds = range(l|1,r+1,2)
    for p in odds:
        if p+2 <= r and gcd(q,p*(p+2)) == 1:
            return "pair"
    for p in odds:
        if gcd(q,p) == 1 and off(q,p):
            return "Taylor"
    raise ArithmeticError(f"no witness for {q}")


if __name__ == "__main__":
    tally = {"pair":0,"Taylor":0}
    for q in range(396,10**6,4):
        tally[certify(q)] += 1
    print(tally)
    print("PASS finite prefix")
