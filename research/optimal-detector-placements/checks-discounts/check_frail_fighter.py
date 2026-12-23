"""Exact tests of the remark in discounts-and-large-numbers.md on the "frail fighter" of Krieger and Samuel-Cahn (2013).
 1  their objective F, computed as an expected value from the law of X, equals S - 1 when P(X>=k) = beta_1...beta_k
 2  allocations with zeros in the middle (allowed there, not here) are never optimal; the optimal ones agree
 3  the best allocations of four and of five missiles in their Table 1 (miss probability 1/2, X Poisson with mean 5)
 --plant  the same tests must fail when the discounts are shifted by one place
Standard library only.  usage: check_frail_fighter.py [--plant]"""
import random, sys
from fractions import Fraction as Q
from math import exp

def S(v, f, b):                      # our value, b[0] = beta_1
    x = 1
    for j in range(len(v) - 1, -1, -1):
        x = 1 + b[j] * (1 - f ** v[j]) * x
    return x

def F(J, q, law):
    """Expected number of enemies shot down before the fighter is.  Enemy number i comes if X >= i.  With J[i] missiles
    the fighter kills it with probability 1-q^J[i]; if it does not, it is shot down itself (u=0).  law[x] = P(X=x)."""
    total = 0
    for x, px in enumerate(law):
        alive = 1
        for i in range(min(x, len(J))):
            alive = alive * (1 - q ** J[i])
            total += px * alive
    return total

def weak(n, k):
    if k == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for r in weak(n - a, k - 1):
            yield (a,) + r

def strip(J):
    J = list(J)
    while J and J[-1] == 0:
        J.pop()
    return tuple(J)

def main(shift=0):
    rng = random.Random(5)
    n = opt = 0
    for _ in range(150):
        M = rng.randint(1, 6)
        b = [Q(rng.randint(1, 12), 12) for _ in range(M + 1)]
        f = Q(rng.randint(1, 18), 19)
        tail = [Q(1)]                                  # P(X >= k), k = 0..M, X capped at M
        for k in range(M):
            tail.append(tail[-1] * b[k + shift])
        law = [tail[k] - tail[k + 1] for k in range(M)] + [tail[M]]
        assert sum(law) == 1 and min(law) >= 0
        vals = {}
        for J in weak(M, M):
            vals[J] = F(J, f, law)
            if all(J[i] > 0 or not any(J[i:]) for i in range(M)):
                v = strip(J)
                assert vals[J] == S(v, f, b) - 1, ("objective", M, v)
                n += 1
        m = max(vals.values())
        theirs = {strip(J) for J, x in vals.items() if x == m}
        assert all(0 not in v for v in theirs)
        ours = [strip(J) for J in weak(M, M) if 0 not in strip(J)]
        top = max(S(v, f, b) for v in ours)
        assert theirs == {v for v in ours if S(v, f, b) == top}
        opt += 1
    print("1. F = S - 1 in", n, "exact cases")
    print("2. same optimal allocations in", opt, "exact cases, zeros allowed on their side")
    p, law = exp(-5), []
    for x in range(60):
        law.append(p)
        p *= 5 / (x + 1)
    for stock, best, value in ((4, (3, 1), 1.2889), (5, (2, 2, 1), 1.5309)):
        x, J = max((F(J, .5, law), J) for J in weak(stock, stock))
        assert strip(J) == best and abs(x - value) < 6e-5, (stock, J, x)
        print(f"3. stock {stock}: optimum {strip(J)}, value {x:.4f}, as printed in their Table 1")

if __name__ == "__main__":
    if "--plant" in sys.argv:
        try:
            main(1)
        except AssertionError as e:
            print("caught: discounts shifted by one place", e.args[0])
        else:
            sys.exit("NOT CAUGHT")
    else:
        main()
        print("ALL PASSED")
