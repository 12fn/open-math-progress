"""Full normalized principal part of W_56 U_28 F using all 28 eta multipliers."""
from collections import Counter
from fractions import Fraction as Fr
from counts import product
from tables import D, F


def dedekind(h,k):
    # DLMF 23.18.7. Here k is positive and h is coprime to k.
    return sum(Fr(r,k)*(Fr((h*r)%k,k)-Fr(1,2)) for r in range(1,k))


def leading(j):
    # eta(d*j/28 - d/(1568*z)). Set u=a/c=d*j/28, ae == 1 mod c.
    # The SL2 input is t=1568*z/(d*c^2)-e/c. Apply DLMF 23.18.5-7.
    order = phase = Fr(0)
    squared = Fr(8**2 * 7**3, 28**2)
    factors = []
    for d,r in zip(D,F):
        u = Fr(d*j,28)
        a,c = u.numerator, u.denominator
        e = pow(a,-1,c)
        step = Fr(1568,d*c*c)
        assert step.denominator == 1 and step > 0
        factors.append((int(step),r))
        squared *= Fr(1568,d*c)**r
        order += r*step/24
        phase += r*(u/12+dedekind(-e,c))
    return order, squared, phase%2, factors


def principal_part():
    # The j=0 branch has no translations in the Euler factors.
    order, square, phase, factors = leading(0)
    assert (order, square, phase) == (-77,4,0)
    pp = [0]*81
    for t,x in enumerate(product(factors,76)):
        pp[77-t] = 2*x
    assert pp[1] == 0
    orders, phases = Counter(),Counter()
    for j in range(1,28):
        order,square,phase,_ = leading(j)
        orders[int(order)] += 1
        assert order.denominator == 1 and order != 0
        if order < 0:
            assert order == -1 and square == 28 and (14*phase).denominator == 1
            phases[int(14*phase)] += 1
    exps = (5,11,13,15,17,23)
    assert phases == Counter({m:3 for m in exps})
    # S = sum zeta_28^m over exps. Compute S^2 modulo Phi_28,
    # X^12-X^10+X^8-X^6+X^4-X^2+1. S<0 by the cosine pairs.
    square = [0]*28
    for m in exps:
        for n in exps:
            square[(m+n)%28] += 1
    for t in range(27,11,-1):
        lead = square[t]
        for j in range(7):
            square[t-2*j] -= (-1)**j * lead
    assert square == [7]+[0]*27
    # S=-sqrt(7), hence 3*sqrt(28)*S=-42.
    pp[1] = -3*2*7
    return pp,orders,phases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    pp,orders,phases = principal_part()
    print("Orders, j=1..27:",dict(orders))
    print("Simple-pole exponents of zeta_28 (amplitude 2 sqrt(7)):",dict(sorted(phases.items())))
    print("Normalized principal coefficients:",{j:x for j,x in enumerate(pp) if x})
